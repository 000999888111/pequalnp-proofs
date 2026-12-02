import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127904__k13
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

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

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


def w0 : Nat := 0xfaf0faf0

def w1 : Nat := 0xf0000000f00

def w2 : Nat := 0xf00ff00ff00

def w3 : Nat := 0x505000005050

def w4 : Nat := 0x550000005500

def w5 : Nat := 0xaaaa0000aaaa

def w6 : Nat := 0xf0000000f000

def w7 : Nat := 0xf0f00000f0f0

def w8 : Nat := 0xfafa0000fafa

def w9 : Nat := 0xff000000ff00

def w10 : Nat := 0xffaa0000aaaa

def w11 : Nat := 0xaa00aa00aa00aa

def w12 : Nat := 0xc8aafac8c8fafa

def w13 : Nat := 0xc8fafac8c8fafa

def w14 : Nat := 0xcc00cc00cc00cc

def w15 : Nat := 0xcc00ccc8ccc8cc

def w16 : Nat := 0xcc00cccccccccc

def w17 : Nat := 0xec00ec00ec00ec

def w18 : Nat := 0xf000f000f000f0

def w19 : Nat := 0xf000f0f0f0f0f0

def w20 : Nat := 0xf050f000f050f0

def w21 : Nat := 0xf0f0f000f0f0f0

def w22 : Nat := 0xfa00fa00fa00fa

def w23 : Nat := 0xfa00fafafafafa

def w24 : Nat := 0xfafafa00fafafa

def w25 : Nat := 0xff0000ffff0000

def w26 : Nat := 0xff00f0fffff0f0

def w27 : Nat := 0x202020202020202

def w28 : Nat := 0x500050005000500

def w29 : Nat := 0x5000500ff00ff00

def w30 : Nat := 0x500550005005500

def w31 : Nat := 0x500ff000500ff00

def w32 : Nat := 0x505000005050000

def w33 : Nat := 0x808080808080808

def w34 : Nat := 0xa0a0a0a0a0a0a0a

def w35 : Nat := 0xa0aaaaa0a0aaaaa

def w36 : Nat := 0xc0c0c0c0c0c0c0c

def w37 : Nat := 0xe0c0e0c0e0c0e0c

def w38 : Nat := 0xe0e0e0e0e0e0e0e

def w39 : Nat := 0xf0000000f000000

def w40 : Nat := 0xf000f000f000f00

def w41 : Nat := 0xf005f000f005f00

def w42 : Nat := 0xf00ff000f00ff00

def w43 : Nat := 0xf0a0a0a0f0a0a0a

def w44 : Nat := 0xf0c0f0c0f0c0f0c

def w45 : Nat := 0xf0f00000f0f0000

def w46 : Nat := 0xf0f0a0a0f0f0a0a

def w47 : Nat := 0xf0ff0f00f0ff0f0

def w48 : Nat := 0xfff00000fff0000

def w49 : Nat := 0xfff0aaa0fff0aaa

def w50 : Nat := 0x2222222222222222

def w51 : Nat := 0x2222aaaa2222aaaa

def w52 : Nat := 0x22aa22aa22aa22aa

def w53 : Nat := 0x2a2a2a2a2a2a2a2a

def w54 : Nat := 0x3030303030303030

def w55 : Nat := 0x3030f0f03030f0f0

def w56 : Nat := 0x3230220032302200

def w57 : Nat := 0x3230323032303230

def w58 : Nat := 0x3230faf03230faf0

def w59 : Nat := 0x3232222232322222

def w60 : Nat := 0x3232323232323232

def w61 : Nat := 0x3232aaaa3232aaaa

def w62 : Nat := 0x3232fafa3232fafa

def w63 : Nat := 0x3300330033003300

def w64 : Nat := 0x3333000033330000

def w65 : Nat := 0x3333222233332222

def w66 : Nat := 0x3737000037370000

def w67 : Nat := 0x3c3c3c3c3c3c3c3c

def w68 : Nat := 0x4444444444444444

def w69 : Nat := 0x4544454445444544

def w70 : Nat := 0x4c4c4c4c4c4c4c4c

def w71 : Nat := 0x5000500050005000

def w72 : Nat := 0x5000550050005500

def w73 : Nat := 0x5000ff005000ff00

def w74 : Nat := 0x5050000050500000

def w75 : Nat := 0x5050505050505050

def w76 : Nat := 0x5050f0f05050f0f0

def w77 : Nat := 0x50f050f050f050f0

def w78 : Nat := 0x5500000055000000

def w79 : Nat := 0x5500050055000500

def w80 : Nat := 0x5500500055005000

def w81 : Nat := 0x5500550055005500

def w82 : Nat := 0x5550505055505050

def w83 : Nat := 0x5555000055550000

def w84 : Nat := 0x5555505055555050

def w85 : Nat := 0x5555550055550000

def w86 : Nat := 0x5555aaaa5555aaaa

def w87 : Nat := 0x55ff000055ff0000

def w88 : Nat := 0x5f5f00005f5f0000

def w89 : Nat := 0x6666666666666666

def w90 : Nat := 0x8080808080808080

def w91 : Nat := 0x8888888888888888

def w92 : Nat := 0x8a888a888a888a88

def w93 : Nat := 0x8a8a8a8a8a8a8a8a

def w94 : Nat := 0x9898989898989898

def w95 : Nat := 0xa0a0a0a0a0a0a0a0

def w96 : Nat := 0xa0a0f0f0a0a0f0f0

def w97 : Nat := 0xa0f0a0f0a0f0a0f0

def w98 : Nat := 0xa2a2a2a2a2a2a2a2

def w99 : Nat := 0xa8a8a8a8a8a8a8a8

def w100 : Nat := 0xaa00aa00aa00aa00

def w101 : Nat := 0xaa00ff00aa00ff00

def w102 : Nat := 0xaa88aa88aa88aa88

def w103 : Nat := 0xaaaa0000aaaa0000

def w104 : Nat := 0xaaaaaaaaaaaaaaaa

def w105 : Nat := 0xaaaafafaaaaafafa

def w106 : Nat := 0xaaaaffaaaaaaffaa

def w107 : Nat := 0xaafaaafafafafafa

def w108 : Nat := 0xaafafafaaafafafa

def w109 : Nat := 0xaaffaaaaffffaaaa

def w110 : Nat := 0xaeaeaeaeaeaeaeae

def w111 : Nat := 0xaf00af00af00af00

def w112 : Nat := 0xafaaafaaafaaafaa

def w113 : Nat := 0xafaf0000afaf0000

def w114 : Nat := 0xafafaaaaafafaaaa

def w115 : Nat := 0xafffaaaaafffaaaa

def w116 : Nat := 0xb0b0b0b0b0b0b0b0

def w117 : Nat := 0xbabafafababafafa

def w118 : Nat := 0xc0c0c0c0c0c0c0c0

def w119 : Nat := 0xc8c00000c8c00000

def w120 : Nat := 0xc8c08800c8c08800

def w121 : Nat := 0xc8c0c8c0c8c0c8c0

def w122 : Nat := 0xc8c80000c8c80000

def w123 : Nat := 0xc8c88888c8c88888

def w124 : Nat := 0xc8c8aaaac8c8aaaa

def w125 : Nat := 0xc8c8c8c8c8c8c8c8

def w126 : Nat := 0xcc00cc00cc00cc00

def w127 : Nat := 0xcccc0000cccc0000

def w128 : Nat := 0xcccc00cccccc00cc

def w129 : Nat := 0xcccc0c0ccccc0c0c

def w130 : Nat := 0xcccc8888cccc8888

def w131 : Nat := 0xccccc0c0ccccc0c0

def w132 : Nat := 0xcccccccccccccccc

def w133 : Nat := 0xcd00cd00cd00cd00

def w134 : Nat := 0xcfcccfcccfcccfcc

def w135 : Nat := 0xdcdcdcdcdcdcdcdc

def w136 : Nat := 0xe0c0e0c0e0c0e0c0

def w137 : Nat := 0xe0e0e0e0e0e0e0e0

def w138 : Nat := 0xeaeaeaeaeaeaeaea

def w139 : Nat := 0xec00ec00ec00ec00

def w140 : Nat := 0xecececececececec

def w141 : Nat := 0xeecceecceecceecc

def w142 : Nat := 0xeeeeaaaaeeeeaaaa

def w143 : Nat := 0xeeeeeeeeeeeeeeee

def w144 : Nat := 0xf0000000f0000000

def w145 : Nat := 0xf000a000f000a000

def w146 : Nat := 0xf000f000f000f000

def w147 : Nat := 0xf000f500f000f500

def w148 : Nat := 0xf000ff00f000ff00

def w149 : Nat := 0xf050f050f050f050

def w150 : Nat := 0xf0a0a0a0f0a0a0a0

def w151 : Nat := 0xf0a0f0a0f0a0f0a0

def w152 : Nat := 0xf0f00000f0f00000

def w153 : Nat := 0xf0f000f0f0f000f0

def w154 : Nat := 0xf0f05050f0f05050

def w155 : Nat := 0xf0f0a0a0f0f0a0a0

def w156 : Nat := 0xf0f0aaaaf0f0aaaa

def w157 : Nat := 0xf0f0f0f0f0f0f0f0

def w158 : Nat := 0xf0f0fafaf0f0fafa

def w159 : Nat := 0xf0f0fff0f0f0fff0

def w160 : Nat := 0xf0ff0000f0ff0000

def w161 : Nat := 0xf0ffa0aaf0ffa0aa

def w162 : Nat := 0xf2f2f2f2f2f2f2f2

def w163 : Nat := 0xf2f2fafaf2f2fafa

def w164 : Nat := 0xf5f50000f5f50000

def w165 : Nat := 0xf5f5f0f0f5f5f0f0

def w166 : Nat := 0xfa00aa00fa00aa00

def w167 : Nat := 0xfa00fa00fa00fa00

def w168 : Nat := 0xfa32fa3232323232

def w169 : Nat := 0xfaaaaaaafaaaaaaa

def w170 : Nat := 0xfaaafaaafaaafaaa

def w171 : Nat := 0xfaf00000faf00000

def w172 : Nat := 0xfaf0aa00faf0aa00

def w173 : Nat := 0xfaf0faf000000000

def w174 : Nat := 0xfaf0faf0faf0faf0

def w175 : Nat := 0xfafa0000fafa0000

def w176 : Nat := 0xfafa00fafafa00fa

def w177 : Nat := 0xfafa0a0afafa0a0a

def w178 : Nat := 0xfafaaaaafafaaaaa

def w179 : Nat := 0xfafaaafafafaaafa

def w180 : Nat := 0xfafaf0f0fafaf0f0

def w181 : Nat := 0xfafafa00fafa0000

def w182 : Nat := 0xfafafafa00000000

def w183 : Nat := 0xfafafafafafafafa

def w184 : Nat := 0xfaffaaaafaffaaaa

def w185 : Nat := 0xfc00fc00fc00fc00

def w186 : Nat := 0xfcccfcccfcccfccc

def w187 : Nat := 0xfcf0fcf0fcf0fcf0

def w188 : Nat := 0xfcfcf0f0fcfcf0f0

def w189 : Nat := 0xfcfcfcfcfcfcfcfc

def w190 : Nat := 0xfefefefefefefefe

def w191 : Nat := 0xff000000ff000000

def w192 : Nat := 0xff000500ff000500

def w193 : Nat := 0xff000f00ff000f00

def w194 : Nat := 0xff005000ff005000

def w195 : Nat := 0xff00aa00ff00aa00

def w196 : Nat := 0xff00f000ff00f000

def w197 : Nat := 0xff00fa00ff00fa00

def w198 : Nat := 0xff00ff0000000000

def w199 : Nat := 0xff00ff0005000500

def w200 : Nat := 0xff00ff00ff00ff00

def w201 : Nat := 0xff0f00000f0f0000

def w202 : Nat := 0xff32ff32ff32ff32

def w203 : Nat := 0xff33000033330000

def w204 : Nat := 0xff33000037330000

def w205 : Nat := 0xff33aa2233332222

def w206 : Nat := 0xff33f03033333030

def w207 : Nat := 0xff33ff2233332222

def w208 : Nat := 0xff505050ff505050

def w209 : Nat := 0xffaa0000aaaa0000

def w210 : Nat := 0xffaaaaaaffaaaaaa

def w211 : Nat := 0xffaaffaaaaaaaaaa

def w212 : Nat := 0xffaaffaaffaaffaa

def w213 : Nat := 0xffafaaaaafafaaaa

def w214 : Nat := 0xffbbaaaabbbbaaaa

def w215 : Nat := 0xffccffccffccffcc

def w216 : Nat := 0xfff0f0f000000000

def w217 : Nat := 0xfff0f0f0fff0f0f0

def w218 : Nat := 0xfff0fff0f0f0f0f0

def w219 : Nat := 0xfff0fff0fff0fff0

def w220 : Nat := 0xfff300f0f3f3f0f0

def w221 : Nat := 0xfff3f0f0f3f3f0f0

def w222 : Nat := 0xffff0000ffff0000

def w223 : Nat := 0xffff00f0fffff0f0

def w224 : Nat := 0xffff0a0affff0a0a

def w225 : Nat := 0xffff0f00ffff0f00

def w226 : Nat := 0xffff5050ffff5050

def w227 : Nat := 0xffff555500000000

def w228 : Nat := 0xffffa0a0ffffa0a0

def w229 : Nat := 0xffffaa00ffffaa00

def w230 : Nat := 0xffffaaaaffffaaaa

def w231 : Nat := 0xfffff000fffff000

def w232 : Nat := 0xfffff0f000000000

def w233 : Nat := 0xfffff0f0fffff0f0

def w234 : Nat := 0xfffffafafffffafa

def w235 : Nat := 0xffffff00ffff0000

def w236 : Nat := 0xffffffff00000000

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,32]
def n3_QM : List Nat := [1,2,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w132,w137],[w135,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w132,w143,w157],[w50,w132,w157],[w95,w132,w157],[w75,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 4 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 4) (nx := n3_x2) (hintWords 4 32 [0xe4]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)

def n5_T : Nat := 0x2828282828282828
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,32]
def n5_QM : List Nat := [1,2,4,16,64,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 63 2 6 64 65 0xfff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d1_0 : List (List Nat) := [[w91,w95],[w34,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1_0 : LevelN true n5_T 1 n5_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_d1 : List (List Nat) := n5_d1_0
theorem n5_l1 : LevelN true n5_T 1 n5_d1 := n5_l1_0
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 2 = n5_d1.length := by decide +kernel
def n5_d2_0 : List (List Nat) := [[w91,w104,w157],[w34,w104,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 2) (nx := n5_x1) (hintWords 2 64 [2]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 2) (nx := n5_x2) (hintWords 4 32 [0x6c]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n7_T : Nat := 0x8a008a008a008a0
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n3_B n3_L (by decide +kernel)
def n7_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [32,0x80,0x800]
def n7_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)

def n9_T : Nat := 0x6e6e6e6e6e6e6e6e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,32,64]
def n9_QM : List Nat := [1,16,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 7 5 3 8 0x1249 0x7fff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d1_0 : List (List Nat) := [[w98,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1_0 : LevelN true n9_T 1 n9_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_d1 : List (List Nat) := n9_d1_0
theorem n9_l1 : LevelN true n9_T 1 n9_d1 := n9_l1_0
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2_0 : List (List Nat) := [[w95,w104,w132],[w34,w104,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 64 [1]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 32 [0xe4]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x6a6a6a6a6a6a6a6a
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,32,64]
def n10_QM : List Nat := [1,4,16,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w104,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w104,w118,w132],[w104,w118],[w36,w104,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 64 [0]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 3 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 3) (nx := n10_x2) (hintWords 8 21 [0x5458]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n12_T : Nat := 0x6868686868686868
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,32,64]
def n12_QM : List Nat := [1,2,4,16,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 31 3 5 32 0x421 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w91,w137],[w38,w89],[w94,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 3 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w104,w132,w157],[w91,w143,w157],[w99,w132,w157],[w38,w104,w132],[w91,w138,w157],[w67,w104,w132],[w91,w104,w137],[w67,w104,w118],[w67,w104,w189],[w91,w137,w143],[w91,w137,w157],[w91,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 3) (nx := n12_x1) (hintWords 16 16 [0xa090]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2_1 : List (List Nat) := [[w38,w91,w143],[w27,w104,w118],[w91,w95,w118],[w34,w104,w125],[w34,w110,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_1 : LevelN true n12_T 2 n12_d2_1 :=
  levelStep_fast (nl := 3) (nx := n12_x1) (hintWords 16 16 [0x53039b910]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := (n12_d2_0 ++ n12_d2_1)
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := (LevelN_append n12_l2_0 n12_l2_1)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 17 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w91,w104,w132,w157],[w104,w132,w143,w157],[w34,w104,w132,w157],[w34,w95,w132,w157],[w90,w104,w132,w157],[w104,w132,w138,w157],[w33,w104,w132,w157],[w53,w104,w132,w157],[w91,w104,w143,w157],[w91,w143,w157],[w91,w95,w132,w157],[w34,w104,w118,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 17) (nx := n12_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3_1 : List (List Nat) := [[w34,w104,w132,w183],[w99,w132,w157,w189],[w99,w104,w132,w157],[w99,w132,w157],[w104,w132,w157,w190],[w38,w104,w132,w143],[w38,w104,w132,w157],[w38,w104,w132],[w27,w104,w132,w157],[w104,w110,w132,w157],[w93,w104,w132,w157],[w34,w75,w104,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_1 : LevelN true n12_T 3 n12_d3_1 :=
  levelStep_fast (nl := 17) (nx := n12_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3_2 : List (List Nat) := [[w34,w36,w104,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_2 : LevelN true n12_T 3 n12_d3_2 :=
  levelStep_fast (nl := 17) (nx := n12_x2) (hintWords 64 10 [0x10c83]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3 : List (List Nat) := (n12_d3_0 ++ (n12_d3_1 ++ n12_d3_2))
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := (LevelN_append n12_l3_0 (LevelN_append n12_l3_1 n12_l3_2))
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 25 = n12_d3.length := by decide +kernel
def n12_d4_0 : List (List Nat) := [[w91,w104,w132,w157],[w104,w132,w143,w157],[w34,w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 25) (nx := n12_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 3 = n12_d4.length := by decide +kernel
def n12_d5_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 :=
  levelStep_fast (nl := 3) (nx := n12_x4) (hintWords 32 12 [0x8a1497088359420]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
def n12_x5 := toC16 n12_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len5 : 1 = n12_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 :=
  lowSearch n12_B n12_l5 (by decide +kernel)

def n15_T : Nat := 0x2cf02cf02cf02cf0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n15_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n3_B n3_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w104,w132,w157,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
def n15_d4_0 : List (List Nat) := [[w104,w118,w132,w157,w200],[w104,w132,w157,w189,w200],[w36,w104,w132,w157,w200],[w54,w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 :=
  levelStep_fast (nl := 1) (nx := n15_x3) (hintWords 8 21 [0x2282b10c1]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 4 = n15_d4.length := by decide +kernel
def n15_d5_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 :=
  levelStep_fast (nl := 4) (nx := n15_x4) (hintWords 16 16 [0x100000000100,0x2222222222987620]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0xacacacacacacacac
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,0x80]
def n16_QM : List Nat := [1,2,16,64]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 1 = n16_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 3 :=
  lowSearch n16_B n16_l2 (by decide +kernel)

def n17_T : Nat := 0x88a088a088a088a0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [32,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n20_T : Nat := 0x2acc2acc2acc2acc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n20_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n20_B n16_B n16_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n20_s0
  · exact n20_s1
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n20_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xc854]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x2ac02ac02ac02ac0
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n3_B n3_L (by decide +kernel)
def n21_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n21_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n24_T : Nat := 0x2e2e2e2e2e2e2e2e
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32]
def n24_QM : List Nat := [1,16,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 15 4 4 16 0x1111 0xffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d2_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 1) rfl rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 1 = n24_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 3 :=
  lowSearch n24_B n24_l2 (by decide +kernel)

def n25_T : Nat := 0x2eee2eee2eee2eee
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n25_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n29_T : Nat := 0x8fa08fa08fa08fa
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n29_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x8a808a808a808a8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,32,0x80,0x800]
def n30_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x8a8fcfc08a8fcfc
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,21,29),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,19,21,23,27],[0,1,8,9,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000]
def n31_QM : List Nat := [1,2,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0x1a1a1a1a1a1a1a1a
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,16]
def n32_QM : List Nat := [1,4,32,64,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 31 3 5 32 0x421 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w104,w116],[w138,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 2 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w104,w143,w157],[w68,w104,w157],[w104,w118,w157],[w54,w104,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 2) (nx := n32_x1) (hintWords 2 64 [2]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 4 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 4) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0x1e1e1e1e1e1e1e1e
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16]
def n33_QM : List Nat := [1,32,64,0x80]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 15 4 4 16 0x1111 0xffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d1_0 : List (List Nat) := [[w143,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1_0 : LevelN true n33_T 1 n33_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_d1 : List (List Nat) := n33_d1_0
theorem n33_l1 : LevelN true n33_T 1 n33_d1 := n33_l1_0
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 1 = n33_d1.length := by decide +kernel
def n33_d2_0 : List (List Nat) := [[w104,w143,w157],[w143,w157],[w50,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 2 64 [0]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 3 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 3) (nx := n33_x2) (hintWords 8 21 [0x5458]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n35_T : Nat := 0x3ec03ec03ec03ec
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n35_B n3_B n3_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n35_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w104,w157,w186,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w104,w132,w146,w157,w200],[w104,w132,w157,w200,w219],[w18,w104,w132,w157,w200],[w40,w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 8 21 [0xa09042cc1]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 4 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 4) (nx := n35_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

def n37_T : Nat := 0x2c802c802c802c8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n37_B n5_B n5_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n37_s0
  · exact n37_s1
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,64,0x80,0x200]
def n37_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w52,w132,w157,w200],[w104,w132,w187,w200],[w102,w132,w157,w200],[w44,w104,w132,w200],[w14,w63,w104,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 5 = n37_d3.length := by decide +kernel
def n37_d4_0 : List (List Nat) := [[w104,w126,w132,w157,w200],[w104,w132,w157,w200,w215],[w14,w104,w132,w157,w200],[w63,w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 5) (nx := n37_x3) (hintWords 8 21 [0x36a442d0]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 4 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 4) (nx := n37_x4) (hintWords 8 21 [0x4689240001000000,0x124d]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0xe8e8e8e8e8e8e8e8
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,32,64,0x80]
def n38_QM : List Nat := [1,2,4,16]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 15 4 4 16 0x1111 0xffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n41_T : Nat := 0xe8a8e8a8e8a8e8a8
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n38_B n38_L (by decide +kernel)
def n41_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n41_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n43_T : Nat := 0x28a828a828a828a8
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n9_B n9_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n43_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0x3e3e3e3e3e3e3e3e
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,32]
def n44_QM : List Nat := [1,64,0x80]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 7 5 3 8 0x1249 0x7fff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d1_0 : List (List Nat) := [[w132,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l1_0 : LevelN true n44_T 1 n44_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 0) rfl rfl (by decide +kernel)
def n44_d1 : List (List Nat) := n44_d1_0
theorem n44_l1 : LevelN true n44_T 1 n44_d1 := n44_l1_0
def n44_x1 := toC16 n44_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len1 : 1 = n44_d1.length := by decide +kernel
def n44_d2_0 : List (List Nat) := [[w132,w143,w157],[w34,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2_0 : LevelN true n44_T 2 n44_d2_0 :=
  levelStep_fast (nl := 1) (nx := n44_x1) (hintWords 2 64 [1]) n44_cfg n44_l1 n44_len1 rfl (by decide +kernel)
def n44_d2 : List (List Nat) := n44_d2_0
theorem n44_l2 : LevelN true n44_T 2 n44_d2 := n44_l2_0
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 2 = n44_d2.length := by decide +kernel
def n44_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 2) (nx := n44_x2) (hintWords 4 32 [0x6c]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0x3eee3eee3eee3eee
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n45_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)

def n46_T : Nat := 0x1efa1efa1efa1efa
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n46_B n33_B n33_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n46_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d5_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff40000ffaa010]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n47_T : Nat := 0x1afa1afa1afa1afa
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n47_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n47_B n24_B n24_L (by decide +kernel)
def n47_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n47_s0
  · exact n47_s1
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n47_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)

def n49_T : Nat := 0x1ae81ae81ae81ae8
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n49_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n49_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0x3333,6,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n49_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n49_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s6 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n32_B n32_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,6,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
  · exact n49_s6
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(4,[]),(0,[]),(6,[]),(2,[]),(2,[(0,0,1)]),(1,[(1,0,1)]),(4,[(1,0,1)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(6,[(1,0,1)]),(2,[(2,1,2),(0,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,1,3)]),(2,[(2,0,2)]),(2,[(2,0,2),(2,1,3)]),(2,[(0,1,2),(2,0,2)]),(2,[(3,0,2)]),(2,[(3,0,2),(2,1,3)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[3,5,6,7,9,11,12],[0,1,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,32,64,0x80,0x200,0x800,0x1000]
def n49_QM : List Nat := [1,2,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 28 28 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w104,w139,w140,w157,w200],[w17,w104,w140,w157,w200],[w104,w140,w146,w157,w200],[w18,w104,w140,w157,w200],[w60,w104,w157,w200,w202],[w60,w104,w133,w157,w200],[w104,w136,w141,w157,w200],[w37,w104,w141,w157,w200],[w18,w104,w141,w157],[w92,w104,w134,w157,w200],[w69,w104,w134,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x108512408849101,1]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 11 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w104,w140,w157,w200],[w95,w104,w132,w146,w157,w200],[w18,w95,w104,w132,w157,w200],[w60,w104,w157,w200],[w104,w132,w157,w167],[w22,w104,w132,w157],[w75,w104,w132,w146,w157,w200],[w18,w75,w104,w132,w157,w200],[w104,w141,w157,w200],[w77,w104,w132,w157,w200],[w18,w100,w104,w132,w157],[w104,w132,w151,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 11) (nx := n49_x4) (hintWords 64 10 [0x209249204201044,0x5c049047204204,0x229e25f25e05d,0x2143100085085,0x4004214b7c4002,0x21060043043040,0xc30c0000000000,0x80000000000003,0x820830c30c2082,0x140000002082082,0x5145145145,0x830c30c0000000,0x800c4002142005,0x41103085100085,0x882082090110110,0x820810810818c1,0x41185000142902,0x84102082082086,0x85082080002142,0x80080083082912,0x514046046000000,0x145085142000]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5_1 : List (List Nat) := [[w104,w132,w149,w157,w200],[w11,w104,w132,w146,w157],[w97,w104,w132,w157,w200],[w104,w134,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_1 : LevelN true n49_T 5 n49_d5_1 :=
  levelStep_fast (nl := 11) (nx := n49_x4) (hintWords 64 10 [0x46046104002002,0x145080002145596,0x80143085157082,0x181046000000142,0x2000082082082,0xc3981065082659,0x430430820820c3,0x83082082042042]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := (n49_d5_0 ++ n49_d5_1)
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := (LevelN_append n49_l5_0 n49_l5_1)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 16 = n49_d5.length := by decide +kernel
def n49_d6_0 : List (List Nat) := [[w95,w104,w132,w157,w200],[w104,w132,w157,w183,w200],[w34,w104,w132,w157,w200],[w75,w104,w132,w157,w200],[w100,w104,w132,w157,w200],[w104,w132,w157,w200,w212],[w11,w104,w132,w157,w200],[w81,w104,w132,w157,w200],[w104,w132,w146,w157,w200],[w104,w132,w157,w200,w219],[w18,w104,w132,w157,w200],[w40,w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 16) (nx := n49_x5) (hintWords 64 10 [0x11c1c41041030c3,0x84000006184104,0x4004084144144,0x1001000030c3000,0x7471c71c70c31c0,0x300000003783,0xc0,0x60030c30c0000,0x31f00c000000006,0xc30c300300c30c,0x845000000802000,0xcd0c30c40c3080,0x1430830000060c3,0x410d004083143,0x1001030000000c3,0xcd34d3430c30c0,0x3800000000030c3,0x2004000180000,0x2000005,0xc0000000,0xe238e38e3830ce,0x3c20820850820e3,0x820861820820a4,0x40820a5082083,0x82002004004004,0x8208f3cf3c2082,0x2982082082,0x80080000000,0x934d34c2082082,0x6002145,0x27002145093,0x142082005003000,0x145146145155145,0x4000028145143,0x82004004004,0x145095555542002,0x2082145169082,0x82182082602082,0x2082a820820c2,0x82080000000000,0x82618618080082,0x28a28a082082082,0xdd082102002082,0x820a9082082883,0x2830ca082182282,0x8508208208a082,0x6820820820c2082,0x1450830c30da69a,0xc0145140144142,0x1461421450830c3,0x14508309a145145,0x145145142082082,0x2c5145105005005,0x145142082185145,0x9828c30de2cb2cb,0x1422c30cb085145,0xc21450822c2145,0x84082080082082,0x1820820ab6c2082,0x6db6c2082142086,0xc20820830c30db,0x820820820830c3,0x83082]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6 : List (List Nat) := n49_d6_0
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := n49_l6_0
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 12 = n49_d6.length := by decide +kernel
def n49_d7_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_0 : LevelN true n49_T 7 n49_d7_0 :=
  levelStep_fast (nl := 12) (nx := n49_x6) (hintWords 64 10 [0x8607de75c186186,0x1861861861868e2,0x9e6964]) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7 : List (List Nat) := n49_d7_0
theorem n49_l7 : LevelN true n49_T 7 n49_d7 := n49_l7_0
def n49_x7 := toC16 n49_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len7 : 1 = n49_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 8 :=
  lowSearch n49_B n49_l7 (by decide +kernel)

def n50_T : Nat := 0x1ae8fac81ae8fac8
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n50_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xffff0000,8,[0,1,2,3],false) :=
  mkSlice (w := 16) n50_B n49_B n49_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f0f0f0,6,[1,0,3,4],false),(0xffff0000,8,[0,1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n50_s0
  · exact n50_s1
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(2,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[3,6,7,9,11,12,13,14,15,19,21,22,23,25,27,28],[0,1,2,4,5,8,10,16,17,18,20,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000]
def n50_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x10000,0x20000,0x40000,0x100000,0x1000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 20 20 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d8_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l8_0 : LevelN true n50_T 8 n50_d8_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x5a9283800629062,0x8c1ee6800c08421,0x802104c1208421,0x2108401]) n50_cfg (LevelN_nil true n50_T 7) rfl rfl (by decide +kernel)
def n50_d8 : List (List Nat) := n50_d8_0
theorem n50_l8 : LevelN true n50_T 8 n50_d8 := n50_l8_0
def n50_x8 := toC16 n50_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len8 : 1 = n50_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 9 :=
  lowSearch n50_B n50_l8 (by decide +kernel)

def n51_T : Nat := 0xbcbcbcbcbcbcbcbc
def n51_R : List Nat := [0,1,2]
def n51_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,16,32,0x80]
def n51_QM : List Nat := [1,2,64]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 7 5 3 8 0x1249 0x7fff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d1_0 : List (List Nat) := [[w70,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l1_0 : LevelN true n51_T 1 n51_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 0) rfl rfl (by decide +kernel)
def n51_d1 : List (List Nat) := n51_d1_0
theorem n51_l1 : LevelN true n51_T 1 n51_d1 := n51_l1_0
def n51_x1 := toC16 n51_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len1 : 1 = n51_d1.length := by decide +kernel
def n51_d2_0 : List (List Nat) := [[w91,w132,w157],[w68,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l2_0 : LevelN true n51_T 2 n51_d2_0 :=
  levelStep_fast (nl := 1) (nx := n51_x1) (hintWords 2 64 [1]) n51_cfg n51_l1 n51_len1 rfl (by decide +kernel)
def n51_d2 : List (List Nat) := n51_d2_0
theorem n51_l2 : LevelN true n51_T 2 n51_d2 := n51_l2_0
def n51_x2 := toC16 n51_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len2 : 2 = n51_d2.length := by decide +kernel
def n51_d3_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 2) (nx := n51_x2) (hintWords 4 32 [0xe4]) n51_cfg n51_l2 n51_len2 rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0x2ff02ff02ff02ff0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n52_B n9_B n9_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[2,3,1],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000]
def n52_QM : List Nat := [1,2,4,8,0x1000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n53_T : Nat := 0x8aa08aa08aa08aa0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n51_B n51_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n53_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x8aaaa0008aaaa00
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,27,31),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccccccc,5,[0,3,4,2],false) :=
  mkSlice (w := 2) n54_B n43_B n43_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccccccc,5,[0,3,4,2],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[9,11,13,15,17,19,21,23,27],[0,1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000]
def n54_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 11 11 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d5_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x65432100,0xa9870]) n54_cfg (LevelN_nil true n54_T 4) rfl rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)

def n55_T : Nat := 0xafc0afc0afc0afc
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n55_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n55_B n16_B n16_L (by decide +kernel)
def n55_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n55_s0
  · exact n55_s1
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800]
def n55_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe050]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)

def n57_T : Nat := 0xabccabccabccabcc
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n57_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n57_B n16_B n16_L (by decide +kernel)
def n57_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n57_s0
  · exact n57_s1
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n57_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n58_T : Nat := 0x3abfccc03abfccc
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x55555555,6,[3,1,2,4],false) :=
  mkSlice (w := 0) n58_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n58_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n58_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n58_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s4 : SliceProp true n58_R n58_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n58_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s5 : SliceProp true n58_R n58_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n58_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s6 : SliceProp true n58_R n58_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n58_B n33_B n33_L (by decide +kernel)
def n58_Z : List SliceD := [(0x55555555,6,[3,1,2,4],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,6,[0,3,4,2],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0x55005500,4,[1,2,4],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
  · exact n58_s4
  · exact n58_s5
  · exact n58_s6
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(5,[]),(0,[]),(3,[]),(2,[]),(6,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,3,6,7,10,11,12,13,14,15,16,17,19,21,23,24,25],[0,1,4,5,8,9,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n58_QM : List Nat := [1,2,16,32,0x100,0x200,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 7 7 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d7_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7_0 : LevelN true n58_T 7 n58_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x424965324a201249,0x820c15b6ad95828,0xcb2]) n58_cfg (LevelN_nil true n58_T 6) rfl rfl (by decide +kernel)
def n58_d7 : List (List Nat) := n58_d7_0
theorem n58_l7 : LevelN true n58_T 7 n58_d7 := n58_l7_0
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)

def n59_T : Nat := 0xa8aca8aca8aca8ac
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n59_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n60_T : Nat := 0x388038803880388
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n60_B n32_B n32_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [8,0x80,0x100,0x200]
def n60_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n62_T : Nat := 0xa8acfc00a8acfc00
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,20,21),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x33333333,4,[2,0,3,4],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xcccccccc,5,[0,3,2,4],false) :=
  mkSlice (w := 2) n62_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n62_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n62_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s6 : SliceProp true n62_R n62_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n62_B n59_B n59_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0x33333333,4,[2,0,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0xf0f0f0f,5,[1,0,3,4],false),(0x30303030,3,[0,3,4],false),(0xff00ff,4,[4,0,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
  · exact n62_s6
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(3,[]),(5,[]),(0,[]),(6,[]),(0,[(3,1,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[10,11,12,13,14,15,18,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n62_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d6_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_0 : LevelN true n62_T 6 n62_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x306ddad96c603291,0x681871888e30a219,60]) n62_cfg (LevelN_nil true n62_T 5) rfl rfl (by decide +kernel)
def n62_d6 : List (List Nat) := n62_d6_0
theorem n62_l6 : LevelN true n62_T 6 n62_d6 := n62_l6_0
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 1 = n62_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 7 :=
  lowSearch n62_B n62_l6 (by decide +kernel)

def n68_T : Nat := 0x1818181818181818
def n68_R : List Nat := [0,1,2]
def n68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := []
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by simp [n68_Z]
def n68_C : List (Nat × List (Nat × Nat × Nat)) := []
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [8,16]
def n68_QM : List Nat := [1,2,4,32,64,0x80]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 0 0 63 2 6 64 65 0xfff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d2_0 : List (List Nat) := [[w91,w143,w157],[w104,w132,w162],[w104,w116,w132],[w104,w140,w157],[w53,w132,w157],[w99,w132,w157],[w60,w104,w157],[w34,w75,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l2_0 : LevelN true n68_T 2 n68_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 1) rfl rfl (by decide +kernel)
def n68_d2 : List (List Nat) := n68_d2_0
theorem n68_l2 : LevelN true n68_T 2 n68_d2 := n68_l2_0
def n68_x2 := toC16 n68_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len2 : 8 = n68_d2.length := by decide +kernel
def n68_d3_0 : List (List Nat) := [[w91,w104,w132,w157],[w104,w132,w143,w157],[w50,w104,w132,w157],[w95,w104,w132,w157],[w104,w132,w157,w183],[w34,w104,w132,w157],[w54,w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 8) (nx := n68_x2) (hintWords 16 16 [0xf76dc3a100]) n68_cfg n68_l2 n68_len2 rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 7 = n68_d3.length := by decide +kernel
def n68_d4_0 : List (List Nat) := [[w104,w132,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 7) (nx := n68_x3) (hintWords 16 16 [0x6cbad5439210]) n68_cfg n68_l3 n68_len3 rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n72_T : Nat := 0x6aea6aea6aea6aea
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n72_B n9_B n9_L (by decide +kernel)
def n72_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n72_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n72_cfg (LevelN_nil true n72_T 3) rfl rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 1 = n72_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 5 :=
  lowSearch n72_B n72_l4 (by decide +kernel)

def n73_T : Nat := 0xacf0acf0acf0acf0
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n73_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n73_B n16_B n16_L (by decide +kernel)
def n73_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n73_s0
  · exact n73_s1
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n73_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n73_cfg (LevelN_nil true n73_T 3) rfl rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 1 = n73_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 5 :=
  lowSearch n73_B n73_l4 (by decide +kernel)

def n74_T : Nat := 0x2accff002accff00
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,27,31),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n74_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0xaaaaaaaa,5,[3,1,4,2],false) :=
  mkSlice (w := 1) n74_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n74_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n74_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s4 : SliceProp true n74_R n74_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n74_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s5 : SliceProp true n74_R n74_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n74_B n20_B n20_L (by decide +kernel)
def n74_Z : List SliceD := [(0x5050505,4,[1,3,4],false),(0xaaaaaaaa,5,[3,1,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
  · exact n74_s4
  · exact n74_s5
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(5,[]),(3,[]),(2,[]),(4,[])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[8,9,10,11,12,13,14,15,18,19,22,23,25,27,29],[0,1,2,3,4,5,6,7,16,17,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n74_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d6_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_0 : LevelN true n74_T 6 n74_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x10000200000000,0x36da4925248e36d8,0x4924db6eb]) n74_cfg (LevelN_nil true n74_T 5) rfl rfl (by decide +kernel)
def n74_d6 : List (List Nat) := n74_d6_0
theorem n74_l6 : LevelN true n74_T 6 n74_d6 := n74_l6_0
def n74_x6 := toC16 n74_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len6 : 1 = n74_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 7 :=
  lowSearch n74_B n74_l6 (by decide +kernel)

def n75_T : Nat := 0x2cec2cec2cec2cec
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n75_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n75_B n24_B n24_L (by decide +kernel)
def n75_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n75_s0
  · exact n75_s1
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n75_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d4_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n75_cfg (LevelN_nil true n75_T 3) rfl rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 1 = n75_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 5 :=
  lowSearch n75_B n75_l4 (by decide +kernel)

def n102_T : Nat := 0x88aaa00088aaa0
def n102_R : List Nat := [0,1,2,3,4]
def n102_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n102_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s1 : SliceProp true n102_R n102_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n102_B n17_B n17_L (by decide +kernel)
def n102_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n102_s0
  · exact n102_s1
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(1,1,3)]),(0,[(2,1,3)])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[],[5,7,9,11,13,15,19,23],[0,1,2,3,4,6,8,10,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [32,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x800000]
def n102_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 6 6 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d5_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l5_0 : LevelN true n102_T 5 n102_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb09689001000]) n102_cfg (LevelN_nil true n102_T 4) rfl rfl (by decide +kernel)
def n102_d5 : List (List Nat) := n102_d5_0
theorem n102_l5 : LevelN true n102_T 5 n102_d5 := n102_l5_0
def n102_x5 := toC16 n102_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len5 : 1 = n102_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 6 :=
  lowSearch n102_B n102_l5 (by decide +kernel)

def n104_T : Nat := 0xaca0aca0aca0aca
def n104_R : List Nat := [0,1,2,3]
def n104_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s0 : SliceProp true n104_R n104_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n104_B n24_B n24_L (by decide +kernel)
def n104_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n104_s0
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t :=
  mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n104_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l3_0 : LevelN true n104_T 3 n104_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n104_cfg (LevelN_nil true n104_T 2) rfl rfl (by decide +kernel)
def n104_d3 : List (List Nat) := n104_d3_0
theorem n104_l3 : LevelN true n104_T 3 n104_d3 := n104_l3_0
def n104_x3 := toC16 n104_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len3 : 1 = n104_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 4 :=
  lowSearch n104_B n104_l3 (by decide +kernel)

def n105_T : Nat := 0xaac0aac0aac0aac0
def n105_R : List Nat := [0,1,2,3]
def n105_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_B : baseOK n105_T n105_R n105_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s0 : SliceProp true n105_R n105_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n105_B n16_B n16_L (by decide +kernel)
def n105_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n105_Z_ok : ∀ s ∈ n105_Z, SliceProp true n105_R n105_T s := by
  simp only [n105_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n105_s0
def n105_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n105_t : Tabs := (n105_C.map (mkCut true n105_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_tp : TabsP true n105_R n105_T n105_t :=
  mkTabsP (cutsGood n105_Z_ok (by decide +kernel)) (by decide +kernel)
def n105_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n105_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n105_C16 := toC16 n105_t.cuts
def n105_K16 := toC16 (n105_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_cfg : DagCfg true n105_R n105_T n105_E n105_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n105_PM n105_QM n105_C16 n105_K16 := mkDagCfg n105_B n105_tp (by decide +kernel)
def n105_d3_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l3_0 : LevelN true n105_T 3 n105_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n105_cfg (LevelN_nil true n105_T 2) rfl rfl (by decide +kernel)
def n105_d3 : List (List Nat) := n105_d3_0
theorem n105_l3 : LevelN true n105_T 3 n105_d3 := n105_l3_0
def n105_x3 := toC16 n105_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len3 : 1 = n105_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_L : LowN true n105_R n105_T 4 :=
  lowSearch n105_B n105_l3 (by decide +kernel)

def n106_T : Nat := 0xaaac0c00aaac0c0
def n106_R : List Nat := [0,1,2,3,4]
def n106_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,21,29),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_B : baseOK n106_T n106_R n106_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s0 : SliceProp true n106_R n106_T (0xaaaaaaaa,5,[1,4,2,3],false) :=
  mkSlice (w := 1) n106_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s1 : SliceProp true n106_R n106_T (0xf0f0f0f0,4,[1,0,4,3],false) :=
  mkSlice (w := 4) n106_B n104_B n104_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s2 : SliceProp true n106_R n106_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n106_B n105_B n105_L (by decide +kernel)
def n106_Z : List SliceD := [(0xaaaaaaaa,5,[1,4,2,3],false),(0xf0f0f0f0,4,[1,0,4,3],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n106_Z_ok : ∀ s ∈ n106_Z, SliceProp true n106_R n106_T s := by
  simp only [n106_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n106_s0
  · exact n106_s1
  · exact n106_s2
def n106_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,1,3)])]
def n106_t : Tabs := (n106_C.map (mkCut true n106_Z),[],[],[6,7,14,15,17,19,21,23,25,27],[0,1,2,3,4,5,8,9,10,11,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_tp : TabsP true n106_R n106_T n106_t :=
  mkTabsP (cutsGood n106_Z_ok (by decide +kernel)) (by decide +kernel)
def n106_PM : List Nat := [64,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n106_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n106_C16 := toC16 n106_t.cuts
def n106_K16 := toC16 (n106_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_cfg : DagCfg true n106_R n106_T n106_E n106_t 6 6 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n106_PM n106_QM n106_C16 n106_K16 := mkDagCfg n106_B n106_tp (by decide +kernel)
def n106_d5_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l5_0 : LevelN true n106_T 5 n106_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xa128d2248]) n106_cfg (LevelN_nil true n106_T 4) rfl rfl (by decide +kernel)
def n106_d5 : List (List Nat) := n106_d5_0
theorem n106_l5 : LevelN true n106_T 5 n106_d5 := n106_l5_0
def n106_x5 := toC16 n106_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len5 : 1 = n106_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_L : LowN true n106_R n106_T 6 :=
  lowSearch n106_B n106_l5 (by decide +kernel)

def n112_T : Nat := 0x18f818f818f818f8
def n112_R : List Nat := [0,1,2,3]
def n112_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_B : baseOK n112_T n112_R n112_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s0 : SliceProp true n112_R n112_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n112_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s1 : SliceProp true n112_R n112_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n112_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s2 : SliceProp true n112_R n112_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n112_B n68_B n68_L (by decide +kernel)
def n112_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,5,[0,1,2],false)]
theorem n112_Z_ok : ∀ s ∈ n112_Z, SliceProp true n112_R n112_T s := by
  simp only [n112_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n112_s0
  · exact n112_s1
  · exact n112_s2
def n112_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(0,0,1)]),(0,[]),(1,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(0,1,2)]),(2,[(2,1,2)])]
def n112_t : Tabs := (n112_C.map (mkCut true n112_Z),[],[],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_tp : TabsP true n112_R n112_T n112_t :=
  mkTabsP (cutsGood n112_Z_ok (by decide +kernel)) (by decide +kernel)
def n112_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000]
def n112_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n112_C16 := toC16 n112_t.cuts
def n112_K16 := toC16 (n112_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_cfg : DagCfg true n112_R n112_T n112_E n112_t 8 8 511 7 9 512 0x40201008040201 0x7fffffffffffffff n112_PM n112_QM n112_C16 n112_K16 := mkDagCfg n112_B n112_tp (by decide +kernel)
def n112_d5_0 : List (List Nat) := [[w104,w132,w157,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l5_0 : LevelN true n112_T 5 n112_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6187de4105544d1,0]) n112_cfg (LevelN_nil true n112_T 4) rfl rfl (by decide +kernel)
def n112_d5 : List (List Nat) := n112_d5_0
theorem n112_l5 : LevelN true n112_T 5 n112_d5 := n112_l5_0
def n112_x5 := toC16 n112_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len5 : 1 = n112_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_L : LowN true n112_R n112_T 6 :=
  lowSearch n112_B n112_l5 (by decide +kernel)

def n114_T : Nat := 0x3abc0c003abc0c0
def n114_R : List Nat := [0,1,2,3,4]
def n114_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,19,27),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_B : baseOK n114_T n114_R n114_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s0 : SliceProp true n114_R n114_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n114_B n112_B n112_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s1 : SliceProp true n114_R n114_T (0xcccccccc,4,[2,0,4,3],false) :=
  mkSlice (w := 2) n114_B n104_B n104_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s2 : SliceProp true n114_R n114_T (0xf0f0f0f0,4,[1,0,4,3],false) :=
  mkSlice (w := 4) n114_B n104_B n104_L (by decide +kernel)
def n114_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,4,3],false),(0xcccccccc,4,[2,0,4,3],false),(0xf0f0f0f0,4,[1,0,4,3],false)]
theorem n114_Z_ok : ∀ s ∈ n114_Z, SliceProp true n114_R n114_T s := by
  simp only [n114_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n114_s0
  · exact n114_s1
  · exact n114_s2
def n114_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n114_t : Tabs := (n114_C.map (mkCut true n114_Z),[],[],[6,7,14,15,16,17,19,21,23,24,25],[0,1,2,3,4,5,8,9,10,11,12,13,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_tp : TabsP true n114_R n114_T n114_t :=
  mkTabsP (cutsGood n114_Z_ok (by decide +kernel)) (by decide +kernel)
def n114_PM : List Nat := [64,0x80,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n114_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n114_C16 := toC16 n114_t.cuts
def n114_K16 := toC16 (n114_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_cfg : DagCfg true n114_R n114_T n114_E n114_t 16 16 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n114_PM n114_QM n114_C16 n114_K16 := mkDagCfg n114_B n114_tp (by decide +kernel)
def n114_d6_0 : List (List Nat) := [[w104,w132,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_0 : LevelN true n114_T 6 n114_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4400330,0x8373634350000000,0x2fe114d4c4b4a393,2]) n114_cfg (LevelN_nil true n114_T 5) rfl rfl (by decide +kernel)
def n114_d6 : List (List Nat) := n114_d6_0
theorem n114_l6 : LevelN true n114_T 6 n114_d6 := n114_l6_0
def n114_x6 := toC16 n114_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len6 : 1 = n114_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_L : LowN true n114_R n114_T 7 :=
  lowSearch n114_B n114_l6 (by decide +kernel)

def n117_T : Nat := 0x5c0faa0cdc0aaa0
def n117_R : List Nat := [0,1,2,3,4,5]
def n117_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,1,9),(4,5,21),(5,12,44)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_B : baseOK n117_T n117_R n117_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s0 : SliceProp true n117_R n117_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,5,4],false) :=
  mkSlice (w := 1) n117_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s1 : SliceProp true n117_R n117_T (0xcccccccccccccccc,9,[2,0,3,4,5],false) :=
  mkSlice (w := 2) n117_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s2 : SliceProp true n117_R n117_T (0xf0f0f0f0f0f0f0f,6,[3,1,5,0,4],false) :=
  mkSlice (w := 0) n117_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s3 : SliceProp true n117_R n117_T (0xff00ff,4,[2,1,0,4],false) :=
  mkSlice (w := 0) n117_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s4 : SliceProp true n117_R n117_T (0xff00ff00ff00ff00,8,[1,0,2,5,4],false) :=
  mkSlice (w := 8) n117_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s5 : SliceProp true n117_R n117_T (0x333300003333,5,[0,2,3,5],false) :=
  mkSlice (w := 0) n117_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s6 : SliceProp true n117_R n117_T (0xffffffff,7,[1,3,2,0,4],false) :=
  mkSlice (w := 0) n117_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s7 : SliceProp true n117_R n117_T (0x1111111111111111,5,[3,5,4,2],false) :=
  mkSlice (w := 0) n117_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s8 : SliceProp true n117_R n117_T (0x8888888888888888,4,[2,3,4,5],false) :=
  mkSlice (w := 3) n117_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s9 : SliceProp true n117_R n117_T (0xa5a5a5a5a5a5a5a5,7,[1,3,5,0,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n117_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s10 : SliceProp true n117_R n117_T (0x5050505050505050,5,[1,3,5,4],false) :=
  mkSlice (w := 4) n117_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s11 : SliceProp true n117_R n117_T (0x5500550055005500,6,[1,5,4,2],false) :=
  mkSlice (w := 8) n117_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s12 : SliceProp true n117_R n117_T (0x5555000055550000,5,[1,3,5,2],false) :=
  mkSlice (w := 16) n117_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s13 : SliceProp true n117_R n117_T (0xaaaa0000aaaa0000,4,[1,2,3,5],false) :=
  mkSlice (w := 17) n117_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s14 : SliceProp true n117_R n117_T (0x55555555,4,[4,1,3,2],false) :=
  mkSlice (w := 0) n117_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s15 : SliceProp true n117_R n117_T (0xaaaaaaaa00000000,4,[2,1,3,4],false) :=
  mkSlice (w := 33) n117_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s16 : SliceProp true n117_R n117_T (0x3030303,4,[3,0,4],false) :=
  mkSlice (w := 0) n117_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s17 : SliceProp true n117_R n117_T (0xc0c0c0c0c0c0c0c,5,[3,0,4,5],false) :=
  mkSlice (w := 2) n117_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s18 : SliceProp true n117_R n117_T (0xc0c0c0c0c0c0c0c0,5,[0,4,3,5],false) :=
  mkSlice (w := 6) n117_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s19 : SliceProp true n117_R n117_T (0x3300330033003300,6,[5,0,2,4],false) :=
  mkSlice (w := 8) n117_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s20 : SliceProp true n117_R n117_T (0xcc00cc00cc00cc00,6,[0,2,4,5],false) :=
  mkSlice (w := 10) n117_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s21 : SliceProp true n117_R n117_T (0xcccc3333cccc3333,9,[2,0,3,1,5],false) :=
  mkEqSlice (src := 1) (dst := 4) n117_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s22 : SliceProp true n117_R n117_T (0xcccc0000cccc,5,[0,2,3,5],false) :=
  mkSlice (w := 2) n117_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s23 : SliceProp true n117_R n117_T (0xcccc0000cccc0000,5,[2,0,3,5],false) :=
  mkSlice (w := 18) n117_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s24 : SliceProp true n117_R n117_T (0x33333333,6,[3,0,2,4],false) :=
  mkSlice (w := 0) n117_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s25 : SliceProp true n117_R n117_T (0xcccccccc00000000,8,[2,0,3,4],false) :=
  mkSlice (w := 34) n117_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s26 : SliceProp true n117_R n117_T (0xf00ff00ff00ff00f,6,[2,1,0,5,4],false) :=
  mkEqSlice (src := 2) (dst := 3) n117_B n102_B n102_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s27 : SliceProp true n117_R n117_T (0xf000f0,3,[1,0,4],false) :=
  mkSlice (w := 4) n117_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s28 : SliceProp true n117_R n117_T (0xf000f000f000f00,5,[1,5,0,4],false) :=
  mkSlice (w := 8) n117_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s29 : SliceProp true n117_R n117_T (0xf000f000f000f000,5,[1,0,5,4],false) :=
  mkSlice (w := 12) n117_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s30 : SliceProp true n117_R n117_T (0xf0f00f0ff0f00f0f,6,[1,0,3,5,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n117_B n106_B n106_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s31 : SliceProp true n117_R n117_T (0xf0f0f0f,5,[3,1,0,4],false) :=
  mkSlice (w := 0) n117_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s32 : SliceProp true n117_R n117_T (0x303030300000000,4,[3,0,4],false) :=
  mkSlice (w := 32) n117_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s33 : SliceProp true n117_R n117_T (0xf0f0f0f000000000,5,[1,0,3,4],false) :=
  mkSlice (w := 36) n117_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s34 : SliceProp true n117_R n117_T (0xff0000ffff0000ff,7,[1,0,2,5,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n117_B n114_B n114_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s35 : SliceProp true n117_R n117_T (0xff00ff00,5,[1,0,2,4],false) :=
  mkSlice (w := 8) n117_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s36 : SliceProp true n117_R n117_T (0xff00ff00000000,4,[2,1,0,4],false) :=
  mkSlice (w := 32) n117_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s37 : SliceProp true n117_R n117_T (0x3300330000000000,4,[0,2,4],false) :=
  mkSlice (w := 40) n117_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s38 : SliceProp true n117_R n117_T (0xffff0000,4,[1,3,2,0],false) :=
  mkSlice (w := 16) n117_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s39 : SliceProp true n117_R n117_T (0x333300000000,4,[0,2,3],false) :=
  mkSlice (w := 32) n117_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s40 : SliceProp true n117_R n117_T (0xffff000000000000,5,[1,2,0,3],false) :=
  mkSlice (w := 48) n117_B n60_B n60_L (by decide +kernel)
def n117_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,5,4],false),(0xcccccccccccccccc,9,[2,0,3,4,5],false),(0xf0f0f0f0f0f0f0f,6,[3,1,5,0,4],false),(0xff00ff,4,[2,1,0,4],false),(0xff00ff00ff00ff00,8,[1,0,2,5,4],false),(0x333300003333,5,[0,2,3,5],false),(0xffffffff,7,[1,3,2,0,4],false),(0x1111111111111111,5,[3,5,4,2],false),(0x8888888888888888,4,[2,3,4,5],false),(0xa5a5a5a5a5a5a5a5,7,[1,3,5,0,4],false),(0x5050505050505050,5,[1,3,5,4],false),(0x5500550055005500,6,[1,5,4,2],false),(0x5555000055550000,5,[1,3,5,2],false),(0xaaaa0000aaaa0000,4,[1,2,3,5],false),(0x55555555,4,[4,1,3,2],false),(0xaaaaaaaa00000000,4,[2,1,3,4],false),(0x3030303,4,[3,0,4],false),(0xc0c0c0c0c0c0c0c,5,[3,0,4,5],false),(0xc0c0c0c0c0c0c0c0,5,[0,4,3,5],false),(0x3300330033003300,6,[5,0,2,4],false),(0xcc00cc00cc00cc00,6,[0,2,4,5],false),(0xcccc3333cccc3333,9,[2,0,3,1,5],false),(0xcccc0000cccc,5,[0,2,3,5],false),(0xcccc0000cccc0000,5,[2,0,3,5],false),(0x33333333,6,[3,0,2,4],false),(0xcccccccc00000000,8,[2,0,3,4],false),(0xf00ff00ff00ff00f,6,[2,1,0,5,4],false),(0xf000f0,3,[1,0,4],false),(0xf000f000f000f00,5,[1,5,0,4],false),(0xf000f000f000f000,5,[1,0,5,4],false),(0xf0f00f0ff0f00f0f,6,[1,0,3,5,2],false),(0xf0f0f0f,5,[3,1,0,4],false),(0x303030300000000,4,[3,0,4],false),(0xf0f0f0f000000000,5,[1,0,3,4],false),(0xff0000ffff0000ff,7,[1,0,2,5,3],false),(0xff00ff00,5,[1,0,2,4],false),(0xff00ff00000000,4,[2,1,0,4],false),(0x3300330000000000,4,[0,2,4],false),(0xffff0000,4,[1,3,2,0],false),(0x333300000000,4,[0,2,3],false),(0xffff000000000000,5,[1,2,0,3],false)]
theorem n117_Z_ok : ∀ s ∈ n117_Z, SliceProp true n117_R n117_T s := by
  simp only [n117_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n117_s0
  · exact n117_s1
  · exact n117_s2
  · exact n117_s3
  · exact n117_s4
  · exact n117_s5
  · exact n117_s6
  · exact n117_s7
  · exact n117_s8
  · exact n117_s9
  · exact n117_s10
  · exact n117_s11
  · exact n117_s12
  · exact n117_s13
  · exact n117_s14
  · exact n117_s15
  · exact n117_s16
  · exact n117_s17
  · exact n117_s18
  · exact n117_s19
  · exact n117_s20
  · exact n117_s21
  · exact n117_s22
  · exact n117_s23
  · exact n117_s24
  · exact n117_s25
  · exact n117_s26
  · exact n117_s27
  · exact n117_s28
  · exact n117_s29
  · exact n117_s30
  · exact n117_s31
  · exact n117_s32
  · exact n117_s33
  · exact n117_s34
  · exact n117_s35
  · exact n117_s36
  · exact n117_s37
  · exact n117_s38
  · exact n117_s39
  · exact n117_s40
def n117_C : List (Nat × List (Nat × Nat × Nat)) := [(13,[]),(8,[]),(3,[]),(0,[]),(14,[]),(2,[]),(27,[]),(5,[]),(36,[]),(29,[]),(7,[]),(10,[]),(20,[]),(23,[]),(33,[]),(31,[]),(17,[]),(19,[]),(11,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(6,[]),(1,[]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(0,2,4)]),(1,[(2,2,4)]),(28,[]),(12,[]),(29,[(1,1,3)]),(40,[]),(39,[]),(25,[]),(9,[]),(16,[]),(32,[]),(2,[(0,1,4)]),(11,[(0,0,2)]),(6,[(0,0,4)]),(10,[(0,0,3)]),(31,[(0,1,3)]),(28,[(0,0,3)]),(1,[(0,0,1)]),(18,[]),(2,[(0,1,3)]),(19,[(1,1,3)]),(15,[]),(21,[(1,0,1)]),(20,[(1,0,2)]),(11,[(0,2,3)]),(1,[(0,0,3),(1,1,5)]),(2,[(0,2,3)]),(38,[]),(18,[(1,0,1)]),(1,[(1,1,3),(1,0,1)]),(1,[(1,0,1),(1,1,3)]),(23,[(1,0,1)]),(1,[(1,0,1),(2,1,3)]),(19,[(1,1,2),(1,1,3)]),(11,[(3,0,2)]),(5,[(0,2,3)]),(40,[(1,1,2)]),(33,[(1,1,3)]),(23,[(3,0,1)]),(23,[(0,1,2),(1,0,4)]),(10,[(0,1,2)]),(2,[(0,0,3)]),(29,[(2,1,3)]),(26,[(1,2,4)]),(2,[(2,0,3)]),(22,[]),(22,[(0,2,3)]),(5,[(2,2,3)]),(17,[(0,0,3)]),(25,[(1,0,1),(1,1,3)]),(25,[(1,1,3),(1,0,1)]),(37,[(1,0,1)]),(2,[(0,0,2)]),(18,[(2,0,1)]),(19,[(2,1,3),(1,1,2)]),(1,[(2,1,3),(1,0,1)]),(33,[(2,1,3)]),(20,[(3,0,2)]),(6,[(3,3,4)]),(25,[(1,0,1)]),(29,[(0,0,3)]),(33,[(0,0,3)]),(24,[]),(10,[(3,0,3)]),(29,[(3,0,3)]),(33,[(3,0,3)]),(37,[]),(19,[(1,1,2)]),(6,[(0,0,4),(1,3,5)]),(6,[(0,0,4),(2,3,5)]),(25,[(1,0,1),(3,3,4)]),(23,[(0,2,3)]),(10,[(0,0,3),(0,1,2)]),(23,[(2,2,3)]),(26,[(0,1,4)]),(7,[(0,1,3)]),(24,[(0,0,3)]),(7,[(0,0,1)]),(18,[(0,2,3)]),(1,[(1,0,1),(0,2,5)]),(26,[]),(12,[(0,1,2)]),(1,[(1,0,1),(0,4,5)]),(1,[(1,0,1),(3,4,5)]),(11,[(0,1,3)]),(10,[(2,1,2)]),(18,[(2,2,3)]),(19,[(1,1,2),(0,0,4)]),(25,[(1,0,1),(2,2,4)]),(25,[(1,0,1),(0,2,3)]),(1,[(1,0,1),(0,2,3)]),(11,[(3,2,3)]),(31,[(3,1,3)]),(25,[(1,0,1),(1,1,2)]),(1,[(1,0,1),(0,2,4)]),(11,[(2,0,1),(2,3,4)]),(11,[(2,0,1)]),(2,[(0,0,2),(2,1,5)]),(11,[(2,0,1),(3,1,3)]),(11,[(3,1,3)]),(25,[(2,0,2),(1,0,1)]),(25,[(1,0,1),(3,2,4)]),(1,[(3,0,1)]),(25,[(3,0,1)]),(20,[(3,0,1)]),(19,[(3,1,2)]),(1,[(2,0,1),(2,2,5)]),(25,[(2,0,1),(2,2,4)]),(40,[(3,2,3)]),(17,[(0,0,1)]),(23,[(0,1,2)]),(9,[(0,0,4)]),(1,[(2,0,1),(0,1,2)]),(32,[(0,0,1)]),(23,[(3,1,2)]),(1,[(2,0,1),(3,1,2)]),(1,[(2,0,1),(0,2,3)]),(2,[(0,0,4)]),(2,[(2,0,4)]),(1,[(2,0,1),(0,2,4)]),(25,[(2,0,1)]),(12,[(0,2,3)]),(9,[(0,2,3)]),(18,[(1,0,1),(0,2,3)]),(12,[(3,2,3),(2,1,4)]),(18,[(0,2,3),(1,0,1)]),(7,[(3,1,3),(2,0,4)]),(12,[(3,2,3)]),(7,[(3,1,3)]),(1,[(0,1,2),(1,0,5)]),(12,[(3,0,3)]),(25,[(0,1,2),(1,0,4)]),(37,[(3,0,1)]),(1,[(0,1,2),(2,0,5)]),(25,[(0,1,2),(1,1,3)]),(40,[(0,2,3)]),(24,[(0,0,1)]),(1,[(0,1,2)]),(9,[(0,0,3)]),(2,[(3,1,3)]),(25,[(0,1,2)]),(4,[]),(1,[(3,1,2),(1,1,3)]),(16,[(2,0,1)]),(17,[(2,0,1)]),(25,[(3,1,2),(1,1,3)]),(24,[(2,0,1)]),(1,[(3,1,2)]),(1,[(3,1,2),(0,0,3)]),(17,[(0,2,3)]),(5,[(0,1,3)]),(25,[(3,1,2)]),(1,[(3,0,3),(3,1,2)]),(19,[(0,1,3)]),(1,[(0,1,3)]),(25,[(0,1,3)]),(25,[(1,1,3)]),(1,[(2,1,3)]),(10,[(0,1,2),(3,0,3)]),(7,[(0,0,2)]),(7,[(0,0,2),(0,0,1)]),(21,[]),(1,[(0,0,2),(1,1,3)]),(1,[(3,0,2),(1,1,3)]),(25,[(3,0,2),(1,1,3)]),(28,[(2,0,1)]),(34,[]),(1,[(0,2,3),(1,1,3)]),(34,[(0,3,4)]),(1,[(1,1,3),(0,2,5)]),(25,[(1,1,3),(0,2,4)]),(1,[(1,1,3),(0,2,4)]),(11,[(2,0,1),(2,2,4)]),(25,[(1,1,3),(0,2,3)]),(29,[(2,0,2)]),(35,[]),(1,[(0,2,4),(1,1,3)]),(1,[(2,1,3),(2,4,5)]),(19,[(2,1,3)]),(20,[(2,0,2)]),(25,[(2,1,3)]),(25,[(3,1,3)]),(19,[(3,1,3)]),(24,[(3,1,3)]),(1,[(3,1,3),(0,0,2)]),(1,[(3,0,2),(3,1,3)]),(25,[(3,0,2),(3,1,3)]),(5,[(2,1,3),(2,2,4)]),(1,[(3,1,3),(0,2,4)]),(6,[(3,3,4),(3,0,4)]),(10,[(0,1,2),(0,0,3)]),(31,[(0,1,3),(2,2,4)]),(7,[(2,0,2)]),(1,[(0,2,4),(2,0,3)]),(34,[(0,0,4)]),(1,[(0,0,2),(1,1,5)]),(25,[(0,0,2)]),(1,[(3,0,2),(1,1,5)]),(25,[(3,0,2),(1,1,4)]),(25,[(3,0,2)]),(10,[(0,1,2),(2,0,4)]),(25,[(3,0,2),(1,1,2)]),(1,[(3,0,2),(0,2,4)]),(35,[(3,0,3)]),(28,[(2,0,1),(2,3,4)]),(25,[(3,0,2),(0,2,3)]),(25,[(2,0,2),(3,0,2)]),(25,[(3,0,2),(1,2,3)]),(25,[(3,2,3),(3,0,2)]),(28,[(0,0,2)]),(31,[(0,1,2)]),(25,[(0,0,3),(1,1,4)]),(2,[(3,1,4)]),(20,[(0,1,2),(1,0,4)]),(1,[(0,0,3),(2,1,5)]),(1,[(0,0,3),(2,2,5)]),(25,[(0,0,3),(2,2,4)]),(30,[]),(1,[(2,2,3),(0,0,3)]),(17,[(2,0,2)]),(1,[(0,0,3),(2,2,3)]),(31,[(2,0,3)]),(1,[(0,0,3),(0,2,4)]),(25,[(0,0,3)]),(1,[(1,0,3),(3,1,5)]),(25,[(1,0,3),(3,1,4)]),(25,[(1,0,3)]),(19,[(1,2,3)]),(1,[(1,0,3),(0,2,5)]),(20,[(1,0,3)]),(1,[(1,0,3),(0,2,4)]),(1,[(0,2,4),(1,0,3)]),(25,[(1,0,3),(3,2,4)]),(1,[(1,0,3),(0,4,5)]),(1,[(1,0,3),(3,4,5)]),(19,[(1,2,3),(0,0,4)]),(12,[(2,1,2)]),(25,[(2,0,3),(1,1,4)]),(19,[(2,2,3)]),(1,[(2,0,3),(2,2,5)]),(25,[(2,0,3),(2,2,4)]),(1,[(2,0,3),(0,2,3)]),(17,[(0,0,2)]),(31,[(0,0,3)]),(20,[(2,1,2)]),(1,[(2,0,3),(0,2,4)]),(25,[(2,0,3)]),(1,[(3,0,3),(1,1,5)]),(25,[(3,0,3),(1,1,4)]),(1,[(3,0,3),(2,2,5)]),(25,[(3,0,3)]),(1,[(3,0,3),(0,2,4)]),(1,[(0,2,3),(1,1,5)]),(25,[(0,2,3),(1,1,4)]),(25,[(0,2,3)]),(25,[(2,2,3),(1,1,4)]),(25,[(2,2,3)]),(12,[(0,1,2),(2,0,4)]),(1,[(0,2,4),(1,1,5)]),(6,[(3,0,4)]),(1,[(0,2,4),(0,3,5)]),(19,[(2,0,3)]),(20,[(0,0,3)]),(20,[(3,0,3)]),(1,[(0,2,4),(1,0,5)]),(25,[(2,0,2),(1,1,4)]),(1,[(0,2,4),(2,0,5)]),(20,[(1,2,3)]),(1,[(0,2,4),(1,3,5)]),(11,[(3,1,2)]),(1,[(0,2,4),(2,3,5)])]
def n117_t : Tabs := (n117_C.map (mkCut true n117_Z),[],[[]],[5,7,9,11,13,15,22,23,24,26,27,30,31,37,39,41,43,44,45,46,47,54,55,56,58],[0,1,2,3,4,6,8,10,12,14,16,17,18,19,20,21,25,28,29,32,33,34,35,36,38,40,42,48,49,50,51,52,53,57,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_tp : TabsP true n117_R n117_T n117_t :=
  mkTabsP (cutsGood n117_Z_ok (by decide +kernel)) (by decide +kernel)
def n117_PM : List Nat := [32,0x80,0x200,0x800,0x2000,0x8000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x40000000,0x80000000,0x2000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000]
def n117_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000,0x10000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x40000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n117_C16 := toC16 n117_t.cuts
def n117_K16 := toC16 (n117_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_cfg : DagCfg true n117_R n117_T n117_E n117_t 304 304 549755813887 25 39 549755813888 0x1000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n117_PM n117_QM n117_C16 n117_K16 := mkDagCfg n117_B n117_tp (by decide +kernel)
def n117_d3_0 : List (List Nat) := [[w174,w199,w204,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l3_0 : LevelN true n117_T 3 n117_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n117_cfg (LevelN_nil true n117_T 2) rfl rfl (by decide +kernel)
def n117_d3 : List (List Nat) := n117_d3_0
theorem n117_l3 : LevelN true n117_T 3 n117_d3 := n117_l3_0
def n117_x3 := toC16 n117_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len3 : 1 = n117_d3.length := by decide +kernel
def n117_d4_0 : List (List Nat) := [[w19,w168,w200,w222,w230],[w19,w183,w200,w203,w230],[w5,w19,w168,w200,w222],[w15,w174,w199,w222,w230],[w104,w157,w161,w207,w222],[w107,w157,w200,w203,w230],[w12,w104,w157,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_0 : LevelN true n117_T 4 n117_d4_0 :=
  levelStep_fast (nl := 1) (nx := n117_x3) (hintWords 512 7 [0x130]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4 : List (List Nat) := n117_d4_0
theorem n117_l4 : LevelN true n117_T 4 n117_d4 := n117_l4_0
def n117_x4 := toC16 n117_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len4 : 7 = n117_d4.length := by decide +kernel
def n117_d5_0 : List (List Nat) := [[w132,w155,w167,w195,w222,w236],[w132,w155,w183,w195,w198,w222],[w64,w157,w167,w191,w230,w236],[w20,w132,w175,w200,w230,w236],[w132,w157,w175,w195,w198,w230],[w132,w157,w178,w195,w198,w222],[w157,w168,w198,w200,w222,w230],[w157,w183,w198,w200,w203,w230],[w16,w19,w183,w200,w222,w230],[w157,w183,w200,w203,w211,w222],[w10,w16,w157,w183,w200,w222],[w19,w104,w168,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_0 : LevelN true n117_T 5 n117_d5_0 :=
  levelStep_fast (nl := 7) (nx := n117_x4) (hintWords 512 7 [0x1108530249245a49,0x1f4a931981108531,0x132980180c54]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_1 : List (List Nat) := [[w104,w157,w168,w200,w222,w235],[w19,w104,w183,w200,w203,w222],[w13,w104,w157,w198,w200,w222],[w16,w104,w157,w181,w200,w222],[w119,w171,w174,w200,w230,w236],[w132,w174,w199,w222,w230],[w119,w174,w178,w200,w222,w236],[w104,w130,w157,w161,w198,w222],[w65,w104,w157,w161,w198,w222],[w40,w104,w157,w198,w203,w230],[w40,w104,w157,w198,w205,w222],[w19,w104,w157,w200,w203,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_1 : LevelN true n117_T 5 n117_d5_1 :=
  levelStep_fast (nl := 7) (nx := n117_x4) (hintWords 512 7 [0x151046f37cc4de54,0x276669c24924c048,0x124924924a793a9e,0x9e68604fa7ca89d,0x13113cd4a227]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_2 : List (List Nat) := [[w19,w104,w157,w200,w205,w222],[w16,w107,w157,w200,w222,w230],[w40,w83,w104,w157,w198,w203],[w19,w83,w104,w157,w200,w203],[w61,w157,w166,w200,w222,w236],[w40,w104,w157,w203,w211,w222],[w10,w16,w40,w104,w157,w222],[w40,w104,w198,w203,w221,w222],[w40,w104,w157,w203,w222,w235],[w16,w40,w85,w104,w157,w222],[w124,w157,w166,w200,w222,w236],[w104,w157,w200,w206,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_2 : LevelN true n117_T 5 n117_d5_2 :=
  levelStep_fast (nl := 7) (nx := n117_x4) (hintWords 512 7 [0xc0de606e3726a27,10]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_3 : List (List Nat) := [[w104,w107,w157,w200,w203,w222],[w104,w157,w200,w203,w220,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_3 : LevelN true n117_T 5 n117_d5_3 :=
  levelStep_fast (nl := 7) (nx := n117_x4) (hintWords 512 7 [0x26d35]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5 : List (List Nat) := ((n117_d5_0 ++ n117_d5_1) ++ (n117_d5_2 ++ n117_d5_3))
theorem n117_l5 : LevelN true n117_T 5 n117_d5 := (LevelN_append (LevelN_append n117_l5_0 n117_l5_1) (LevelN_append n117_l5_2 n117_l5_3))
def n117_x5 := toC16 n117_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len5 : 38 = n117_d5.length := by decide +kernel
def n117_d6_0 : List (List Nat) := [[w127,w157,w167,w200,w222,w230,w236],[w127,w157,w183,w198,w200,w222,w230],[w130,w157,w167,w200,w222,w230,w236],[w130,w157,w183,w198,w200,w222,w230],[w132,w155,w157,w175,w200,w230,w236],[w132,w155,w167,w200,w222,w230,w236],[w132,w155,w183,w195,w200,w222,w236],[w132,w155,w183,w198,w200,w222,w230],[w64,w157,w167,w200,w222,w230,w236],[w65,w157,w167,w200,w222,w230,w236],[w132,w157,w166,w200,w222,w230,w236],[w132,w157,w167,w191,w222,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_0 : LevelN true n117_T 6 n117_d6_0 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x2888442110c1443,0x4c01730241108842,0x4c80e3d16cc44b31,0x25cc8143d]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_1 : List (List Nat) := [[w132,w157,w167,w195,w222,w230,w236],[w132,w157,w175,w182,w200,w230],[w132,w157,w175,w195,w200,w230,w236],[w132,w157,w175,w198,w200,w230],[w132,w157,w178,w195,w200,w222,w236],[w132,w157,w178,w198,w200,w222,w230],[w64,w157,w183,w191,w200,w230,w236],[w21,w132,w183,w200,w222,w230,w236],[w20,w132,w183,w200,w222,w230,w236],[w132,w157,w183,w195,w198,w222,w230],[w16,w157,w183,w198,w200,w222,w230],[w19,w132,w183,w198,w200,w222,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_1 : LevelN true n117_T 6 n117_d6_1 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x941603018040130,0x2c4a25018000603,0x110884f221126933,0x1408c4922124924f,0x14489350282c4b34,0x1e6407168966a44,0x4d2624902ccc0a07,0x11088429c4de6d35,0x2a4e09254]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_2 : List (List Nat) := [[w62,w104,w157,w182,w200,w222],[w62,w104,w157,w198,w200,w222],[w104,w127,w157,w167,w191,w222,w236],[w24,w104,w127,w157,w200,w222,w236],[w64,w104,w157,w167,w191,w222,w236],[w24,w64,w104,w157,w200,w222,w236],[w16,w157,w183,w200,w211,w222],[w10,w132,w157,w183,w198,w200,w222],[w104,w157,w168,w198,w200,w222],[w104,w157,w183,w198,w200,w203,w222],[w16,w19,w104,w183,w200,w222],[w16,w104,w157,w183,w200,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_2 : LevelN true n117_T 6 n117_d6_2 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x2f00004002f,0x1a0c65d2e9745e00,0xb4d45e349a48844,0x18a806030066400,0x1500c06020127254,0x80806020180c06,0x1500406078100c02,0x180c802a4e8933a,0x180c06032026c06,0x180c06320180d3b,0x180c4422018de06,0x1f4c93d9bce40d3c,0x1500c0637cf88863,0x100c069e9527606,0x20e7006410180c04,0x150a86f9e1100402,0xd13f]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_3 : List (List Nat) := [[w104,w132,w157,w181,w198,w200,w222],[w109,w132,w157,w183,w198,w200,w222],[w121,w174,w200,w222,w230,w236],[w57,w174,w200,w222,w230,w236],[w132,w171,w174,w200,w230,w236],[w132,w173,w174,w200,w222,w230],[w0,w132,w174,w200,w222,w230],[w58,w104,w174,w200,w222,w236],[w104,w127,w173,w174,w200,w222],[w132,w171,w174,w178,w200,w222,w236],[w104,w119,w171,w174,w200,w222,w236],[w104,w120,w157,w172,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_3 : LevelN true n117_T 6 n117_d6_3 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x15404549f9448855,0x287a0a05828a84f,0x2c160b0582c163d,0xf4140a050284a25,0x2c160b059207a48,0x500140a12894160b,0x2c903d1202c163d,0x2c4a250582c160b,0x2c8c3d4d0f5340b,0x26d340b0582c4a25,0x94164602010160b,0x280160ba08948c25,0x2c160b058f5403d,0x180140a2402942a1,0xbd460a240bc142f,0x1b0d86c2e9745e2f,0x180d82f361b1342f,0x107b422e975425e,0x1814660a002a840b,0x280207]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_4 : List (List Nat) := [[w56,w104,w157,w172,w200,w222,w236],[w100,w123,w157,w178,w200,w222,w236],[w59,w100,w157,w178,w200,w222,w236],[w81,w132,w155,w157,w195,w222,w236],[w40,w83,w132,w157,w198,w222,w230],[w104,w127,w146,w157,w195,w222,w236],[w40,w104,w127,w157,w198,w222,w230],[w104,w127,w157,w195,w198,w222],[w49,w104,w130,w157,w200,w222,w236],[w46,w104,w130,w146,w200,w222,w236],[w104,w130,w146,w157,w195,w222,w236],[w104,w130,w157,w161,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_4 : LevelN true n117_T 6 n117_d6_4 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x2b07a34559800207,0x1a460bf189a40002,0x1a4d0681e1a182c1,0x2860301978d069]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_5 : List (List Nat) := [[w40,w104,w130,w157,w198,w222,w230],[w104,w130,w147,w157,w200,w222,w236],[w46,w104,w130,w157,w198,w200,w222],[w104,w130,w157,w195,w198,w222],[w49,w65,w104,w157,w200,w222,w236],[w104,w132,w146,w155,w195,w222,w236],[w65,w104,w146,w157,w195,w222,w236],[w64,w104,w146,w157,w195,w222,w236],[w65,w104,w157,w161,w200,w222,w236],[w104,w132,w157,w161,w198,w222,w230],[w40,w104,w132,w155,w198,w222,w230],[w16,w40,w104,w157,w198,w222,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_5 : LevelN true n117_T 6 n117_d6_5 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x1a4d269152fe8669,0x1a0d03c343058269,0xc06031b1a0d269,0xa80544a1d100601,0x84f4631d140c51,0x2318181ec6]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_6 : List (List Nat) := [[w19,w40,w104,w132,w198,w222,w230],[w42,w104,w132,w157,w198,w222,w230],[w104,w132,w152,w157,w195,w198,w222],[w41,w104,w132,w157,w198,w222,w230],[w104,w132,w155,w157,w195,w198,w222],[w78,w132,w157,w195,w198,w222,w230],[w16,w104,w157,w195,w198,w222],[w104,w157,w198,w200,w203,w230],[w104,w157,w198,w200,w205,w222],[w16,w19,w104,w157,w200,w222,w230],[w107,w132,w157,w198,w200,w222,w230],[w40,w83,w104,w127,w157,w198,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_6 : LevelN true n117_T 6 n117_d6_6 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x11092022898c0c55,0x89202249ca6a51,0x893319a9445449,0x204783c011a19249,0x80406010080c02,0x3366e02340080427,0x11088441a8d478cd,0x9c79451ad1c7844,0xf07868340f0d0ce,0x520783c669b8dc3c,0x31963c138f28c35,0x51c8844341a0a268,0x4e1040613d269063,0xa49559e06]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_7 : List (List Nat) := [[w16,w40,w83,w104,w157,w198,w222],[w19,w40,w83,w104,w132,w198,w222],[w83,w104,w157,w198,w200,w203],[w16,w19,w83,w104,w157,w200,w222],[w104,w127,w157,w166,w200,w222,w236],[w61,w157,w178,w200,w222,w236],[w127,w157,w166,w178,w200,w222,w236],[w104,w114,w127,w157,w198,w200,w222],[w16,w40,w104,w157,w211,w222],[w40,w104,w132,w157,w198,w209,w222],[w10,w40,w104,w132,w157,w198,w222],[w40,w104,w157,w198,w203,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_7 : LevelN true n117_T 6 n117_d6_7 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x11004630118db94a,0x11088442218c883c,0x35e96de22111bccd,0x1a9644221404f4a,0x4000705001b882,0x29860001008000,0x5304e2a003800000,0x145d263349a45824,0x3a5d20201534c6e9,0x208040203019d2e9,0x538926328d38c682,0x1f4fa273ebb4faec,0x1f4fa7da5514fb4d,0x1f4deee379f69e7d,0xc0c67d3ed40fa51]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_8 : List (List Nat) := [[w16,w40,w104,w157,w222,w235],[w40,w85,w104,w132,w157,w198,w222],[w40,w104,w109,w132,w157,w198,w222],[w104,w123,w157,w166,w200,w222,w236],[w59,w104,w157,w166,w200,w222,w236],[w64,w104,w157,w166,w200,w222,w236],[w123,w157,w166,w178,w200,w222,w236],[w59,w157,w166,w178,w200,w222,w236],[w64,w157,w166,w178,w200,w222,w236],[w132,w166,w174,w178,w200,w222,w236],[w9,w64,w157,w178,w200,w236],[w47,w104,w132,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_8 : LevelN true n117_T 6 n117_d6_8 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x1bca263a818cc663,0x18d8c6307b40de63,0xaa202012090551,0x2806062a944c623,0xf468ab05004c003,0x1c00057a8f6a4ac,0x1c00000381c0e00,0x11088442789dec07,0xa00f]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_9 : List (List Nat) := [[w16,w84,w104,w157,w198,w200,w222],[w16,w104,w157,w200,w211,w222,w233],[w104,w157,w198,w200,w206,w222],[w16,w104,w114,w157,w198,w200,w222],[w16,w45,w104,w157,w200,w211,w222],[w104,w132,w157,w200,w210,w216,w222],[w104,w157,w200,w203,w211,w222],[w10,w16,w104,w157,w200,w222],[w104,w157,w198,w200,w203,w214,w222],[w19,w104,w157,w200,w203,w222],[w104,w157,w198,w200,w203,w221,w222],[w104,w157,w200,w203,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_9 : LevelN true n117_T 6 n117_d6_9 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x54cc604a99b8c602,0x180c06030180c06,0x1100c68378180c06,0x10c6e901008c644,0x1f4fa6331b36720f,0x9cfa7da698d9acd,0x1a0c66e37488c627,0x10080427810c668,0x1a00802012080802,0x10093a341a00863,0x478894e318100863,0x1f4fb54220f0d063,0x5544e273e9f4fa7d,0x52e8e7d9e9a0d07d,0x53c6063319f4fa7d,0x488d0443418cfa6f,0x110d07d221a2a063,0x1a08844221408868,0x1a08926]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_10 : List (List Nat) := [[w16,w104,w107,w157,w200,w222],[w16,w104,w157,w200,w222,w223],[w16,w85,w104,w157,w200,w222],[w104,w132,w157,w198,w200,w213,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_10 : LevelN true n117_T 6 n117_d6_10 :=
  levelStep_fast (nl := 38) (nx := n117_x5) (hintWords 512 7 [0x20aa8630349c0c06,0x80c83a48180c06,0x1a00c06340180402,0x4880c06278180c68,0x80406030180c06,0x48a4528910190402,0x90482341a24463,0x544c66834008d002,0x9202]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6 : List (List Nat) := (((n117_d6_0 ++ n117_d6_1) ++ (n117_d6_2 ++ (n117_d6_3 ++ n117_d6_4))) ++ ((n117_d6_5 ++ (n117_d6_6 ++ n117_d6_7)) ++ (n117_d6_8 ++ (n117_d6_9 ++ n117_d6_10))))
theorem n117_l6 : LevelN true n117_T 6 n117_d6 := (LevelN_append (LevelN_append (LevelN_append n117_l6_0 n117_l6_1) (LevelN_append n117_l6_2 (LevelN_append n117_l6_3 n117_l6_4))) (LevelN_append (LevelN_append n117_l6_5 (LevelN_append n117_l6_6 n117_l6_7)) (LevelN_append n117_l6_8 (LevelN_append n117_l6_9 n117_l6_10))))
def n117_x6 := toC16 n117_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len6 : 124 = n117_d6.length := by decide +kernel
def n117_d7_0 : List (List Nat) := [[w132,w157,w183,w200,w222,w228,w236],[w104,w125,w157,w200,w222,w230,w236],[w104,w132,w155,w183,w200,w222,w236],[w104,w132,w157,w175,w200,w230,w236],[w104,w132,w157,w182,w200,w222,w230],[w125,w157,w183,w200,w222,w230,w236],[w127,w157,w183,w200,w222,w230,w236],[w130,w157,w183,w200,w222,w230,w236],[w132,w152,w157,w183,w200,w222,w230,w236],[w132,w155,w157,w183,w200,w222,w230,w236],[w132,w155,w183,w200,w222,w230,w236],[w46,w132,w183,w200,w222,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_0 : LevelN true n117_T 7 n117_d7_0 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x140000000000000,0x4a03028000a00,0x940000000000000,0x280601018000025,0xc06030000c060a,0xc0e03008040003,0xc06341980c0203,0xd86a090180c0c06,0xc060e018180600,0xc1603018140603,0x6030580c0003,0xc46050480c0a01,0xc060f0780c0003,0x2c0601018046c0f,0xc06000180c1603,0xc060b0182c0600,0x400030580c1603,0x1806000300c0603,0x2c0601018d87203,0xc00030182c1603,0xc02010000c0603,0xec66030080c062a,0x2c06060180c1e03,0x81c03018086c3c,0xc0203000240603,0x2c060a0180c0200,0xc4a030180c6825,0xc06030181c0003,0x944a030180c0607,0x1000201000000600,0xb08442000288200,0x980000000,0xe00000000007,0x45988000000,0x280601008000603,0xc0603151088403,0xc06070000c0732,0xc06030181c0603,0x1c1647018006d33,0x4d01603238405405,0xc06010000c0605,0x4d4060b128940647,0xc06030180c0603,0xc06001b4dc0736,0xc160b1280c0646,0x940603008000603,0xc06030180c0603,0x18004a25]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_1 : List (List Nat) := [[w132,w157,w167,w200,w222,w230,w236],[w28,w132,w157,w200,w222,w230,w236],[w132,w157,w175,w183,w200,w230,w236],[w132,w157,w175,w200,w230,w236],[w8,w132,w157,w183,w200,w230,w236],[w132,w157,w178,w183,w200,w222,w236],[w132,w157,w178,w200,w222,w230,w236],[w132,w157,w182,w183,w200,w222,w230],[w132,w157,w183,w191,w200,w222,w230,w236],[w132,w157,w183,w195,w200,w222,w230,w236],[w132,w157,w183,w198,w200,w222,w230],[w5,w127,w157,w183,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_1 : LevelN true n117_T 7 n117_d7_1 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x904a0b9ccca7130,0x12816251282c1425,0x1c0e03018949535,0x4f04b3b128944b3a,0xc060b058944a25,0xc06031280c1603,0x1c06030180c0e00,0x2c0603008000603,0x944a030180c9a4c,0x1c0601008000600,0xc064e018040603,0x6031282c060b,0xc4a031280c0003,0x4f48c030180c0603,0x944a03139180603,0x40e070081c0207,0x40e010381c0200,0x1c9c010180c0e01,0x1c0000038040e01,0xc0734058941625,0xe0b2302c8c0b,0xe0b038000007,0x9c4a0301cf80007,0xc6c25139184b3f,0x1c0600000040646,0x2c06030180c0603,0xc4a03018941603,0xc4a250180c0603,0x406030380c0203,0xc0605008002003,0xc06050580c0a03,0x625018940003,0xc1e0f0180c0003,0xc4a250189c1e03,0xc0e03008040003,0x1414030800c0203,0x6039d02c0603,0xe80030180c0607,0x3c06001b5044a03,0xc02030180c8c03,0xc1603018040052,0x1180603018ec4a0b,0x603128944a03,0xc1e030180c073d,0x1e860ba100c0003,0x510164b0381e7603,0x5027d3c01cea6c12,0x14a6346290944b45,0x1268e2512894a533,0x1566e55248942425,0x1104a25128944a25,0x1541f41129104b3f,0x968a542a0948c44,0xb0003f050009249,0,0x15c5e00050001400,0xb4000000000002d,0x1145a00]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_2 : List (List Nat) := [[w83,w104,w132,w157,w182,w200,w222],[w104,w122,w157,w183,w200,w222,w236],[w8,w104,w125,w157,w200,w222,w236],[w66,w104,w157,w200,w222,w236],[w127,w142,w157,w183,w200,w222,w236],[w51,w127,w157,w183,w200,w222,w236],[w62,w104,w127,w157,w183,w200,w222,w236],[w62,w104,w157,w183,w200,w222,w236],[w62,w104,w157,w200,w222,w236],[w104,w127,w157,w167,w200,w222,w236],[w28,w104,w127,w157,w200,w222,w236],[w104,w127,w157,w182,w183,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_2 : LevelN true n117_T 7 n117_d7_2 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0xc02030080c0603,0x8060e018ec0606,0xc00030100c1203,0xd8b601000000603,0x50001400,0x41a00050000000,0xba5d178001401,93,0x4e5e00000545e,0x301800ba5d,0x1c0e00008cc0200,0x12001a0000c00,0x18000e0000c0606,0xcc0001008000603,0x41209000180c00,0x1c0207008040201,0x1c0e07038040e01,0x280e070081c0e01,0x41401050041401,0x28020a008000200,0xe60199806601,0x1cc033300cc0e00,0x188c2111381c0000,0x2800070001cc227,0x40200000000e00,0x1c0000000005800,0x150000a000000000,0x194000000000c854,0x6432000002a,0x28000017828582c,0x1c0e0a038bc140a,0x1505e0a05180142f,0xa8cc2f0381c5e64,0x1c000a321905e2f,0xac5400000285e00,0x20700028002f,0x5e00,0xba5d178001400,93,0xce5e00002905e,0x34140000028ba5d,0x341a0d06828142f,0x340e0d000000e33,0x1400050341a0d,0x28000a,0xbcba00050001400,0x1785e00000345e5d,0x340000068bcbc2f,0x34ba672f176922a,0x174ba64320001a00,0x4c0000000028000a,0xcc660d038340e2d,0x28ba2c05174142c,0x1c000017974ba2f,0x1745c302e81c0000,0x174bb4a2e89cbc5d,0x341a0000000005d,0x5e000381c0000,93,0x5c30000004e5e,0x40200000005e2f,0x5e002e974d62f,47,0x5400000a8006c,0x1745e00360040348,0xba5d2e89c005e,93]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_3 : List (List Nat) := [[w104,w127,w157,w183,w191,w200,w222,w236],[w104,w127,w157,w183,w198,w200,w222],[w104,w132,w157,w177,w200,w222,w236],[w104,w132,w157,w167,w191,w222,w236],[w104,w132,w157,w175,w182,w200,w222],[w31,w104,w132,w157,w200,w222,w236],[w9,w104,w132,w157,w175,w200,w236],[w104,w132,w157,w175,w198,w200,w222],[w104,w132,w157,w197,w222,w236],[w8,w104,w132,w157,w182,w200,w222],[w104,w132,w157,w192,w200,w222,w236],[w8,w104,w132,w157,w191,w200,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_3 : LevelN true n117_T 7 n117_d7_3 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0xa85e0d038b41400,0x1c194a0052c0007,0x174dc643209cda0d,0x4c4a8542e8c0ba6e,0x1a0886831974882d,0x1b8de6f320aa925d,0x174c85d34950ba6e,0x18cba5d170c0ba69,0x110ba5d2e974ba63,0xa5d2f110d068,0xc0000028000600,0x2070001c0000,0xc0a00000400001,0x240002030000800,0x403000000002,0x181209000180408,0x4a7603010080606,0x804060100a994a,0x81602010180c02,0x80402010000403,0x600000001202,0x4f4000301800000f,0x22a001b00600,0x7600000cc0001,0x80c000482c0800,0x81200010081c00,0x181c00048240603,0x804000180c0400,0x80e07010082001,0x602010180406,0x402010080002,0x4000001c0400,0x1800000180c0402,0x6000000000,0x180c00000180000,0x110080f2203c0806,0x11088449f9107255,0x30884422110c644,0x1540c5522110884f,0x18c0406031249204,0x180444048080444,0xc0206031401c06,0x806060182c0601,0xc00030000c1603,0x18020b018200602,0x346602198040401,0x200202198040001,0x1602030180402,0x80408040080c00,0x80409010340400,0x408000080409,0xcc0200000000603,0xc00151b00001,0x24040200038043b,0x6030180c0400,0x380009048180000,0x80604018080006,0x18040d068080e01,0xc0002010080406,0x80002010080407,0x340c06068340402,0xc0606000180006,0xc06000000c06]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_4 : List (List Nat) := [[w8,w104,w132,w157,w198,w200,w222],[w29,w104,w132,w157,w200,w222],[w104,w132,w157,w182,w191,w200,w222],[w9,w104,w132,w157,w182,w200,w222],[w132,w157,w183,w200,w210,w222,w236],[w21,w104,w132,w183,w200,w222,w236],[w24,w104,w132,w157,w200,w222,w236],[w104,w132,w153,w183,w200,w222,w236],[w104,w132,w157,w176,w200,w222,w236],[w132,w157,w183,w198,w200,w211,w222],[w16,w104,w157,w183,w198,w200,w222],[w19,w104,w132,w183,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_4 : LevelN true n117_T 7 n117_d7_4 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x144d044021541e04,0x18aa63221a0a20c,0x804681e008aa04,0x1c8d00603008d009,0x189249341a07868,0x380406031a81c06,0x81c023b808ec02,0x8120f010180406,0xd8ec773b038040e,0x1d812023b0180c76,0x18ee363b0d8ec02,0x1e004093b808ee06,0x1804793b9e0ee5f,0x80c09030240406,0xc0803010240409,0x8f46d011b00202,0x80406030080c06,0x80402010080402,0xc0402010000409,0x86601010080003,0x2c0c02010a8d802,0x80402078180402,0x10080402,0x80402010080006,0xc0c010000c0600,0xc0603018180c06,0xc0a030180c0602,0xc0603038000603,0x100c00018180c03,0x140c06030180806,0x405406031f28606,0x180c060301c0402,0x40e020180c0806,0x80404030180c01,0x180003038080c03,0x1a9b4b010201002,6,0x180006000000000,0x80000000080406,0xc000603008000f,0x1c0007000000602,0x10000040001,0x180602020080006,0x403000000002,0x180c06000000408,0x1529c062a0180c06,0x180c0603010087e,0x100c04030180c54,0x180402010180406,0x180c06010181e04,0x18894f2a1500c49,0x1bea006320180c63,0x18080602544c806,0x180d4e032040c0f,0x180c06020110346,0x180c640301aa406,0x18c0c060303c0406,0x188802030180402,0x180d53030180c3c,0x180c04020100c04,0x18aa06031240c06,0x2128e54031240c06,0x5480c54030180c06,0x80c0f010190a54,0xa806030180402]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_5 : List (List Nat) := [[w23,w104,w132,w157,w200,w222],[w104,w132,w157,w183,w198,w200,w222,w235],[w25,w104,w132,w157,w183,w198,w200,w222],[w104,w111,w127,w157,w200,w222,w236],[w104,w111,w132,w157,w198,w222],[w81,w132,w157,w200,w222,w226,w236],[w104,w132,w157,w194,w200,w222,w236],[w104,w132,w157,w198,w200,w222,w226],[w73,w104,w132,w157,w200,w222,w236],[w104,w113,w132,w157,w198,w200,w222],[w75,w100,w127,w157,w200,w222,w236],[w75,w81,w127,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_5 : LevelN true n117_T 7 n117_d7_5 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x18c6630303c0c49,0x180c0603018c66f,0x18c1206030181206,0x18c926f24818c606,0x1241206248180c49,0x18de8424a109206,0x18c0c0937818de06,0x180c863798cde63,0x240c09248180c49,0x124a809030240c06,0x3ca86f3254cd063,0x126aa063401aa863,0x150780603110de64,0x28c60f2a1509e44,0x340e00000001400,0xbc5e2f178b00e2f,0x700000142c,0x1802030179785e07,0xa86031448b05e2c,0x1240449248086031,0x1540c062a9249249,0x1249249011249202,0x180449011240449,0x89206248089249,0x1240402248081e02,0x8aa06031549202,0xa914020783c1e51,0x1240c02461451451,0x18aa062a8081e06,0xb078081e02,11,0x8c120000134004d,0xc04000000c068d,0x1c0202058080604,0x80c06010341a02,0x80402030180406,0x81e020101c0600,0x80400010380402,0x1249223249249202,0x1a01e68248100c04,0x1448849319248868,0x154aa55249241849,0x1240476078180806,0x8c64907808920f,0xc04552a8240449,0x80e02008080003,0x602010180406,0x402010080002,0x80400010000c00,0x1108849030109204,0x1540c06021108844,0x1101202011101e02,0x110884427954aa02,0xbca00f2a9549249,0x1745e0a05028140a,0x281490178291e2f,0xc5122f300280000,0x24c0000060000031,0x5d000280000,0x178000000,0xc4628944804020a]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_6 : List (List Nat) := [[w75,w104,w127,w157,w191,w200,w222,w236],[w104,w132,w157,w191,w200,w208,w222,w236],[w75,w104,w132,w191,w200,w217,w222,w236],[w132,w157,w174,w200,w222,w230,w236],[w104,w127,w157,w174,w200,w222,w236],[w104,w132,w152,w174,w200,w222,w236],[w132,w174,w200,w222,w230,w236],[w104,w121,w174,w200,w222,w236],[w104,w127,w174,w200,w222,w236],[w104,w132,w171,w174,w200,w222,w236],[w104,w132,w173,w174,w200,w222],[w77,w104,w127,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_6 : LevelN true n117_T 7 n117_d7_6 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0xbc0e0d038005e00,0x14040204008062c,0x90160b1e828160a,0x2c4a0a050f4483d,0x1281648058901625,0x1181624241281624,0x1c16031282c8c0b,0x12846240581c1607,0x2814251282c160b,0x28140a05028140a,0x28000a05029202f,0x28140a050905e00,0x280e0a038280e0a,0x174140a300281a2f,0xbc482f120bcba2f,0xb05e5d179785e5e,0xc05e07000000e00,0x1745e272f0bc5e2e,0x2c08291182c085d,0x2816242502c160a,0xcc480b058cc1433,0x180471048081624,0x2040200406,0x28120903018160b,0xf415571e8281756,0xf4143d120287a0a,0x907a0a1e8901424,0x9416251e8287a0a,0x2c484805d60480b,0x11816242402c5224,0x120480bad1181759,0x484a48240904a48,0x281425091184a12,0x120484823120480a,0x28140a050289046,0x280c0b050180c0a,0x281556050280c0a,0x281406050280c0a,0x281406050280c0b,0x28140619828140a,0x181606030180c06,0x2c0c06058180c0b,0x240c09030240c06,0x381c06030240c06,0x28140a050281406,0x29200a05028140a,0x28480a05028140a,0x28140a05028140a,0x28155b05028140a,0x28143305028140a,0x905e5d17974140a,0x1785f5c2f0bc482f,0x150ba242e8905ea4,0x178485d32178ba64,0x10535d05810485e,0x90160b0582c140b,0xcc155e0502c1758,0x90160b198cc660a,0x8e2090102c4833,0x180408040080c06,0x180c0b05818480b,0x8d804360101209,0x100c0b020080804,0x10040405808160b,0xcc040b05812b20b,0x2c0c06059b0046c,0x570d802360cc040b,0x2c1c06198ccd833,0x81202010081202,0x80c0601038040e,0x812020302c0c0b,0x28580a160285809,0xb05e2c178b0142c,0xbc582f160bc582f,0x28140a05028140a,0x28140a05028140a,0x28140a05028140a,0x90140a05028200a,0x295128a180904824,0x6024120c0608a]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_7 : List (List Nat) := [[w104,w132,w157,w172,w200,w222,w236],[w100,w132,w157,w178,w200,w222,w236],[w81,w127,w157,w200,w222,w230,w236],[w81,w130,w157,w200,w222,w230,w236],[w81,w132,w152,w157,w200,w222,w230,w236],[w45,w81,w132,w157,w200,w222,w230,w236],[w81,w132,w155,w157,w200,w222,w230,w236],[w46,w81,w132,w157,w200,w222,w230,w236],[w81,w132,w157,w195,w222,w230,w236],[w81,w104,w127,w152,w157,w200,w222,w236],[w45,w81,w104,w127,w157,w200,w222,w236],[w30,w104,w132,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_7 : LevelN true n117_T 7 n117_d7_7 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x100a2301810944a,0x1c162405894060b,0x42c001038040f5f,0x140b030144824,0x140a021202c0424,0x200406010000e03,0x1c4623030180408,0xa4160b0281c0201,0xc460b02814160b,0x1181607000000e03,0x1284824b15841e0b,0x8c460405024124a,0x5000002d,0x40e00000000000,0x31218012601,0x8d1a800ba00,0xc06030500c062d,0xe030180c0600,0xc06035800c0201,0x4806001b0d40638,0xe40e030581c0e03,0x2c560230180c4a07,0xc9a0b01d8c0603,0xc06030180c0609,0xe007630180c0200,0xb0002d0000c0003,0x7168001400,0x4002030180c060a,0xc0c03038040603,0x600018080606,0xc06060100c0403,0x80401000000602]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_8 : List (List Nat) := [[w81,w132,w157,w178,w200,w222,w236],[w80,w104,w132,w157,w200,w222,w236],[w81,w84,w132,w157,w200,w222,w236],[w81,w104,w132,w157,w200,w222,w232],[w79,w104,w132,w157,w200,w222,w236],[w81,w104,w132,w157,w193,w222,w236],[w72,w104,w132,w157,w200,w222,w236],[w81,w114,w132,w157,w200,w222,w236],[w132,w157,w180,w200,w222,w230,w236],[w104,w127,w157,w180,w200,w222,w236],[w86,w132,w157,w200,w222,w236],[w83,w132,w146,w157,w200,w222,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_8 : LevelN true n117_T 7 n117_d7_8 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 256 8 [0x5030b0301030103,0x305030303030303,0x34603000300030b,0x3034d010003030f,0x336230003090303,0x306030103010303,0x300030003020306,0x30303020302,0x3030b0303020201,0x603030006030306,0x100030003030603,0xb702b60200020606,0x2020206020602,0x6020202020002,0x2000202,0x103010303030202,0x3020306030603,0x306020302030003,0x2020201000003,0x2020502020602,0x2020006020202,0x303030000000002,0x306030603010301,0x302030003000302,0x303030202010002,0x3060303060703,0x3060303030306,0x70706060100,0x250b000700000000,0x25000000000007,0x300070000,0x7000000252500,0x700000000000000,0x7000007000707,0x5d2f0007000710,0x5d005d00,0x275e00002e300000,0x70007005d5d00,0x2400240024000b,0x73c002700000000,0x707070707070707,0x707070707000007,0x70b120b1207,0x70b270b3c07,0x73c272727123c07,0x20325000700]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_9 : List (List Nat) := [[w40,w83,w132,w157,w200,w222,w230,w236],[w83,w132,w157,w198,w200,w222,w230],[w104,w127,w146,w157,w200,w222,w230,w236],[w40,w104,w127,w157,w200,w222,w230,w236],[w46,w104,w127,w157,w200,w222,w236],[w104,w127,w157,w195,w200,w222,w236],[w104,w127,w157,w198,w200,w222,w230],[w104,w130,w146,w157,w200,w222,w230,w236],[w40,w104,w130,w157,w200,w222,w230,w236],[w46,w104,w130,w157,w200,w222,w236],[w104,w130,w157,w195,w200,w222,w236],[w104,w130,w157,w198,w200,w222,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_9 : LevelN true n117_T 7 n117_d7_9 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x1108825b20081603,0x13c1268221108872,0x590244f221108844,0xd044341a0a036,0xb0ba00000b0860a,0x5e0005176ca5d,0x2acc2f189806200,0xb05e0d038b00000,0x1cba2f2e8bc0000,0xc05e5e178b00000,0x174c033068bc0000,0x174ba2f2f000002f,0x300000000028000a,0x341a0d038340ec0,0x5945e2c178b01a0d,0x1c0000038000035,0xd4000018178bc30,0x1c8e5311e09ace3c,0x110884437110dc35,0x10cd068341a07868,0xf0ba68340c2cc35,0x1a06a3c341a0606a,0x1b818682e9a0d167,0xc062a08028066e,0xc1463b55a45568,0xbc5460b580c062f,0x40e0a0180c156c,0xbc702f0180c0e01,0xd85e07000000f6d,0xbc02010180c782f,0xbc7800000bed260,0xc060a018284d6e,0x40e0103b018003,0xa85e2a068340201,0xe03018d6d42f,0x78361b0f00e00,0x4cc7826b78f06a00,0x110dc44370d4e472,0x1a0d0681e1a08844,0x1a0d02ab60d41868,0xf0d0681e1a86d6e,0x1a07068345bcd035,0x1b8dc63]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_10 : List (List Nat) := [[w132,w157,w170,w200,w222,w230,w236],[w104,w132,w145,w157,w200,w222,w230,w236],[w49,w104,w132,w157,w200,w222,w230,w236],[w104,w132,w146,w155,w200,w222,w230,w236],[w46,w104,w132,w146,w200,w222,w230,w236],[w104,w132,w146,w157,w195,w222,w230,w236],[w104,w132,w146,w157,w195,w222,w236],[w104,w132,w157,w161,w200,w222,w230,w236],[w40,w104,w132,w155,w200,w222,w230,w236],[w40,w104,w132,w157,w198,w222,w230],[w42,w104,w132,w157,w200,w222,w230,w236],[w104,w132,w152,w157,w195,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_10 : LevelN true n117_T 7 n117_d7_10 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x9414030180c0200,0xc4a030180c0a25,0x1406030180c0003,0xc06020180c0603,0x200603000944a03,0xc1409080a81403,0xc202a01dc2d002,0xc0a23b88180603,0xc12060180c6769,0x1ae2030180ee56a,0x5ceca03010080609,0x8060b010080c02,0x80406010080400,0x5d40574b58280602,0x5d80c101500c0603,0x89226249249249,0x8eea49011249249,0x126c849249249249,0x5b0c6c5b35dd8b64,0x124dec52898ca211,0x18aa0607dd8ab78,0x124c602318089249,0x2c06030100c1449,0x928179048082007,0x2c04c7010141602,0xbd0180c05]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_11 : List (List Nat) := [[w104,w132,w152,w157,w198,w200,w222,w230],[w104,w132,w148,w157,w200,w222,w230,w236],[w104,w132,w156,w157,w200,w222,w236],[w45,w104,w132,w157,w198,w200,w222,w230],[w132,w155,w157,w178,w200,w222,w230,w236],[w41,w104,w132,w157,w200,w222,w230,w236],[w104,w132,w155,w157,w195,w200,w222,w236],[w104,w132,w155,w157,w198,w200,w222,w230],[w104,w132,w147,w157,w200,w222,w230,w236],[w46,w104,w132,w157,w198,w200,w222,w230],[w21,w104,w132,w157,w200,w222,w230,w236],[w78,w132,w157,w195,w200,w222,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_11 : LevelN true n117_T 7 n117_d7_11 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x5e4705122110e541,0xcc0e0a01826f449,0x1012020480c0602,0x2c0607020140e03,0x40e07038e4160b,0xc050381c0207,0xc0a02048240403,0x408040080c00,0x11072442209c7200,0x2c1410150240c6f,0x8060a9a00c0603,0x8c04101502c0603,0x2c0563254da817b,0x5c40a0b010e00405,0xe0a22a9b896837c,0x8ef855345d80d7b,0xc060219db41403,0x1249244128240409,0x1a00c4937db84a55,0xc06050500c1206,0x280c050801e8606,0x5f58e8f]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_12 : List (List Nat) := [[w20,w104,w132,w157,w200,w222,w230,w236],[w104,w132,w157,w195,w198,w222,w230],[w104,w132,w157,w195,w198,w222],[w16,w104,w157,w198,w200,w222,w230],[w104,w132,w157,w198,w200,w218,w222,w230],[w19,w104,w132,w157,w198,w200,w222,w230],[w104,w127,w157,w158,w200,w222,w236],[w5,w132,w157,w178,w200,w222,w236],[w83,w104,w127,w146,w157,w200,w222,w236],[w40,w83,w104,w127,w157,w200,w222,w236],[w83,w104,w127,w157,w198,w200,w222],[w40,w83,w104,w132,w157,w198,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_12 : LevelN true n117_T 7 n117_d7_12 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x5100c03018141403,0x1c8e54503014202a,0x1a0e468341a0e57d,0x5bcd068341a07868,0x12492cb341a0d068,0xe06c68031a00d7c,0x1a07802340081268,0x18e435341a0e468,0x80472090082406,0x1c8d06839008e412,0xd4d002340180c35,0xafc35659a00402,0x99668341a2ce68,0x180449010189206,0x80c68035e80406,0x1a0040207008c602,0xd47802340099202,0xf06a3c1e1a0d035,0xd4883c318f0897f,0xd4788140d1b003c,0x1108844021100835,0x3c0c0fbb8d7023c,0xf004683409c7806,0x8780f34008c668,0x34078cf0133efc3c,0x124926f318940804,0x18d006078240c49,0x1540c5513124e582,0x1af05131e068e06,0xe0a050240c63,0x1c142c050280007,0x1745e0000180140a,0xb05e5d179740000,0xbcbc2f1801c0000,0x4200100000ba5d,0x14000b0001c0e00,0xc7200128000000,0x27230000003,0x1e0f,0xc00001c81c0004,0x4e390001c0003,0x5e24000b0005d,0x1108844221a08983,0x110e44418110ba44,0x1108872221748830,0x360886e221108844,0x1404f836b9108844,0x9c9249248089202,0x18ca25131926c849,0x18cc6022a8180c55,0x1249364249249202,0x30a496de0f08db]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_13 : List (List Nat) := [[w16,w83,w104,w157,w198,w200,w222],[w83,w104,w132,w157,w198,w200,w218,w222],[w19,w83,w104,w132,w157,w198,w200,w222],[w104,w127,w157,w163,w200,w222,w236],[w104,w117,w127,w157,w200,w222,w236],[w104,w127,w157,w170,w200,w222,w236],[w104,w112,w127,w157,w200,w222,w236],[w40,w104,w127,w157,w198,w222],[w104,w127,w157,w178,w200,w222,w236],[w127,w157,w178,w200,w222,w236],[w35,w127,w157,w200,w222,w236],[w42,w104,w127,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_13 : LevelN true n117_T 7 n117_d7_13 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x1109e44221108844,0x1107844c31108844,0x18cc6440103c0c06,0x1119e02078088844,0x110085b408100802,0x9f08d7c396c8804,0x3c0c06221108850,0x18aa062a9249249,0x2b0b870318c4e49,0x281400038000e0a,0x280e00050b05e0a,0xbc140a300281a2f,0xbcba2f2e8345e5d,0x1785e30038000007,0x174ba2f,0xb01400,0xb0000d050000007,0xba00320001400,0x1780030000000000,0x1900064320040200,0x5d00000002c,0x340000039500000,0x1741400000b00201,0x5000ba5d,0x2e180000000,0x5d2e8004e5e,0xbc0007000bc5e00,0x5e00178005800,0xbc000000000000a,0x2245e01008005e00,0x37cd269349a46231,0x1a4180c3498dbe31,0xc4d230139a4c663,0x1a4c6df08b7c6269,0xc0d263349a4d269,0x37dbe30c19a6cc69,0xc022631518c6030,0xc0c669181bcde6f,0xc0d230348c0d263,0xe000398c6063,0x90000000090002c,0x4800,0x1c00070009c0030,0x4020d0001c0000,0x174018805000002c,0x6000000000000,0x1c0e2c138a8005e,0x6240e000001c0e2c,0x1c0e070381c0e07,0x2c0381c0e07,0x5831160c45824,0x628602c180b00e00,0x6200,0x70009c0030,0xc04e27138a86007,0x1c0e070001c0007,0x28142c050285807,0x280e070381c140a,0xb00e0716028140a,0x1c0e070381c0e07,0xb05e2c0381c0e07,0xbc58071601c582f,0x900e070381c5e2c,0xc04e27138a86007,0xa0381c0e07,0xbc00070381c0e0a,0x7160b0582f,0x1c0e302f1786007,0xc40e07160b00e07,0x1809c5430]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_14 : List (List Nat) := [[w9,w104,w127,w152,w157,w200,w236],[w104,w127,w157,w196,w200,w222,w236],[w104,w127,w157,w198,w200,w222,w233],[w104,w127,w157,w193,w200,w222,w236],[w7,w104,w127,w157,w191,w200,w236],[w104,w114,w127,w157,w200,w222,w236],[w104,w127,w148,w157,w200,w222,w236],[w45,w104,w127,w157,w198,w200,w222],[w104,w127,w157,w200,w210,w222,w236],[w104,w127,w157,w200,w217,w222,w236],[w104,w127,w157,w159,w200,w222,w236],[w104,w132,w157,w169,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_14 : LevelN true n117_T 7 n117_d7_14 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x1c5e2f038340e0d,0x1c48077081c0e07,0x1cba000001c0e07,0xbc000a000284e31,0x341a10038340e2f,0xbc0e2c038b06633,0xe0000034ba2f,0x174ba2e181740e00,0x174ba00001744e5e,0x1bc7868391b8d06e,0x174d269711a0d06f,0x1a8bc4422110d044,0x1a07868340b8d030,0x1a0d05d341a0ba63,0x1c000000028000a,0x40200d068cc0e0d,0x582c178b05e2c,0x1786007000000e00,0xa8603100000605e,0x1c0e0d603006026,0x1c0e0d2e81c1a07,0xc40000038bc0e07,0x5e2f000000027,0xb000070001c0000,0x5e00178005e00,0xbc002f000000000,0x1427c58040200,0x1c0e07038b0000a,0x1c0e2c000bc5807,0x178ba3003800002c,0x1c0e5d038bc5e5d,0x110dc44c5910ba5d,0x18c8868221108844,0x110ba442e9106044,0x1108844151108844,0x178885d22110d269,0x120900050,0x7000000000,0xbc0000160040207,0x4e3505000000d,0xc00000000000e00,0x142f17800bc00,0x1c0e070381c000a,0xbcba07038405e07,0x340e2f0381c0e07,0x1c0e5d2e8b0002f,0xc05e07000bc0007,0x5e272f0bc5e2e,0x345e00050001400,0xc0330681c5e2c,0x5e00178bcba00,0xbc0e2c1781c5e5e,0xc00e0d000bc002c,0xc025d2e8bcbc2f,0xc0606018140601,0xc00031280c0403,0x40608018080600,0xc0a01000040603,0x604018080803,0xc10030100c0003,0x6c0f]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_15 : List (List Nat) := [[w132,w157,w169,w200,w222,w236],[w104,w115,w132,w157,w200,w222,w236],[w104,w132,w157,w184,w200,w222,w236],[w132,w157,w184,w200,w222,w236],[w40,w104,w132,w157,w198,w211,w222],[w16,w40,w104,w157,w198,w222],[w40,w104,w132,w198,w218,w222],[w19,w40,w104,w132,w198,w222],[w40,w104,w132,w157,w198,w222,w235],[w25,w40,w104,w132,w157,w198,w222],[w35,w132,w157,w178,w200,w222,w236],[w104,w123,w157,w178,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_15 : LevelN true n117_T 7 n117_d7_15 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0xc0601008180205,0x1c0e02038040401,0x200202038040001,0x1804060180c0a02,0x80c00000140406,0xc4a03010081008,0x200602018000600,0x3c0407010000403,0x2000020109c0402,0xc12090180c0602,0x140601018040600,0xc1a030100c0c03,0x200602018000600,0xc0209048040003,0xc060b0182c0601,0xc00030580c1603,0x4060b0182c0600,0x4006010180c0e03,0x80c03018140200,0xc00030000c1a03,0x1c6c23018200602,0xc0607008040e01,0x1c02070081c9c01,0x40e07008000207,0x9416030188c0207,0x1c00000382c4a0b,0x940623059181646,0xc6c030000c0003,0x9c0e000001c0646,0xe25139184a23,0x3c9249010080007,0x180c49011240449,0x3c0402011240449,0x18ca263c603cc60f,0x18aa0f24ba8c651,0x634c60f249240c55,0x8c6c60118f1c63,0x180c0f7498c22e9,0x442263379bcde0f,0x3a404e90163c2263,0x3d8c020103da006,0x318040f0103c0428,0x9d206033a58c02,0x5ddd20f013a7180f,0x181e060780b08e9,0x181e06078081e0f,0x81e0f016401e02,0x1240449011240449,0x89202011240402,0x1240449030089206,0x89249249249202,0x1240c06248089249,0x1bcde02249249249,0x1240c06248081e6f,0x18de6f379bcc66f,0x1241e0207808920f,0x155a00f030189206,0x18aa062a818aa06,0x18aa062a9249206,0x8a202248089202,0x8c040201008046f,0x8c649289244602,0x614937824808920f,0x18c040f0783ca202,0x3c04ef2898ca263,0x81e0f07b401e02,0x64492632488c0463,0x3c0c7900798c1e0f,0x18ca26328844c663,0x18aa062a83c1e6f,0x8c60f318081e02,0x64892023188c0402,0x18ca2113198c9263,0x1540c062a98cde51,0x18c1ed0010081e63,0x3c1e630783c4e0f,0x3c1e0f07bc4c60f,0x4020707808c602,0x140a050280c0007,0x6071182c4a0b,0x1c0e0f0583c1607,0x1c20100381c0e07,0xa04028140a07,0x1c464b2588c0a00,0x101e0f0201c0807,0x406011383c4807,0xc06031500c6803,0x60001bc80761,0xc02031b00de603,0x2806031a0040010,0x6000198c0793,0xd854031b00de603]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_16 : List (List Nat) := [[w104,w132,w157,w166,w178,w200,w222,w236],[w104,w132,w157,w166,w200,w222,w236],[w104,w132,w157,w178,w198,w200,w222],[w123,w157,w178,w200,w222,w236],[w132,w157,w178,w200,w222,w233,w236],[w132,w157,w166,w178,w200,w222,w236],[w30,w132,w157,w178,w200,w222,w236],[w9,w132,w157,w178,w200,w222,w236],[w132,w157,w178,w198,w200,w222],[w42,w104,w132,w157,w198,w222],[w47,w104,w132,w157,w200,w222,w236],[w47,w104,w132,w157,w200,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_16 : LevelN true n117_T 7 n117_d7_16 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x64c06030182c060b,0x180603048141794,0x808050100c0406,0xe67403010080603,0xb2b880101c0202,0xc0402030280406,0x80407010000403,0x144a244010080402,0x154aa5512894aa44,0x944a230783c1e0f,0xa888441cd048823,0x3c18f428910a263,0x10aa062abd0540f,0x8040f078089249,0x180868220081209,0x40207008d06c0f,0x1c02070081c2007,0x40e07008000207,0xd05403018d00207,0x1c00001a3c868f2,0x3c80796798d1e634,0xde6030000c0003,0x3cc0e000001c0636,0xef3138d86c2a,0x38140007,0x40001038000e00,0x140a0b000002000,0x28000000,0x25018000600,0x3c0000000944a25,0x1c002707800000f,0x6631597cb0040e01,0x14460514e641605,0xc062512928940b,0x1188c0f038000007,0xe6740312894060f,0xc20010180c4623,0x14060b0181c0203,0xc00031180c0603,0xc060f019180600,0xc0603019340200,0x36118000625,0xe07000042001,0x60300014000b,0x8c00000000e00,0xe0000000000f,0x12f9a,0x110a2551388c0007,0x3d0a244288a88855,0x110a20f2203ca244,0x110882a221448851,0x1544a5512955e844,0x1541e252a894aa25,0x3c8855129541e25,0x8c4a251183c1e0f,0x9c1e0f220e68244,0x8c4a442203c1e44,0x14404230108c0444,0x1240449030088802,0x81e02078080406,0x144a244220081202,0x3c045503018aa44,0x1548839bc910040f,0x1101e51011540c06,0x110884415110040f,0x18aa020301804f9,0x108802078080c55,0x1c0201038100603,0x140c07000000000,0x180c02048240405,0x80a05000140006,0x1600028081008,0x1c0e050382c1607,0x1c0e071501c0e05,0x141605058142007,0x1c0c00028000c05,0x181a06058141605,0x180e0d030241207,0x4020070582c160b,0x240c05030180a07,0x1c0c0f078180c09,0x140c060281c160b,0x2c16060302c1606,0x400c05030180a06,0x180c07080180c07,0x180c06030180c06,0xc09030181206]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_17 : List (List Nat) := [[w47,w104,w132,w200,w222,w236],[w104,w132,w152,w198,w200,w222,w233],[w9,w104,w128,w152,w157,w200,w236],[w84,w104,w132,w157,w198,w200,w222],[w104,w132,w157,w191,w200,w222,w232],[w104,w132,w157,w198,w200,w211,w222,w233],[w16,w104,w157,w198,w200,w222,w233],[w26,w104,w132,w157,w200,w222],[w2,w104,w132,w157,w200,w222],[w104,w105,w132,w157,w198,w200,w222],[w104,w132,w157,w193,w198,w222],[w7,w45,w104,w132,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_17 : LevelN true n117_T 7 n117_d7_17 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x1c0e0705800000b,0xefa04825f407,0x1c1e0e0703c0a00,0x1600058000e00,0x2c000b000000000,0x1c0e070381c0e00,0x1c0e070381c0000,0x66c1e07000000e07,0x1c00070489c1c09,0x1108844279108800,0x1100c06221109e44,0x154d0682803f3668,0x180c070301c0c55,0x1800000381c0c06,0x1248806030180c06,0x80806031548851,0x8124901008c649,0x180c06021549244,0x1c8e59c81124d006,0x1000023b0389249,0x2dd6e025badc0402,0x80c06010180c02,0x80402012dc0402,0x6740402010080002,0x100c04318120c63,0x18883c1e018de63,0x6773c06820180c63,0x180d9c020180806,0x180c06220180c06,0x180406340180c06,0x8c606030080c0f,0x189206078180406,0x18cde063198c0c63,0x240c06030180c06,0x1a00c3c048180c06,0x189263249bc9206,0x1240c49048189206,0x1bc0c06379c89268,0x1bcc66803024de06,0x18920603424de68,0x180c68030249206,0x1d8040e010240c68,0x80c0207008ee02,0x8d4020483c0406,0x18ed0c3b1dcec0e,0x1d8047604808ec06,0x1dc0c063bc34ec6a,0x1dc4c6a01024ee02,0x80c0601098ee6a,0x8d402031a80c09,0x3c1e552a954aa09,0x154885128910d068,0x81e0f011540806,0x1a00c04010241202,0x12492723903c1e44,0x1561e51289c86c0f,0x8e423011540c06,0x1a0d0720103c1e02,0x144045503018aa72,0x3c1e0f288080423,0x444a268288a8d002,0x89202031240c02,0x18aa062a8080c06,0x8040f0103c0402,0x3c0468010240468,0x1a0d04427e6c8868,0x110884f2a9540c06,0x1401e44]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_18 : List (List Nat) := [[w7,w104,w132,w157,w191,w200,w210,w236],[w104,w114,w132,w157,w198,w200,w222],[w45,w104,w132,w157,w198,w200,w211,w222],[w16,w45,w104,w157,w198,w200,w222],[w45,w104,w132,w157,w198,w200,w222,w235],[w104,w132,w157,w200,w210,w217,w222,w236],[w21,w104,w132,w157,w200,w210,w222,w236],[w104,w132,w150,w157,w200,w210,w222,w236],[w43,w104,w132,w157,w200,w210,w222,w236],[w82,w104,w132,w157,w191,w200,w222,w236],[w104,w132,w157,w191,w200,w216,w222],[w104,w108,w132,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_18 : LevelN true n117_T 7 n117_d7_18 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x180c06030180c06,0x108849289108844,0x89263011540c06,0x1249249049240449,0x67e3255021a08802,0x10ec0e24926338b,0x180c0fd00100c63,0x1108806220188844,0x80c060201b3e04,0x3c04060318c0c06,0x6808806010180c02,0x180c06030180c06,0x3c0c44030188806,0x1c0624031bc8844,0xc0803120184601,0xc0806018db4207,0x180606028180c03,0x1406060180c0c03,0x8060b0180c0603,0x80404d08081603,0x1804b75b8096eb7,0x80402030180406,0x804b7010080402,0x180603010096e02,0xc0203008000603,0x180602018100606,0xc04030000c0003,0xc06008000608]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_19 : List (List Nat) := [[w104,w128,w157,w159,w200,w222,w236],[w104,w132,w157,w179,w200,w222,w236],[w16,w104,w157,w200,w211,w222],[w104,w132,w157,w198,w200,w209,w222],[w10,w104,w132,w157,w198,w200,w222],[w104,w157,w198,w200,w203,w222],[w16,w19,w104,w157,w200,w222],[w16,w104,w157,w200,w222,w235],[w104,w107,w132,w157,w198,w200,w222],[w104,w132,w157,w198,w200,w222,w223],[w104,w132,w157,w198,w200,w201,w222],[w85,w104,w132,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_19 : LevelN true n117_T 7 n117_d7_19 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0x180006000280000,0x1805e0d030180e0d,0x180006010080402,0x80c06010080400,0x181a00030000e06,0x180c06010201002,0x6060180c0603,0xc02030181c0601,0x100603030040010,0x600018180602,0x180c030400c0403,0x1b8c6043718cdc04,0x18cdcd03703cdc63,0x1b81804370320c04,0x20409a2319b8c663,0x340c60407a04094e,0x101e0f0218cc604,0x3cc6d007a040881,0x3c1e63078131863,0x18c09a007e741e04,0x18da0630209cc6d0,0x18f46043198c08d0,0x100804010100804,0x1108804221100804,0x100855030131a63,0x100804010100450,0x108804020081202,0x30a204020100404,0x100c04319100804,0x100863020100455,0x1a00802020240402,0x10080431810094f,0x18cd068d1810d004,0x1a00804021a8098e,0x688c67d3eb36a27d,0x45d8ec08c90fa63,0x5fc7844223374844,0x1f4fb243ee18883c,0x44fa11761f4fba5,0xf088443ee98898f,0x18c88271389c887d,0x3089243e8324a0c,0x112487dd398c7844,0xf0884408bb08863,0x19046331910883c,0x18cc66307a080c0c,0x3d0406318190463,0x18cc6630333ca206,0x20b500641694c663,0x3c0c0f078180c0f,0xa0c60f030181e06,0x2080c0f416a40c82,0x33c0c0f4101aa406,0x1b0e83c0a0c0ccf,0x18c1e060303c0c0f,0x199e06032080c82,0x18c89222218c88cf,0x110c644341101e44,0x69cc6442218c8863,0x30c644061a0c644,0x4881f22a983c1863,0x110d0682218e44d0,0x3f55223418cd122,0x1a089903183cc6d0,0x3cd0680783c8868,0x110c6683418c8863,0x1a08827341a0c663,0x180c06031541e0f,0x1100c84c10189206,0x180c0c288180c63,0x180c02030080806,0x80c06010081206,0x18c0c06031a00c44,0x180c069518f5006,0x1c808060218c0c06,0x1a0d1a9031a00c06,0x18a2060318c0c44,0x180c06030180c0c,0x180c06030180c02,0x180c02030180468,0x18aa06010180409,0x180c06030135604,0x180c44220188844,0x180c06030180c02,0x180c06010180406,0x1a0aa06030080c02,0x18aa44289448868,0x8044439008aa06,0x100468220088809,0x18cc663341a0e463,0xdb2263391cb5463,0x1c8e436]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_20 : List (List Nat) := [[w104,w109,w132,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_20 : LevelN true n117_T 7 n117_d7_20 :=
  levelStep_fast (nl := 124) (nx := n117_x6) (hintWords 512 7 [0xf25d552793c8844,0x11078442218cc63c,0x154880c288f0a263,0x87868011540c06,0x24123c342b4043c,0xf07802021a08802,0x6c36c918c783c]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7 : List (List Nat) := ((((n117_d7_0 ++ n117_d7_1) ++ (n117_d7_2 ++ (n117_d7_3 ++ n117_d7_4))) ++ ((n117_d7_5 ++ n117_d7_6) ++ (n117_d7_7 ++ (n117_d7_8 ++ n117_d7_9)))) ++ (((n117_d7_10 ++ n117_d7_11) ++ (n117_d7_12 ++ (n117_d7_13 ++ n117_d7_14))) ++ ((n117_d7_15 ++ (n117_d7_16 ++ n117_d7_17)) ++ (n117_d7_18 ++ (n117_d7_19 ++ n117_d7_20)))))
theorem n117_l7 : LevelN true n117_T 7 n117_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n117_l7_0 n117_l7_1) (LevelN_append n117_l7_2 (LevelN_append n117_l7_3 n117_l7_4))) (LevelN_append (LevelN_append n117_l7_5 n117_l7_6) (LevelN_append n117_l7_7 (LevelN_append n117_l7_8 n117_l7_9)))) (LevelN_append (LevelN_append (LevelN_append n117_l7_10 n117_l7_11) (LevelN_append n117_l7_12 (LevelN_append n117_l7_13 n117_l7_14))) (LevelN_append (LevelN_append n117_l7_15 (LevelN_append n117_l7_16 n117_l7_17)) (LevelN_append n117_l7_18 (LevelN_append n117_l7_19 n117_l7_20)))))
def n117_x7 := toC16 n117_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len7 : 241 = n117_d7.length := by decide +kernel
def n117_d8_0 : List (List Nat) := [[w104,w132,w157,w200,w222,w228,w236],[w88,w104,w132,w157,w200,w222,w236],[w95,w132,w157,w183,w200,w222,w236],[w95,w104,w127,w157,w200,w222,w236],[w75,w132,w157,w183,w200,w222,w236],[w104,w132,w157,w183,w200,w222,w230,w236],[w132,w157,w183,w200,w222,w230,w236],[w5,w132,w157,w183,w200,w222,w236],[w83,w104,w132,w157,w183,w200,w222,w236],[w104,w125,w157,w183,w200,w222,w236],[w104,w125,w157,w200,w222,w236],[w104,w127,w157,w183,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_0 : LevelN true n117_T 8 n117_d8_0 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x4c0000500028000a,0x28002405000480a,0x280000050002400,0x28000d000280000,0x14000a000280e00,0x40141005014140b,0x281a10000001a0a,0x1c0010000441a07,0x28200a060342010,0x140a0b0282c0a10,0xa05058140000,0x2c0a0705814000b,0x341a00000341605,0x241a0d000340012,0x1e2613098240f,0x34000d000340a05,0x34000e06834000f,0x1c0e070681c0e07,0x1c0e070381c0e0a,0x1c1607028140e07,0x240e07038140a07,0x140a051201c0e07,0x1c0e070701c0e07,0x2c0a070381c0e0f,0x1c480a120280a0a,0x9c14070501c0e07,0x1c0a07038141e0a,0x1c0e070381c0e07,0x140e070381c0e07,0x140e050282c0a0b,0x1c1605058140e05,0x9c4e120781c0e07,0x140e070381c1e27,0x140a05028140a05,0x180a05030a41605,0x180a0502cc00a05,0x140c06028180a05,0x18160b03018160a,0x28202a050181410,0x180c0a080182010,0x140c06030181405,0x180c06030180a06,0x2c1606030181206,0x180c0b030181606,0x181206048180c0b,0x3c0c06048180c09,0x1c580a050280c0f,0xb00e0a050b0140a,0xb0180a050b0540a,0x341407160b4140a,0x28142c03828142c,0x28142e050285827,0x28142a05028140a,0x28140a05028142c,0x28140a05028142d,0x28580a050b0140a,0x28200a05028140a,0xbc582f16028140a,0xb05e2c178b05e2c,0xa8602412090482f,0x904830180ac5431,0x140a01018040630,0x14060c058140605,0x14060b0000c0c03,0x40a06018140600,0x40603058040206,0xa82001080040c0b,0x400206080040001,0x2c0c06058140c01,0x180000028180a06,0xc1206030180c06,0xc00030002c0606,0x18060b0300c1606,0x180c09030240000,0x4000f000180c09,0x2c060b0180c0203,0x2c060b0180c0624,0xc1600018000603,0x4060b0182c0603,0x3406010180e6203,0xc0637018040200,0x481603050cc0601,0xc0c0301cc80605,0x6031c00c240b,0xc060d0000c0733,0xc060b0180c7403,0x4d06c030380c0605,0xc0c03130d80603,0x1806001b0481203,0x416011e80c1c03,0xfc7c010180e6a01,0x336200044a01,0x406039b8047e01,0x901601230047e3f,0x2c24250902c4a24,0x4e80b39058000138,0x2c8d3b058140603,0xc4a039e0941646,0x73f03cf8013d,0xea85410181c0740,0x50c8c07018140603,0x1440194c8c03,0x518a4250180e8a25,0x2c1600129488c25,0x1180636001180045,0x2c1400058280003,0xa0b0002c0a00,0x160005800160b,0x2c000b058007e0b,0x2c140b0502c140b,0x28ac0a0582c0000,0x160ac000051c1456,0x28140a2b028ac0a,0x2c16120582c160b,0x2c160b0582c0000,0x160005800240b,0x2c1607000000007,0x120002c1600,0x12c245925848244b,0xfc0603001640045,0x1806030080c0203,0xc06240280c060b,0x1c06030580c0605,0x180609018900603,0xc0c030700c0003,0xc06030180c060b,0xc0607018040003,0xc1401001380601,0xc065a01848240b,0xc48000180c0e00,0x9c6c0301d206c03,0xc0203008d82403,0x2c060a0302c140a,0xc14030302c1603,0x18060b004d40600,0x40c010500c1403,0x2802060602c6601,0xcc020000d241401,0x281406008280206,0x2c0c090302c0c06,0x180c06030180000,0xc12060580c1206,0x528000b0181c000b,0xcbe0e058180e03,0x2c065c0702c0c0b,0x181206048000006,0x1c00030181206,0x28160a038281407,0x4c40e1105024140b,0x1c540a070280e0a,0xcc0e33038cc0e0b,0x1e96070381c2207,0x2c120b048cc0e33,0x38160e038a81607,0x44c607088240e0b,0x1c1c07048441c09,0x29a0aa60001427,0xa8000a050a8140a,0x1400050a85400,0x280147004d80000,0xa8142f050001400,0x1a0008d240e0a,0x1741550a78369c07,0x1781433198ccc80a,0xbcba0a05028540a,0x2a17990ba64,0x544ba2f2f0bcbc2f,0x2a400061741800,0x1c000d000340007,0x1784e002f8baa65e,0x2a82e000a04e5c,0x170bc5daa8a8ba00,0x2f000545d]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_1 : List (List Nat) := [[w104,w132,w152,w157,w183,w200,w222,w236],[w7,w104,w132,w157,w183,w200,w222,w236],[w104,w132,w157,w167,w200,w222,w236],[w28,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w175,w183,w200,w222,w236],[w104,w132,w157,w175,w200,w222,w236],[w104,w132,w157,w200,w222,w234,w236],[w8,w104,w132,w157,w183,w200,w222,w236],[w8,w104,w132,w157,w200,w222,w236],[w32,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w182,w183,w200,w222],[w104,w132,w157,w182,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_1 : LevelN true n117_T 8 n117_d8_1 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x2c0a0aa08140605,0x140a05058140a03,0x1c020a008141738,0x4016100382c0e0b,0x90160500000202a,0x180c06030141206,0x14160b028180a0f,0x241609030000006,0x3c16070682c0e0b,0x1816270782c160f,0xc0a00000241206,0x40000000140600,0x140037050000233,0x180009005580000,0xc00078000000,5,0x2a0001c1605,0xa00000400010,0x240006000000a0b,0x1200,0x981e000003c1e00,0xcc1609048000c00,0x2c0c060482cc80b,0x281609048280409,0x81609048080a02,0x48240b9e0481612,0x180c33010201002,0x1c12101981c0433,0x1900409198082002,0x200470199906751,0x241606028080408,0x81402048140c12,0x2c0409030241606,0x201002030240c09,0x240e020582c0402,0x24040704834040d,0x381202048082e0f,0x81357010240428,0x240402048081209,0x2c0602040200402,0x30200b0081c060b,0x182207058041603,0x1c060905808160b,0xc0e000580c1a00,0x2c06280702c040b,0x406010b83c1602,0x2c06060182c1603,0x4f406000182c0602,0xc10030100c1600,0xcc020200818020b,0xcc020000d486602,0x2c0c02010200202,0x18000005808e206,0x80002010201002,0x81202010240409,0x1600010200002,0x1410000c0000,0x4f8000300000060b,0x349000280600,0xe00038cc0001,0x140000270006600,0x241600058180000,0xc0d000000c00,0x3800060180c0009,0x600048001200,0x3800070000c000b,0x180027070000158,0xe00038241200,0xe000002c000b,0xe0a000e80e3a,0x58001605,0x1c0007004fc0f33,0x1c0e070002c000b,0x1c00110381c0e07,0x1c18070381c0e00,0x70381c0e07,0x1c0e070381c0e07,0x1c0e050002c0005,0x2c0007058241609,0x2c1c0b0701c0e00,0xe07048000e07,0xe070381c0159,0x1c0e0f0001c0e0e,0x26b62703d680000,0xe00038244e0e,0x18060b018040601,0xc00030580c0c03,0xc0c0b0580c0600,0x1802060082c060b,0x20d198046601,0xc220b038046601,0x3016100081c060b,0x180c06008cc0206,0x2c0c06000001606,0xc06030180c0b,0xeb80b048181a00,0x3016090302c060b,0xc09030181206,0x18000d00018160d,0x2c0c0b0185c1e0b,0x2c00000580c500e,0x280c0003,0x6e0a000046601,0xe00000140006,0x380003018180009,0x58000c00,0xcc0600a00000600,0x340033000029400,0x120b0002c0000,0xc0000048001206,0x38000b0000c1600,0x18002607000015d,0x90000a000241200,0xcc0e00038000a00,0x341a1000030200d,0x160b028002207,0x241a0d000141a0a,0x2c1600af0341a00,0x341a00070341a00,0x160005800160f,0xb0002c000b,0x1624000001a00,0x34660b058cc000b,0xd068cc1a33,0x24660d198341a33,0x16000682c120b,0x34160e05838160b,0x580780d06800015f,0x34000d048981c09,0x40e030581c0600,0x1c0207018300e07,0x1c060b038182207,0x12060380c1206,0x380e060380c0e07,0x5c1e070301c0628,0x18060b018040601,0xc00030580c0c03,0x2c06060181c0007,0x40c01030040e03,0x400010381c0207,0x180c01038040c07,0x180c000001c0c06,0x1c0000030180c06,0x180c09030181206,0xc0203008000e00,0x2c060b0302c160b,0x2c16030182c0606,0x50c06000182c0606,0x40c010580c1600,0x2c6601008cc0206,0xcc020b0182c065f,0xcc023300818e60b,0x180c33008000353,0x180c0b058180c06,0xb030240c0b,0x240c74058380c06,0x6048180c06,0x240c0b018240c0e,0x1603ac0001603,0x2400000302c075d,0x2c160b1502c660b,0x24160f05838160b,0xce900b9a02cea0b,0xcc1c33078cc160b,0xccbe2a19824662a,0x2c1e0b079cc662a,0x3c160f058241609,0x5841c090485c1e0b,0x58c13620703c1c0f,9]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_2 : List (List Nat) := [[w104,w132,w157,w183,w191,w200,w222,w236],[w9,w104,w132,w157,w183,w200,w222,w236],[w104,w132,w157,w183,w198,w200,w222],[w104,w132,w157,w200,w222,w224,w236],[w104,w132,w157,w164,w200,w222,w236],[w34,w132,w157,w200,w222,w230,w236],[w34,w104,w127,w157,w200,w222,w236],[w34,w104,w132,w152,w157,w200,w222,w236],[w71,w104,w132,w157,w200,w222,w236],[w104,w111,w132,w157,w200,w222,w236],[w74,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w200,w222,w226,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_2 : LevelN true n117_T 8 n117_d8_2 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x180c23030180c24,0xc1606055900c03,0x180c070301c2544,0x41401031380c4e,0x180c0603018f754,0x180c06b28180c0b,0x180607010180c06,0x1c0403b30180c0b,0x300c060355c0406,0x340c060381c0c02,0x181162010180d5f,0x240c00000084e08,0x6030180c06,0x603000180c06,0x280001198040000,0xb030000037,0xc000d0000ace06,0x5a000000580c040b,0xc00000000c00,0x180006,0x110001c0000,0xc0000034004e,0x180002000180c06,0xad0000002,0x16301000000d,0xc00000084c08,0x124c849379240c06,0x1241249048181212,0x48936909018120f,0x489206248240c06,0x180c6f090489346,0x240c110498cde6f,0x181809061bc1206,0x1bc0c06b5190fe6f,0x1bcc86faa9900c09,0x240c06048240c7f,0x2492060301ad606,0x181249030240c12,0x182e0f048180c09,0x240d6c318240c09,0x181206048181206,0x58012090356c1209,0x5b40c09070181206,0x2812060481adc06,0x1400050001400,0x140000028000a,0x34000a000001400,0x28000a038000a00,0xcc14330502c1400,0xcc000006828660a,0x4000110681c140d,0x28180d080cc0e00,0x2c120b048cc1433,0x34160b0002c000d,0x2c16050002c0005,0x240d05838160e,0x340012068341a00,0x24243c048341a00,0x34140a000244c0e,0x34000f068001a00,0x1c0e07068001c0d,0x140e0b0502c1407,0x480e0a0381c1a07,0x1c480a048280e07,0x1c0e0a0381c0e07,0x1c0e07138281c0a,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c16070281c0e07,0x2c120b0481c0e05,0x380e070382c0e07,0x240e070382c1c0b,0x1c0e071201c0e07,0x1c0e070701c0e07,0x1c48070381c0e0f,0x1c1227070242427,0x28140a0501c0e07,0x284a24050f8480b,0x901447038282425,0x288c0a120904807,0xf4143d0502c1446,0xf4143d120287a0a,0x907a0a1e8901424,0x9416251e8287a0a,0x14480b2382c480b,0x1181646058148e0b,0x11c48252391c480b,0x488c25090484a47,0x1188e24050281425,0x2814472311c4847,0x28140a0501c140a,0x281413050280e0a,0x285a0a05028180a,0x1c140a050341407,0x28140a13828140a,0x28140a05028142e,0xa8140a05028140a,0x90140a05028140a,0x28140a05028140a,0x28140a05028140a,0x28140a19828140a,0xbc482f2e8bcba0a,0x905e5e179785e24,0x178ba2d15174485d,0x14485e2f090ba2d,0x141607058400e05,0x241609058141756,0x2c1e0b0382c1a07,0x1408290282c080f,0x900a05058140a0a,0x404805050400a0b,0x180c05048180a05,0x2c0a040283c0806,0x181605030141606,0xc1205018241206,0x1c0205018400205,0xc1605010140a06,0x1c0005018340005,0x80a03078080a03,0xc0a030080c020f,0x60b018080606,0xc10030100c0003,0x400202008180205,0x400200008a82002,0x2240c02010200202,0x180000028080a06,0x80002010201002,0x846020103c0409,0x2c1402010200002,0x2c160b01028160b,0x80a0603014160b,0x2c160b0102c160b,0x8040804008160b,0x1c160b010401607,0x2c040b058180a02,0x140a02090141606,0x2c16020682c0e02,0x2c040e0102c0407,0x80a06030141e02,0x228216f450081210,0x80408040091610,0x912050302c0c05,0x201002030140c05,0x8c0409010240402,0x3c04230100ae00f,0xe80a03010201002,0x14060700814063a,0x140605028140e01,0x46050280c1205,0xc1e050280c0e05,0xc02030083c0a05,0x2c060b018140605,0xc16030000c0003,0x1c020500814060b,0x207038040e01,0x1402070081c0e01,0x140000028140a05,0x7028140a05,0x3c4e0f0783c1e07,0x2c000b0001c0007,0x160b058000a00,0x2e20005800160b,0x1c000b000001600,0x2c1600050001600,0x14160b028001600,0x1a0d08034200d,0x441607058342000,0x2c200b038001600,0x2c0a10068401a0c,0x140000028141605,0x14000b000140a0b,0x341605058140e0b,0x2c0172058340000,0x9ae60f0482c1600,0x340a050003c4c26,0x5c1e0b058001a00,0x500e0582c1600,11]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_3 : List (List Nat) := [[w3,w104,w132,w157,w200,w222,w236],[w104,w113,w132,w157,w200,w222,w236],[w75,w100,w132,w157,w200,w222,w236],[w75,w81,w132,w157,w200,w222,w236],[w75,w104,w132,w157,w200,w222,w230,w236],[w75,w83,w104,w132,w157,w200,w222,w236],[w75,w104,w127,w157,w200,w222,w236],[w75,w104,w132,w157,w191,w200,w222,w236],[w9,w75,w104,w132,w157,w200,w222,w236],[w75,w104,w132,w157,w198,w200,w222],[w104,w132,w157,w174,w200,w222,w236],[w104,w132,w174,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_3 : LevelN true n117_T 8 n117_d8_3 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x140205018900a03,0x1c0a010280c1810,0x140a03028140a11,0x140023028140609,0x14060f02814060b,0x140601018041e05,0x901603028140a03,0x6001180c1603,0x40a030580c1603,0x400210008400205,0x4201000800020d,0x140a05028140210,0x140a05028140000,0x3c1e0f06800000d,0x1a000683c4c0f,0x1400058000e00,0xa00038000e07,0xb0002c000b,0x1607000001600,0x1c0e000381c000b,0x2c00050281c0007,0xe07028000e07,0x1401740001c0e09,0x1c0e0e0001c0e05,0x1c0a07038141e00,0x70381c0e07,0x140e070381c0e07,0x50282c0a0b,0x1c1605058140e05,0x9c4f750781c0000,0x2c00070001c1e27,0x128144a05928160b,0x24940b05818140a,0x2c484a0582c9406,0x181406031281606,0x18520b058180c0a,0x18460b0302c0c0b,0x180c060302c0c0b,0x291c06250180c4a,0x2451c0a475d81406,0x2c0c06030291c06,0x189406250191206,0x181206030180c06,0x1846060308c0c09,0x2c0603032484806,0xc16030480c180c,0xc4623268040601,0x2c0c0901824160b,0xc002301dc40003,0x4060101818060b,0x181603058480c03,0xc00030582c0c23,0x49a06018180600,0x2280209008180206,0x40c94008000377,0x2240c89030180236,0x180c06000009a06,0x181200000180c06,0xc06118180c23,0x4063e0180c0036,0xc16030500c0203,0xc060b0000c060b,0xc06050180c1600,0x2c06030280c060b,0xc06030580c1603,0xc16000180c160b,0xc02010000c0603,0x2c20030080c062a,0x2c06030280c0a12,0x481203018481603,0xc1c030780c0036,0xc1603018140603,0xc06070180c0a03,0xc14030080c0203,0x2c00030182c060b,0xc1603038000603,0x406010180c060b,0x1406030582c0603,0x624018240605,0xc06030780c1c03,0x6030180c160b,0x6c120902c0200,0x1a2f03800262a,0x140a1601c140d,0x5bc5e0c000305e2a,0x1a00068000e00,0x9c0027178b80007,0xb0000a000285c2f,0x28540a050a8000a,0x177000280176,0xb0000a000280000,0x2281431050b0142f,0xc0142a050402010,0xb05e8a162285e2c,0xbc582f160bc0000,0xc45430188000178,0x5400180c0562a,0x900e4e2701c0c06,0x2ef20b028080624,0x80e02058144603,0x1c1a0d038081209,0x900c24010201002,0x180c030500c1406,0x152b7800828020a,0x2c0a230282ef40b,0x2400004b2591289,0x120f070381e09,0x1406021188c1200,0x16000102c0000,0x3018000a03,0xa81400008400200,0x1400000582c0000,0x3800000008c0005,0x9c00000001e00,0x80009010900007,0x1002000000000,0xc06000000002,0x9744a240000,0x249223118001200,0x3caa0c2483caa09,0x3caa0f07954c649,0x1541e49079541e49,0x24aa0c04924920f,0x1241e55b808c9249,0x14493752483cab73,0x1241249079551449,0x1241e49079241212,0x489223119241223,0x3caa49249542449,0x14512510783c1e51,0x145145115228a209,0x1241e5507924aa98,0x3caa12449249255,0x3c9255249549249,0x8c1e0f0783c460f,0x28140a050244609,0x280c0b0302c140a,0x2c140a1482c160b,0x14160a0302c0c0c,0x2c14060502c0c0b,0x2816060582c157b,0x280c0b030281406,0x18220b03828660b,0x3016100581c0c0b,0xcef80a030286606,0x181433030cc660a,0x2c0c09030281406,0x1afa0b058181206,0x380c0b03090160b,0x181606070181606,0x2c0c050302c0c09,0x181a0b058180e0b,0x2c0c170782c0c07,0x181606140381606,0x180c09030240c09,0x280c0e070180c09,0x28161205028140a,0x28240a04828520b,0x3814240902afc24,0xcc140bbf828240a,0x6001433050cc14a2,0x28660a510cc1433,0x2f020b0482c1233,0x2901c0bc10381624,0x48240912024240b,0x381ca4048481c09,36]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_4 : List (List Nat) := [[w77,w104,w132,w157,w200,w222,w236],[w77,w104,w132,w200,w222,w236],[w104,w132,w157,w200,w222,w229,w236],[w87,w104,w132,w157,w200,w222,w236],[w100,w132,w157,w200,w222,w230,w236],[w100,w104,w127,w157,w200,w222,w236],[w100,w104,w132,w152,w157,w200,w222,w236],[w78,w104,w132,w157,w200,w222,w236],[w4,w104,w132,w157,w200,w222,w236],[w81,w132,w157,w200,w222,w230,w236],[w81,w104,w127,w157,w200,w222,w236],[w81,w104,w132,w152,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_4 : LevelN true n117_T 8 n117_d8_4 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x180a05058180a05,0x140a0b030140a0a,0x140c05028180e06,0x141606028181606,0x1c0c050282c0c05,0x180a06058180a06,0x140a0a05028140b,0x180a05050181606,0x2c140b05018140b,0x180a05030281606,0x400c05028280c0b,0x401410150280c0a,0x140c06050400c10,0x141606028181606,0x2c0c050282c0c05,0x180a06058180a06,0x3c0c09030240c0b,0x3c1e060308c0c06,0x2c0a0a0282c0a06,0x141605058141405,0x2c0a0b0282c0a0b,0x29120a05028140a,0xac1424050901412,0x28200a080281e0a,0x4014a6080282183,0x3d122412048200a,0x901e0f090ad1212,0x28000a000281e2b,0x1400050001400,0xa000001400,0x1c000a00034000a,0x28160a00028000a,0x34140d05034140d,0x340e0a068340000,0x401a07000400011,0x481a0a06828180d,0x2c00000682c700b,0x2c0a00058000a0d,0x481a0b1302c780b,0x240d068340000,0x48780706834000d,0x2814001e0984c26,0x1e0d00034000d,0x1c0e0d000381a0d,0x1c0e07038340e07,0x1c0e070381c180a,0x2c0e050381c0e07,0x1c0e070281c0e07,0x1c0e240381c0e0d,0x1c0e0e0381c0e07,0x280e070381c1e07,0x9014240502c140b,0x1c14070381c0e07,0x1c0e270509c1407,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c165a058480e07,0x2c4e0b1381c0e07,0x9c0e240381c0e07,0x1c0e271389c4e12,0x28140a050280e07,0x2c480abf5ec480b,0x23c0e0a090904824,0x2848241201c480a,0x23c140b050901424,0x23c480a478291e0a,0x291e24050911e0a,0x491e0a47828488f,0x2d1e0b1202c700b,0x29c16244782c4624,0x911e8f1202d500b,0x481224478251e24,0x281438092a15012,0x23c488f1223c480a,0x1c140a050291e24,0x280e0a05028140a,0x281580be028140a,0x44140ac18a8140a,0x28140a068280e0a,0x281427050281407,0x28140a050285c0a,0x5d8140a05028140a,0x28140a05030140a,0x28140a05090140a,0x28140a05028140a,0x90140a05028140a,0x305e1105028140a,0xbd522f120bc482f,0x18c4824120905e63,0x90480c0898c1811,0x2c20070582c4824,0x610460b028140407,0x140a05058281602,0x140a0b05df4160b,0x2c0e0b0681c460b,0x614460b0203c160e,0x2c944a058281604,0x30140b1202c1609,0x8162412090180a,0x200406030081209,0x180c24058180408,0xc24070188c4606,0x1c02070181c0207,0x180e03058180a03,0x1c0e001201c0405,0x80e03070080e03,0xc48030080c020f,0x624018080606,0xc0403038000e03,0x802060081c0608,0x207038080e01,0x80408008080e01,0x180000038080c06,0x80002010201002,0x84e02010480407,0x901a03010200002,0xc1810068040e03,0x140611038340210,0x80a060580c1606,0x34060d06800240d,0x41e020680c1c02,0xc0c031200c0203,0x600018900602,0x41a030400c0403,0x34040d008080206,0x4040d00800020d,0x340406030080408,0x81008010180000,0x82402068080002,0x81000010084c02,0x4824030080c0203,0xc48241204a7a03,0x1c2400018480007,0x3006030480c0e03,0xd46c031b00c1812,0x470011c0046a01,0x55e01000070c93,0x46aaf0080c0787,0x62024381c0480236,0xc0623c56240000,0x4964361b2cb1623,0x24078c090e00000,0xd82412090247003,0x2342412000e02436,0xc6c031b0006c00,0x342207000301800,0xb45400038281a00,0x28142a16d48002d,0x34000d0001c000a,0x4e63170000e00,0x282200050b85a27,0x1400168280011,0x28140c000281577,0x5a00c3000000c,0x28220a00028000a,0x301863050301411,0x3022630518c140c,0x2cf1c0000634220c,0x30000008accc663,0x2cc1811318302263,0x400e0904800c600,0x8c24050280c0e10,0x140a23c788c0612,0x1c160b0282c1605,0x3c1c0e0781c1a0d,0x48460ac808c060a,0x241609059349a03,0x634020a008287388,0x812090100000b5,0x180408040080c06,0x8c4606030180000]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_5 : List (List Nat) := [[w81,w104,w132,w157,w200,w222,w233,w236],[w7,w81,w104,w132,w157,w200,w222,w236],[w45,w81,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w180,w200,w222,w236],[w76,w104,w132,w157,w200,w222,w236],[w103,w132,w157,w200,w222,w230,w236],[w103,w104,w127,w157,w200,w222,w236],[w83,w132,w157,w200,w222,w230,w236],[w104,w127,w157,w200,w222,w230,w236],[w104,w130,w157,w200,w222,w230,w236],[w104,w132,w146,w157,w200,w222,w230,w236],[w40,w104,w132,w157,w200,w222,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_5 : LevelN true n117_T 8 n117_d8_5 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0xe00080000000,0x6000180006,0x1910000c0000,0x48000005800060b,0x6030000c00,0x180000,0x32400018000612,0x40001088001400,0x180000000181800,0x180c06010000400,0x193010000000,0xa03000097008,0xc0005000002400,0xc0003118000194,0x41801000000023,0x423000441400,0x32a02000001809,0x2000200400,0x1600038002000,0x2c0005,0x4d078001c00,0x240000,0x8c0006000180000,0x480c060380c0c23,0x1b2c030301c0c06,0x48140601e5c0606,0x80000050040206,0x200423030080c06,0x182006058180408,0x180c06030180c07,0x180c06038181a06,0x181606030180c06,0x1800065ce381789,0x1400038180c00,0xa03000140a,0x14000a0002c000a,0x6600000000280006,0x1400030001600,0x1c1607030180e07,0x1c000b000441607,0x1c66060602c200b,0xcc0e00006640e06,0x1c0e060301c6606,0x1c0c090302c0c06,0x180c07030000007,0x181600048180c06,0x2c00070002c0009,0x3c1606038000a00,0xa01c0b0302c0017,0x180e00000181600,0xc06048180c09,0x1600028000007,0x2c0a05000280005,0x140a05038140a00,0x140a00058140a00,0x14000b00014000b,0x1605028000e00,0x14000382c0a05,0x28000a028000a05,0x1400,0x140a0500028000a,0x400e10038140e05,0x1c2007000005407,0x141605028400e10,0x140000028140a05,0xe05028140a07,0x8c1e0f0783c0e00,0xe00038000e0f,0x1c0f980001c0007,0x4800070001c0e00,0x6681a070001c0e00,0x1c0e070001c0007,0x1c0e070381c0e07,0xe070381c0000,0x1c0e07039380e00,0xe07058481612,0x2c00000681c1a00,0x70589c163c,0x48780d000001a07,0x280e001e09c4e27,0x34000d0001c0007,0xe070501c0000,0x1c0e070001c0e07,0x1c54000381f3200,0xb40007038300007,0x9c00070381c0e00,0x1c0007138000e07,0x1400050000e07,0x1c140000028000a,0x28000a038000e00,0x1c0e070381c0e00,0x1c0e070381c0e07,0x1c5eba178b40e07,0xbc4e2f1381c0000,0x9c0e24000000e07,0xe271389c4e2d,0xc02030080c0007,0x1c06070380c4807,0x1c0e001201c0607,0xc0e03060340e03,0x40e01038040e07,0x400010381c0207,0x13802030181c0207,0x48259b0081c0207,0xc1a07000000f9c,0x1c78361b0f01a03,0x3406030681c0000,0x78271b0db3a3c,0x3400070001c1a07,0x14000380c1a03,0x280024054d8000a,0x280186000280024,0x1c0007000280007,0x340e00050001407,0x1c1a070681c1a07,0x1d7c0d068341a0d,0x67c6a35cf0340e0d,0x540d038000007,0x9c79a006834000d,0x340e000001c7827,0x301a0d0003401a1,0x78261389f443c,0x3400070001c140a,0x340027068340026,0x4dc060a018040601,0x2806240500c480a,0x280007050030e03,0xc14070380c0e03,0x1c02070081c060a,0x20d038040e01,0x1c180d068041a01,0x6906a35d18040e01,0xc540d038000007,0xd879a506834060d,0x340e000001c7836,0x18c1a0d0183407a6,0x78261b0db4e3c,0x3400070001c140a,0x340627068340626,0x904a0ad4094060a,0x481612090944a03,0x1c0207cd84b360b,0x4023a331b0f3c01,0x2c70380830c2063,0x6a40407000000e0b,0x1406020680c1205,0xf06c361e0275409,0x175605058e0700b,0x6b40409d60180a06,0x4812120480813ae,0x810080102c1612,0x4f4060b01890140b,0x2c1607008040e0a,0x80e000001c240b,0xc040d0182c160b,0x2c6c0b11ebc160b,0x2c16120582c163c,0x18d899fce02f380b,0xcd88103184023a4,0x8f60051c02c160b,0x24040b058180a06,0x4825b1628481202,0x40804008160b]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_6 : List (List Nat) := [[w104,w132,w152,w157,w200,w222,w230,w236],[w45,w104,w132,w157,w200,w222,w230,w236],[w104,w132,w155,w157,w200,w222,w230,w236],[w104,w132,w155,w157,w200,w222,w236],[w46,w104,w132,w157,w200,w222,w230,w236],[w46,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w191,w200,w222,w230,w236],[w104,w132,w157,w195,w200,w222,w230,w236],[w104,w132,w157,w195,w200,w222,w236],[w104,w132,w157,w198,w200,w222,w230],[w104,w132,w157,w158,w200,w222,w236],[w104,w132,w154,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_6 : LevelN true n117_T 8 n117_d8_6 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x900e0aa101c0607,0x1c0f88120927003,0x40e070381c1607,0x1c0e070381c0207,0x102701c0e07,0x1c0e07d901c7007,0x2c78071b01c160b,0x2c0a0b0281c0000,0x6d0120d06ecc1a07,0x341c0d0782c0e27,0x1c06070181c0e07,0x7008040e0a,0x1c0e07da81c7007,0x2c78071b01f6c0d,0x1c160703e24160b,0x1c0e070381c0e07,0xe332701c0e07,0x180c0503014000b,0x2c0e27db8240c0d,0x6e0060a030381a06,0x4e40603120901542,0x34178a1200c493a,0x1c0207068901a0b,0x40540d068341a01,0x6a4060308034200d,0x1c000003ee47038,0xf06c361e02c160b,0x34060b0000361ab,0x6e8783c058140605,0x2c1626dd88c1a0d,0x2c200b068981a0f,0xe80a3a028140a10,0x140a05028141405,0x2c0a05028140b32,0x3416231182c4623,0x141e0b0782c480b,0x140a07028400a05,0x402010028140a05,0x402010080a82010,0x140a05080402010,0x140a05048140a05,0x140a0d028140a23,0x141e05028140e05,0x140a050283c0a05,0x140a0d028144605,0x3c0a05028140a05,0x3c1e0f118341a23,0x341e0d0783c460f,0x1c060b01890140b,0xc0607008040e0a,0x7de02c700b,0x2c6c0b028341607,0x2c060b9d82c063c,0x34160d0582c178b,0x3467a5068341a0d,0xbd60cc1a33,0x34060b0580c0c0b,0x6f4120606818163c,0x181c0d0302c1626,0x2c0e060582c1406,0x2c0c100581c0c05,0x2c0c0b058180e0b,0x181206058181206,0x14160a030341607,0x181606070181606,0x18160b0582c160f,0x2c16060582c0c0b,0x2c0c0b0582c1606,0x1816060302c0c0b,0xcc67a0198186633,0x180c33198186633,0x18160b030180c09,0x181c0603034160b,0x240c0d0302c0c06,0x180c09030181206,0x1c0e24a20181c0d,0x900e07018280607,0x1c0e070681c0e12,0x1c0e070081c0207,0x1c0e070381d9007,0x1f7c0b039389c07,0xc0d0308c1a07,0x1c240d0381c0e00,0x1c0000068f00e36,0x1c4e12048081a02,0x928a0204020040d,0x6fc060a01890480a,0x9318120180c4807,0x40e0d120341a0d,0x6981a0d068340207,0x2f52ca068341a0d,0x340dba096b417c0,0x1c00000380c0606,0xf06c361e0241a38,0xc040d018340000,0xf04dc11e048700d,0x900408040081a0d,0x480c06120d41a0d,0x81424090481402,0x480424090e00407,0x201002120341a24,0x1c040d030186a02,0x82002038d4200d,0x341ba106808700d,0x8040804009940d,0x2c04050302c0c05,0x6cc04120301b5c02,0x81008010181a06,0x341a07010341a02,0x81e0203b1c1402,0x34040f01038040e,0x32c240263834040d,0x824020900805c2,0xd4d068390081008,0xf02412395182472,0x1c87012390f0e412,0x48d012091c82412,0x1a06b9d091cb3a72,0x70c6acc340f0d035,0x688d0681c1a07068,0x69cc668689a0d068,0x30d06334030d011,0x4879c5e20f018d1,0x1a369b1090e02438,0x1a0126807eef6e68,0xf04c26130277a0f,0x18cd00f1e0f0d068,0x1a0d012318f01e68,0x24d1c2e08482438,0x1a01812048e02468,0x28140a050282412,0x28140b050180c0a,0x180a0b038181606,0x2c140b05018140b,0x180c0a030281606,0x1c0c0b0301c140b,0x280c0a19818200b,0xcc0c331982867c6,0x180c0a050180c0a,0x2c0c0b030240c0b,0x180c06030181a0b,0x181206058181206,0x34160b03014160b,0x181606078180e06,0x240c0d0302c0c0e,0x180c09030181206,0x28140a050181c0d,0x280a05058140a05,0x140a05028142405,0x2c1405028280a05,0x28160a1182c140b,0x140a0b0502c140b,0x140a05038141605,0x401410050140a05,0x28201005040540a,0x140a05028401410,0x2c0a050282c0a05,0x140a05058140a05,0x140a0b028140a07,0x140a0b028141605,0x140a05058140a05,0x341a23028140a05,0x3c460f0783c1e23,0x683c1a0f]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_7 : List (List Nat) := [[w104,w132,w157,w200,w222,w227],[w5,w83,w132,w157,w200,w222,w236],[w5,w104,w127,w157,w200,w222,w236],[w5,w104,w132,w152,w157,w200,w222,w236],[w104,w132,w157,w165,w200,w222,w236],[w96,w104,w132,w157,w200,w222,w236],[w101,w104,w132,w157,w200,w222,w236],[w83,w104,w127,w157,w200,w222,w236],[w83,w104,w132,w146,w157,w200,w222,w236],[w40,w83,w104,w132,w157,w200,w222,w236],[w83,w104,w132,w157,w198,w200,w222],[w104,w127,w142,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_7 : LevelN true n117_T 8 n117_d8_7 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x28160a05028140a,0x34141205340140b,0x281e0a13028480a,0x34140d05034140b,0x29a40d05034be0a,0x2c1e0b07834140d,0x3c160f05834160f,0x5c1ed006834240b,0x981a0f07849a0d0,0x1c019a03834000d,0x16000381c004e,0x34000d00034000b,0x341a00068340007,0x2c0e00038000e00,0xe070001c0e00,0x1c0007038004807,0x1c0e070381c0e00,0x70381c0e07,0x480e070381c0e07,0x1c00000382c240b,0x70589c163c,0xf04e27138487807,0x1c0e000001c0007,0x2814000a828140a,0x28002a0502801c6,0x5a0a05000180a,0x9c140a050001a0a,0x17c4c0a050280028,0x51c000a000280007,0x28000a05000140a,0x1400038005a00,0x1c000a000280e0a,0x280e0a038280e0a,0x280e0a038341407,0x717b4c5e2d,0xb40e2f138bc7807,0x9c5a3c038340000,0xe00038f04c27,0x1c20070581c0e07,0x176c070581c0e07,0xe4160905814160b,0x2c4e0e0582c0e0b,0x71c0e000203c1e0b,0x2c160b000280e04,0x1c0e070382c0e39,0x1c00000381c0e07,0x9c0807038e40ed4,0x1c0e000002c0807,0x1c160b0389c720d,0x2c160b0302c0c0b,0x2c160a0302c0c05,0x9016070302c1606,0x18160b0301c160b,0x180e07058180c07,0xcc0c100581c0c0b,0x1c0e071201c0c07,0x1c0c06038cc0c33,0x1c0e06030180c07,0x180c06038181606,0x240c0b030240c06,0x2c16060381c1606,0x2c0c0f0301c0c05,0x181206058181c06,0x181206030240c07,0x140a050301c1c06,0x140a0a028140a24,0x140e05028142005,0x141205028140a05,0x2c0a050288c0a05,0x140a05038140a05,0x400e0f028140a0f,0x140a24028140e0b,0x900e24058901605,0x141e0b0782c0e0b,0x400e10038140a05,0x1c20070381c4807,0x140a05028400e10,0x140e05028140a05,0x1c4824038140a05,0x1c1e230783c1e0f,0x90480a0103c0e0f,0x1380e02050901a02,0x140407038400410,0x80a06058081606,0x81a24038080e07,0x38040f0101c0e0d,0x1389c07078081c02,0x900424030184807,0x904807120084824,0x810080101c4824,0x1c9c02270180c07,0x900e07038900e02,0x180c02010201002,0x200406120180e02,0x1c0424038080408,0x82402010480407,0x340e00010201002,0x1c0e000381c0e00,0x1c00240381c0007,0x4807038004807,0xe07000900e07,0x9c0e070009c0e07,0x2800070381c0007,0x1400050001400,0x1c1400038000e00,0x1c0e0700028000a,0x1c0e070381c0e07,0x35f90070381c0e07,0x9c0e000001f92d7,0x1c00000389c4e27,0x1c4e271389f9427,0x40c612cd8000e00,0x2448050100cc610,0x140424038240609,0x241202028180c05,0x810080102c1602,0x2f360b01828060a,0x3679001038040e12,0x70582cb45a,0x168165b1b0d8b607,0x1c060209048165a,0x2c160b01090480b,0x1c1403018280e03,0x48160b0581c0201,0x2c6c0b038000007,0x18c20103182f385b,0x241202028180c05,0x810080102c1602,0x2db5c90582f380b,0x4b96db09168160b,0x110c64409674e412,0x3c886322030880c,0x1101e72049101272,0x3ce4632218ce40f,0x1c81244049c82444,0x13c9e44090488812,0x48e41239048e444,0x11024722d1c8b672,0x110241239674e412,0x111ba4f2213c884f,0x1109e44279109fcc,0x734b6dd2211089ca,0x48b4122d048b7ce,0x9c4e44391c889cb,0x1c88844391c88827,0x2814070501c8872,0x1407038000e00,0x140a00028154c,0x700044000a,0x1400050280e00,0x1c140705028142a,0x280e0a038280e0a,0x28140a038280e0d,0x281a00050281a00,0x34000a05034000a,0x1400068000e00,0x28140d000281407,0x1c2263318441a00,0xa84e271501c0000,0x9c2263038000007,0xe000398c2227]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_8 : List (List Nat) := [[w51,w104,w127,w157,w200,w222,w236],[w104,w127,w157,w188,w200,w222,w236],[w55,w104,w127,w157,w200,w222,w236],[w104,w127,w146,w157,w200,w222,w236],[w40,w104,w127,w157,w200,w222,w236],[w104,w127,w152,w157,w200,w222,w236],[w104,w127,w157,w200,w222,w233,w236],[w7,w104,w127,w157,w200,w222,w236],[w45,w104,w127,w157,w200,w222,w236],[w104,w127,w157,w191,w200,w222,w236],[w9,w104,w127,w157,w200,w222,w236],[w104,w127,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_8 : LevelN true n117_T 8 n117_d8_8 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x28140a0501c0e07,0xa8140a0573c140a,0x28140a06028140a,0x28140d0501c0e11,0x9c140a050280e07,0x17c5c0a050281428,0x1c1407050280e07,0x28140a05534140a,0x1c0e1105028140a,0x28140a0381c140a,0x1c140a038a8140a,0x1c14070501c1a0a,0x4414070501c1a0a,0x1c1a2f038bcc62f,0x341a071789c5e2a,0x18c222713844c607,0x2814070681c1a07,0x28142f050bc1407,0x28542f050281a2f,0x1c140d03844145d,0x440e0715028bc0a,0x341a0d068340e07,0xcc66070681c1a07,0x1c0e070681c1a07,0xbc0e07179745e5d,0xbcbc2f2f01c0e0d,0xbc180d068bc220d,0x341a0d1781c0e0d,0xbcbe2e068340e07,0x345e28138341a0d,0x1742263038341a07,0x340e0d03974225e,0x281a2ce8034142c,0x1c0e2c068341a0a,0x341a2c060341a2c,0x34580d0681c5811,0xb04e0d068b00e07,0x281411038b81a0d,0x28580a150b00e0d,0x1c140d038441463,0x340e2c180284e0a,0x3422070881c0e0d,0x1c2010038341a07,0x18c580d0881c1a0d,0x1c580d038b0622c,0x340e30160c05807,0x444e27088c00e0d,0x44c60d038340e30,0x177a25d050b0c611,0xb0ba5d160a8580a,0xb73c2d08974ba11,0x1c58303198c61c8,0xb01a2c039741a5d,0x18cba5d318b0ba5d,0xc0c663180402010,0xb0222a2e830182c,0x1cba0d16034ba07,0x1744e2c139745c2c,0x174182c06044ba2e,0x174585d16174582a,0xc0ba112e844ba2c,0x18c605d0898cba11,0xbfa42f050bc6063,0x346207178285f52,0x30182f0398c1a2f,0x34620717844545d,0x1785c2f038c41a2f,0x445e2e2f09c5e27,0xbc5e2f178bcc62f,0x7245f9f178445e5d,0xbc5e63150bcbc2f,0xcc66632e974c631,0xa8ba632f178c633,0xbc620c08974182f,0x445e5e179785e31,0x74c541131974225d,0x17854112e844bc5d,0xb00e070381c545e,0x280fd503f500e07,0x90542c038b3ac07,0x1c0f8d120c4482c,0xb06027138c00e07,0x1c58070381c0e07,0x1c0e2c0381c0e2c,0x1c0e070381c0e07,0xb01a071601c0e07,0x75c0e07160300e07,0x9c0e071601c0e07,0xb0622c1381c0e2c,0x1c0e2c038a80e31,0x1c0e30160c05807,0x9c543003f600e07,0x1c0e07038c04e27,0xbc002f000bc0007,0x178005e00,0x1a00050000000,0x5e0017890000a,0x1c1a070681c5e07,0x341a0d198cc0e0d,0xbcba0d038340e1d,0x3400071501c5e5d,0xbcbc070381c0e07,0x340e000001c5e5e,0x301a0d0003401d9,0xba262f177b43c,0x3400070001c1a0d,0x341a0d0017c4c0d,0x1400068005027,0x341a0a000340024,0x340007038b0380d,0x3b60d06800180d,0x4e0d068001a0d,0x1a00038981a0d,0x90002400090002c,0x6000000000000,0x1c5807068b00027,0x1c2010038340e0d,0xc45831160340e0d,0x1c5407068000e2c,0x3b807180b0602c,0x9c4e2a1801c1a00,0x1c00070001c6026,0x280e0703f740e07,0x1c0e070381c0e07,0x1c0e070681c0e07,0x1c0fde0381c0e0c,0x1c0e270381c0e07,0xbc0e070381c4e07,0x6385e5d178bc5e2f,0xbcbc2f0381c0e07,0x1c0e070381c0e27,0x1c0e070381c0e07,0x1745e5d0381c0e07,0xa80e070381c0e2f,0x1c0e2f2f0bcbc07,0x9cbc5def89c0e07,0x1c0e070381c0e5d,0x1ef024aa0900e07,0x1c0e0a03f800e07,0x1c0e07088901824,0x9c4e271381c5a07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x302207038a80fe1,0x7700e070381c220c,0x1c0e271389c4e07,0x1c0e070381c0e0d,0x300e270381c0e27,0x444e070381c0e07,0x1c0e071389c4e27,0x340024000280007,0x180d068341400,0xa81a0d007881a0d,0x1a0d0001c0e07,0x981a0d0009c1a0d,0x900024000340007,0x900000120004800,0x9c003c000340000,0x340e0d038340e00,0x340e0d0681c1a07,0x1c220c060441a07,0x9c78070680001d8,0x1c1a000381c7827,0x984e27088f00ee3,0x44c600038000e3c,0xb8542daa8a8c611,0x44180c088b8c663,0x18c2263e50b7442d,0x18c22632f98cc611,0x30180c318301863,0x4418111718cc62e,0x77c55da1574c220c,0x18c5c6317044be63,0x60441811]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_9 : List (List Nat) := [[w104,w132,w157,w170,w200,w222,w236],[w40,w104,w132,w146,w157,w222,w236],[w104,w132,w144,w157,w200,w222,w236],[w104,w132,w157,w200,w222,w231,w236],[w6,w104,w132,w157,w200,w222,w236],[w48,w104,w132,w157,w200,w222,w236],[w104,w112,w132,w157,w200,w222,w236],[w39,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w200,w222,w225,w236],[w1,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w160,w200,w222,w236],[w40,w104,w132,w157,w198,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_9 : LevelN true n117_T 8 n117_d8_9 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0xc0a05018040601,0x2c0a0501814060b,0xc00090182c0609,0xac060b0184801a8,0x416010280c560b,0x40e030800c0e01,0x744c801048041210,0xd8020f720040001,0x14060b018140a01,0x240a0905814140b,0x2c0a0b000000a0b,0x2c1203048241605,0x3406070002c060a,0x3c12090380c1a00,0xa01c09048240617,0x241200000241203,0x1e09048241209,0x81602058080036,0x300a0b0102c040b,0x2c040b010141606,0x2c160b010080402,0x180a0202814040b,0x8160b0582c0a06,0x80a05010081008,0x405410028180c05,0x81008010402010,0x140405010140a06,0x141202010080a02,0x81008010180a06,0x1c0e07010201002,0x7900be3028140407,0x140a02090141405,0x81209010140c06,0x2010020381c0e07,0x1c0a07028140402,0x80a06030140a02,0x1c0e07038080e07,0x180408040080e07,0x140a23028080a05,0x14040f010140407,0x140406030081e02,0x81008010180a06,0x81e02038080e02,0x81008010084e02,0x24000500040000d,0x48001200,0x1a00050000000,0x480007890000a,0x34200d028402005,0x342000000341a10,0x2000088340e0d,0x401a0c068402007,0x14120504814200d,0x140a0d028000005,0x140e0d028001600,0x9068240a09,0x1a00048341a0d,0x2412090481c1a0b,0x1a05028001209,0x2e0f06834000d,0x340028070341a0d,0xa02120000a02,0x30200502814040a,0x182207028140a02,0x140023028080a05,0x14040f01014040d,0x140010000401e02,0x81200010000c00,0x200002000000000,0x400405030180a02,0x400000068400410,0x180402040200410,0x80c00000140406,0x340400010081008,0x80426010081e02,0x7940e07038081000,0x1c0e070501c0e07,0x140a070381c0e07,0x1c0a050381c1607,0x240e07038340e07,0x380e07038140a05,0x1c0e070781c0e07,0x241205048240a07,0x3c0e070381c1209,0x140e070283c4e27,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0a05048141205,0x240a090281c0a05,0x240e090381c0e07,0x1c0e09048241209,0xc020b0580c0e07,0x2c160b0182c0601,0x8c060b0182c1603,0x2c060b018000600,0x2c02100181c0203,0x2c16030282c0e03,0x24060b05814060b,0xc0e000280c140b,0x2c16070182c000d,0x2c1e030582c1c03,0x41201448041601,0x229cc0100007a48a,0x2c160b058041c01,0x2c16000002c1689,0x2400001182c160b,0x39c1223070244623,0x2c0e07010001c00,0x1c0e020501c0e02,0x1c0c070381c0407,0x1c0e070481c040b,0x80e02070080e02,0x1816070381c0e0f,0x1c040b058081606,0x810080101c0e07,0x1c0e02038180c07,0x1c0e070381c0e02,0x180c02010201002,0x1816070301c0e02,0x80e02010201002,0x81202010240407,0x2c000b010201002,0x1600058001600,11,0x90000a00034000a,0x2c16330002c000b,0x341a33068cc1a33,0x340e0d068cc0000,0x406607000400011,0x24660d19834180d,0x16000682c120b,0x160002834160b,0x2c1c0b0702c1605,0x341a0d00000460d,0x1c1a05000340023,0x122607024463c,0x34000d00034160b,0x34000e06834000f,0x1602058001402,0x30200b0581c040a,0x1822070582c1602,0x2c000905808160b,0xa01c0b0102c040d,0x2c2e0f058081602,0xc00058001600,0x102c0002,0x181602040000400,0xcc0433198081606,0x20043319800000d,0x2c0406030080408,0x20040605800000b,0x81a02000080408,0x402048080409,0x2c0e070381c0408,0x7980e070382c160b,0x1c24070501fce07,0x1c0e23058241607,0x1c4e0b0702c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0a070381c0e07,0x2c1207038140e0b,0x1c0e0b0381c1609,0x140e0b0702c1c07,0x1c46070381c1a07,0x1c1c070381c0e07,0x1c0e070383c0e07,0x9c1c091189c0e23,0x12492070381c0e09,0x124de49379249249,0xa0922811924180c,0x1bc92232488c920f,0x1249249249242249,0x72c93b12483c93e8,0x3acde0f37924926f,0x44dfd3089bfd211,0x7ac1fea2483dd66f,0x7b01e49079241e49,0x3da0f]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_10 : List (List Nat) := [[w104,w132,w152,w157,w178,w200,w222,w236],[w104,w132,w157,w178,w200,w222,w236],[w132,w152,w157,w178,w200,w222,w236],[w132,w157,w178,w200,w222,w236],[w35,w104,w132,w152,w157,w200,w222,w236],[w35,w132,w152,w157,w200,w222,w236],[w35,w132,w157,w200,w222,w236],[w7,w104,w132,w152,w200,w222,w236],[w42,w104,w132,w157,w200,w222,w236],[w45,w104,w132,w152,w157,w200,w236],[w104,w132,w152,w157,w200,w222,w233,w236],[w104,w132,w152,w157,w200,w233,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_10 : LevelN true n117_T 8 n117_d8_10 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 512 7 [0x140a050381c0e07,0x140a0501fb80a0b,0x8c4605028140a05,0x3c0e070381c4623,0x40e010283c1e0f,0x400e070381c0e07,0x2c0a000001c0e10,0x1c0a230288c0a0a,0x140a05078141e05,0x244605000000a05,0x3c0e070381c4609,0x9c1e230383c1e0f,0xc20010800c0e01,0xa41741018140a07,0x61416050280c0a03,0x320031182c4603,0x1c07c7005080607,0xc4e0b1380c1e0b,0x1c0201038040a0f,0x40e030800c23ef,0x40e01038307410,0x1c740100007a807,0x2c0605028040e01,0x1416050502c0a03,0x2c0a07000000a0b,0x8c1203f8fc01605,0x3406070063c0609,0xc1e0f0380c1400,0xe0f018386c0e,0x3d06c36f903c0e00,0x140a00038000e0f,0x140a05038140e05,0x1c0e07038140a05,0x1c0e070381c2007,0x1c0e070381c0e07,0x140a05028140e07,0x1446050281425ee,0x140e050288c0a05,0x3c0a050283c0a05,0x140a05028140a05,0x140a05038140a05,0x8c4605028140a05,0x3c0e070381c4623,0x1c0e070383c1e0f,0x9c1e0f0783c0e23,0x400a070381c0e0f,0x400e10f981c0a07,0x7540e10038400e3a,0x1c20071d01c0e07,0x8c0a2902d040a10,0x140e05fa0144605,0x7d84623fa83c0a0f,0x9c4e0f03f1e8407,0x7e01e07fb88c0e0f,0x1c4e0707bd04e27,0x1c0e07038140a0f,0x140a05028e80a0b,0x1c0e071182c120b,0x1c0e0f0583c1607,0x141605028100e07,0x140a05028140bee,0x1c0e230588c1605,0x141e0b0782c0e07,0x140a07038140e07,0x100e05118144605,0x140a07028100a0f,0x1c0e071383c4807,0x140a3a02fb80a07,0x1c460b1182c0a05,0x3c160f0581c0e07,0x140e05038140a05,0x1c0e05028140a05,0x1c0e070381c0e07,0x140a070381c0e07,0x140a23028140a05,0x140a07028144605,0x141e05028141e05,0x140e05028140a05,0x140a05028140a05,0x3c0e230381c0e07,0x1c0e0f1383c1e0f,0x140e0a0501c0e07,0x48142305014140b,0x284e0a038284807,0x400e050382c0a0f,0x1c0e07eb01c2007,0x2c0a10038400ef7,0x140e05058141605,0x1c48240382c0a0b,0x1c1e121389c240f,0x3c0e27,0x140a05000140a00,0x140005000300a05,0x1400050001c0a00,0x1400050001c0007,0x4800120000a05,0x3c000f000000000,0x1c0e05028140a00,0x1c00000381c0e07,0x140a070381c0e07,0x140a07028140a05,0x3400000381c0a05,0x3c4e0f0783c1e07,0x8c14020001c0007,0x1c040a11e3c0423,0x80e07080082010,0x140c0b0102c0c05,0x341207010140a02,0x81e020381c1a02,0x400e0f01038040e,0x80a06030140e10,0x1c73b2038081209,0x180c05010201002,0x80e070801c0405,0x9f0070381fae07,0x180c05010081008,0x80c05030140405,0x81207010081008,0xbf20f118080e07,0x201002078084602,0x1c0c070301c0c02,0x181805038140e06,0x180c06038180a07,0x1c0e06030180c09,0x140a05028140e07,0x2c0c05030180a05,0x140c0b058180c0b,0x140c06028140a05,0x1c0e060301c0e06,0x140a06028140a06,0x180c06028140c06,0x180c06030180c06,0xa06048180c09,0x14000b0282fe805,0x1c160b038001600,0x1c0e050582c160b,0x1c0e050381c0a05,0x1c20070381c0e2a,0x4016070381c0e07,0x180c05048180000,0x141e06fd02c0a06,0xa0b0282c0a06,0x140e050381c0c05,0x1c0c0d0302c0a0b,0x1412090482c1609,0x3c1606038340c05,0x1c16270782c160f,0x140a050281c160b,0x180a06030140a05,0x2c0c0605818160b,0x140a050302c1606,0x400c05030180a05,0x2c0c060581c0c07,0x140a06038400c0b,0x140a06028140c05,0x180c050281bf60b,0x180e05030180c06,0x180c09030180c06,0x240c06048180c0b,0x1816060302c0c06]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_11 : List (List Nat) := [[w104,w132,w152,w200,w222,w233,w236],[w104,w132,w152,w157,w191,w200,w236],[w9,w104,w132,w152,w157,w200,w222,w236],[w9,w104,w132,w152,w157,w200,w236],[w104,w132,w152,w157,w198,w200,w222],[w84,w104,w132,w157,w200,w222,w236],[w104,w131,w157,w200,w222,w233,w236],[w7,w104,w132,w157,w200,w233,w236],[w45,w104,w132,w200,w222,w233,w236],[w104,w132,w157,w191,w200,w222,w233,w236],[w104,w132,w157,w196,w200,w222,w236],[w104,w132,w157,w198,w200,w222,w233]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_11 : LevelN true n117_T 8 n117_d8_11 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 1024 6 [0x50000700007,0xb0000701c07,11,0xb0000000000,0x140701c050000b,0x1c0701c0701c07,0x1c0701c0700000,0x1c071380700000,0x1c0501c0501c07,0x340701c0701c07,0x1c0701407015fc,0x340700000,0x9c0e025fd03c0d,0x70140500009,0x34000340d00007,0x1c0701c070000d,0x2580701c0701c96,0x1c062580601896,0x18090240601807,0x1c960182709c06,0x258060189625807,0x1c060180701c06,0x180701c0601807,0x1c070182301c96,0x1c0601c9603007,0x1c960240701c06,0x189601c0601c06,0x1c0601c0b01806,0x18060180601c06,0x1c060180601806,0x18060180601823,0x2c0609c0601823,0x1c4e01c0b03424,0x340701c0701c10,0x140b02c0502407,0x380d01c0d01c07,0x7dc070000703c0d,0x34070002401c24,0x1c0701c0701c0d,0x1c0701dd801c07,0x2402000003ec07,0x20020180600807,0x970000600808,0x340701c060180d,0x340609c2301c07,0x90060900601807,0x7f807018fd3f006,0x2c060180902409,0x1c070180602c06,0x3f0070180601806,0x902308c9701cfc,0x25c060189725c23,0x9c060180902406,0x25c0701c9701827,0x3f00625c0601897,0x18073f00601807,0x24090180d03497,0x25cfe0180602497,0x18060180601806,0x18230180601806,0x144511100608c06,0x3df203c0f15444,0x1541203c1203df8,0x3c55024091540f,0x240908c0f03c0f,0x154440e5b411023,0x154631100c1100f,0x11055110511540f,0x1105103c4403c51,0x1102a1105111051,0x3c0f154ff11044,0x3c5503c0f03c55,0x3c0903c5503c0f,0x3c0f0245503009,0x15409024447e423,0x3c091540915409,0x7f4090240f02455,0x3c0f0244403c55,0x1104403c0f11027,0xc4408c2302423,0x2c0101c0302c0b,0x140301c0104003,0x140b01c0302c0b,0x240302c0b64403,0x2c0001c0302c0b,0x3c0301c0001403,0x2c0b0380302c0b,0xc0b00c0100c01,0x2c0b00c0b02c0b,0xc006480302c03,0xc0b00c0b0000d,0x40b0040b00c0b,0x900d0040900501,0x5010900100001,0x2c0b02c0b0040e,0x2c0b02c000000b,0x24000002402c0b,0x2502038097fd02,0x70000e00024,0x60000b0000b,0xb00006,0x2c000280000000,0x602c0002800,0x2c06018070000b,0x3407018070cc06,0xcc0b0cc0700000,0x18070cc060300b,0x2c070180601806,0x18070180b00007,0x18060180601c07,0x240601c0000006,0x240602c0002c00,0x18090180602406,0x1c000180b03400,0x5f0380b01800,0x1030380b0180b,11,0x14050140001405,0x18000140001405,0x14000300b01400,0xb0000b01800,0x60000600005,11,0x18050000b00006,0x18100400601406,0x2c0b0000002c0b,0x18060181004006,0x180b0140601806,0x90180601806,0x18090180602c00,0xb0180602406,0x180002c06,0x18070180701807,0x1c0701c0601806,0x18060300b01c06,0x70000701806,0xb00006,0,0x1c060000b00006,0x1c0701807,0x1c0701c07,0x180701c0602c07,0x601c0000006,0x18060240601800,0x180b01c0001809,0xb0180001c00,0x2c000180002c06,0x18240180609000,0x1c0701c0601c07,0x18070180601c06,0x1806018060184e,0x60180601807,0x8c060180701800,0x60180601806,0x18020180201800,0x18230180701806,0x9c080180880002,0x2d0402c3302c02,0x240a0080b01806,0x9910080a02c09,0x2c0202c0b0240b,0x20080082402c0d,0x833018060cc02,0x807024100cc07,0x34020243300810,0x9050cc0d0cdd9,0x18050080202008,0x807008050180b,0x240b0080602c06,0x8060240d01809,0x2c0b0080202008,0x14020340d01c02,0x5c0f0240201c09,0xa00e0240202402,0x80d0340202402,0x802024020240d,0x8080200200809,0x1849410491bc49,0x18498040612406,0x1a0490184902406,0x2406048491c849,0x186f7fc4902406,0x411071bc061bc06,0x18091bc0601a02,0x4206f1a06f76868,0x24060440918c6f,0x30090306f02406,0x18060180601806,0x24091240601849,0x1809018091a1fd,0x18090380602409,0x240f0183c01868,0x18090180901817,0x186801a0302463,0x18090180901809,0x240f1a00901809]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_12 : List (List Nat) := [[w104,w132,w157,w200,w222,w232,w233],[w104,w132,w157,w200,w222,w232],[w104,w105,w132,w157,w200,w222,w236],[w7,w104,w129,w157,w200,w222,w236],[w104,w132,w157,w193,w200,w222,w236],[w7,w45,w104,w132,w157,w200,w222,w236],[w7,w45,w104,w132,w157,w200,w236],[w7,w45,w104,w132,w200,w222,w236],[w7,w104,w132,w157,w191,w200,w222,w236],[w7,w104,w132,w157,w191,w200,w236],[w7,w9,w104,w132,w157,w200,w236],[w7,w104,w132,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_12 : LevelN true n117_T 8 n117_d8_12 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 1024 6 [0xb0000b0000b,0xb0000600006,0x60000000000,0x2c0002c000000b,0x180b02c0002c00,0x18330cc0602c06,0xcc330000003433,0xcc0b018330cc06,0x2c0002c0017c0b,0x18064280b0cc0b,0xd02c0b01806,0x18060180b0180b,0x602c0b01806,0x18060240603400,0x2c000240601809,0x60240602c00,0x180b034000000d,0x2c3302d0b02c0e,0x2c0b02c0b02c2a,0x2c0d02d9302c09,0xcc0f02c0e02c24,0x24330a83302c0b,0xcc0d0cc5f03433,0x24330383303d0a,0x340b03c0b0240b,0x8000b03c0b03c0b,0x241703c090340d,0x380d03c098100e,0xc010140500c0d,0x2c030140500c01,0xc0b00c0b01403,0xc0d0000d00c00,0x1c0100c0b00c0b,0x1c030400104003,0x280b02c0301405,0x24030902401403,0x1c006500302424,0x1c030340002c03,0x38360380303c0f,0x40b0040503c03,0x900d004230042a,0x40f0900100001,0x2c0502c0500436,0x2c0502c0000005,0x90000002402c05,0x3d0e0d8368140f,0x1400000360000f,0x28000140009000,0x14050301001405,0x630140500005,0x34050002301405,0x140003c0501400,0x100000703c05,0x240000500005,36,0x14050000f0000f,0x40070400701405,0x40070000003407,0x14050400704007,0x14000140501405,0x14050140701405,0x34000002301c05,0x980f03c0f03c07,0x900001c0001c0f,0x18060150f04010,0x902308c0a00805,0x8c09009940080a,0x340d0919500809,0x14020200800824,0x40070080501806,0x8100080708c10,0x41db0340202410,0x2008009100400d,0x180b0180500802,0x18050080b00805,0x14060140201406,0x8020200800806,0x340d01c0201405,0x3c0201c0902c02,0x3c020380203802,0x240d0080d03402,0x8028180f08c02,0x20080080f00823,0x2c057e80701402,0xcc070140502c05,0x140501c0701405,0x18060180502406,0x70180503c06,0x1c0701c0702c00,0x24070240700000,0x3c0703c0701405,0x2c070000b00005,0x140701c0501c0b,0x1c0701c2a01c07,0x2c0502c0504007,0x2c000180501405,0x340602c0502c05,0x34060240901c06,0x7ec0b0140501807,0x14050140501405,0x14050140501405,0x18060140501805,0x180b0180601405,0x1807018070180b,0x180602c060140b,0x18060180602406,0x180501c0b02c07,0x180b02c0601406,0x18050180b02c06,0x18070400601406,0x18060180704006,0x18060180601806,0x18090180602406,0x7f00703407,0x4e01c0000000,0x34000340001c07,0xd0000702c00,0x1c070000001c0d,0x1c0701c0701c07,0x1c070140501407,0x70000701c07,0xb0000b,0xb0000b00000,0x1c0701c0701c07,0x1c0701c0700000,0x1c000000701c07,0x24270380981c0f,0x900d0000700007,0x13807138070900d,0x1c0701c0701c07,0x34090080901c0d,0x20080080601802,0x1c0002c0001c02,0x1c0701c070340d,0x1c077700701c07,0x140b0151201c07,0x180601c0725807,0x1c0701c0000007,0x18000340f01c0e,0x182708c0703400,0x258242580601c0d,0x1c9608d1325824,0x240901c0725823,0x24960240901809,0x1c062591401806,0x18062580744d13,0x18060920801896,0x9c270180602409,0x18960180625806,0x1d130180601c07,0x180601d1301806,0x180b0180602c06,0x18060180601806,0x18060340d01806,0x180608c0601806,0x340d0000001823,0xb0000d0000c,0x34fc0000000000,0x8c0d25c0d3f000,0x34000240d03400,0x18000340003406,0x3f0000000000000,0x18000340d0000d,0x340602c0002c0d,0x60002303406,0x25c003f00003406,0x24000180001800,0x25c000900001800,0x34fc0189701806,0x1806034fc01806,0x18060180601806,0x98060182301806,0x1560503c0f15406,0x1440f1541203c0f,0x1440f1540c0300f,0x3c0f1541118c0f,0x3c5503c0f03c55,0x3c0903c5503c0f,0x3c0f0245503009,0x1c8090246881823,0x24091550f14451,0x1c80f03c0f03c55,0x1a0681c82302409,0x3c551445115472,0x4545103c0f03c51,0x1442a1a05102451,0x154091551614468,0x245503c0915409,0x24091a00f1540f,0x3c2603c0f81c09,0x1a02308c0f1a068,0x908c68]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_13 : List (List Nat) := [[w104,w114,w132,w157,w200,w222,w236],[w104,w132,w148,w157,w200,w222,w236],[w9,w45,w104,w132,w157,w200,w222,w236],[w45,w104,w132,w157,w198,w200,w222],[w104,w132,w157,w191,w200,w210,w222,w236],[w104,w132,w157,w200,w210,w222,w236],[w104,w132,w157,w191,w200,w217,w222,w236],[w104,w132,w157,w200,w217,w222,w236],[w21,w104,w132,w157,w191,w200,w222,w236],[w21,w104,w132,w157,w200,w222,w236],[w9,w104,w132,w157,w191,w222,w236],[w104,w106,w132,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_13 : LevelN true n117_T 8 n117_d8_13 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 1024 6 [0x4030040701c03,0x2c0b02c0302c03,0xc0b00c0b02c03,0xc0000c0700197,0x40302c0302c07,0xc0b0041000c07,0x2c0b00c0502c07,0xc0b02c0500c0b,0x19600c0b02c09,0xc0a0000d00c07,0x2c0e00c0b02c05,0x1c0101c0f00c0b,0x1c0101c0101c01,0x1d1800400005dd,0x2c0b02c0101c01,0x2c070000001c0b,0x1c0b02c0b,0x4640e0260946407,0x1c0001c0001c09,0x240a0080702c33,0x2d960080a02c09,0x2c090080b01806,0x80702db501c02,0xcc070080202008,0x1c100080701c10,0x1c330083301806,0x1c0701dde01c02,0x802020080091a,0x180b0080b01805,0x140201c0700805,0x1c070340203409,0x38020240203c02,0x180b0180202402,0x24060240702c02,0x8080200201809,0x1c070080901c02,0x8090080202402,0x18060080802002,0x180b0182401823,0x1c060183301c06,0x18060180601807,0x18060180701806,0x18240000001806,0x8000000701807,0x8c070180201806,0x1c070080802002,0x18060000600006,0x24060180601c06,0x48490240682449,0x24060304402406,0x18090240618c44,0x18090186301809,0x1809018090180f,0x3c091100901809,0x1849110491bc44,0x18498280612406,0x6dc440184902406,0x1bc060184411049,0x1a0b1111c1bc06,0x77c44018441bc06,0x18064704411044,0x18490180601806,0x24060244412406,0x240e01a0702409,0x24061100683006,0x8070180611006,0x8070080309007,0x1c0701c0200802,0x1c0701c0101c01,0x83a0d01c0701c07,0x1c0608c0608c07,0x282401c0000208,0x9c070d80701c07,0x380240202402,0x1c0709c1201c00,0x8080200201c07,0xc2400c0100c01,0x482400c1209164,0x1c030480309003,0xc0000c0700007,0x1c030d8030d807,0x1c0101c0101c01,0xc1000c0700401,0x5e001c1000407,0x1c0101d1d00400,0x83c120e03804801,0x8400500c0b00c05,0x478070000001c0b,0xc120491e0d836,0x1c0a0900d00c09,0xd8120480700000,0xc070003804836,0xd80700c0a0000d,0xc0e0d80e00c0f,0x180001c0001c0f,0x900602e0d0197a,0x1c0701a1101806,0x180601c0601c06,0x180701c4e01807,0x1c020180601c02,0x1c060080200802,0x18060180601807,0x180601c0601406,0x18020180201806,0x18060180601c06,0x1c060180701c06,0x22120080601823,0x2c070082702006,0x180b0180b01c0b,0x180b02c0602c0b,0x280602c060280b,0x1c0b02c0702c0b,0x18070180b02c06,0x18070cc0602c06,0x2c060440b01c07,0x300b0400b01c06,0xcc0701c0778407,0x2406018070cc06,0x1c0602c0601806,0x2c0601c0b01c07,0x1806018070180b,0x180b0180901806,0x1809018050180b,0x24060180901807,0x180c01c0b01c06,0x1c060140b02c0b,0x2c0605c0f02c06,0x2c060a00e02c06,0x18240180703806,0x18070180701823,0x80b0180600802,0x1c070180201806,0x80608c0701806,0x18230180202008,0x1c07018061f20e,0x14020180701c06,0x80201c0201806,0x18060180701c06,0x18060180701806,0x18060180701806,0x16130180501406,0x18050140a01805,0x18070180501410,0x2c060140601405,0x140508c0601406,0x1c060140502c06,0x140603c0601406,0x1c100400703c06,0x14050196501805,0x6f8070180902406,0x180f03c0601c7c,0x40060140601805,0x1c070a80701807,0x18070400604007,0x8c060180601406,0x1c060140601405,0x24060180601806,0x180603c0601c06,0x180703c0601823,0x1c020000200002,0x180201c070084e,0x30070340201802,0x8020080703400,0x900001c0001c02,0x1c000080001800,0x8000000000002,0x180601c0202000,0x1c0201c0700807,0x80701c0000007,0x18060080202008,0x34000000701c02,0x1c020200800806,0x8020080201c07,0x34030080800002,0x9003004030040d,0xc240900309003,0x34030001200c24,0xd8030d80303400,0x41000c0700403,0xc050900700c10,0x900500c0b0900b,0xc0a0900900c24,0xd00c0700007,0xc0f0d80700c0d,0x35c0f00c0e0d80e,0x168011680135c01,0x4000042403401,0x48010d80135c24,0x90121685a,0x91200d83648024,0xd812048c700000,0xd8000905a04836,0]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_14 : List (List Nat) := [[w9,w104,w128,w157,w200,w222,w236],[w9,w104,w132,w157,w159,w200,w222,w236],[w104,w132,w157,w159,w200,w222,w236],[w9,w104,w132,w153,w157,w200,w222,w236],[w104,w132,w153,w157,w200,w222,w236],[w104,w132,w157,w198,w200,w211,w222],[w16,w104,w157,w198,w200,w222],[w104,w132,w157,w198,w200,w218,w222],[w19,w104,w132,w157,w198,w200,w222],[w104,w132,w157,w198,w200,w222,w235],[w25,w104,w132,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_14 : LevelN true n117_T 8 n117_d8_14 :=
  levelStep_fast (nl := 241) (nx := n117_x7) (hintWords 1024 6 [0x34020900002802,0x300d0340d02800,0x34028500603402,0x701c020a806,0x9c02034020340d,0x70980203402,0x6000240000d,0x82400002,0x8080000200000,0x34020340601807,0x340700807,0x8080200203407,0x7f8070080601802,0x20020180d00000,0x340001c0200808,0x8110080731c07,0x20000080209802,0x180b0182401802,0x3406018330cc06,0x18020340600a14,0x1805018060180b,0x18060180d01806,0x18000900000006,0x344e0180601c00,0x1802008020080d,0x8020340001800,0x1c060080601802,0x180d0000600023,0x18060080802002,0x2c0b0180603406,0x180b0180b02c0b,0x2c060280b02c0b,0x2c0602c0b02806,0x2c0b02c0b0180b,0x180b0180b02c06,0x2c0601c0b02c06,0xcc060400b01c06,0xcc337883301833,0x18330cc060cc33,0x18090180b02c06,0x180b02c0b01806,0x18060340b02c0b,0x180b018060180e,0x18050180b01809,0x2c060140b02c07,0x1c060300d02c0b,0x380602c0603c06,0x24060340602c06,0x18090180602406,0x90060180e03406,0x40100180609006,0x18060a80d01806,0x806014060080b,0x34060180603406,0x240180601806,0x18070000000006,0x8020340d13806,0x1c060080601802,0x180d0000600023,0x8020080802002,0x80d0000600006,0x180d0180601802,0x14100401004006,0x140a01a1501805,0x140659c0601405,0x90060240901805,0x3c0f018240340d,0x18100180501406,0x18060140501407,0x40060401001805,0x1810040100402a,0x14050180604010,0x140602c0601406,0x34060140508c06,0x140601c0601405,0x3c060140603c06,0x8c060180601406,0x18050140d01805,0x3c060180601406,0x3c060240603406,0x34060182301806,0x18c04418040180f,0x3c120116904804,0x10630100f05c04,0x18c04340630100f,0x480403c0f01063,0x3c634180f04804,0x18c6318d0618c04,0x340d04180485863,0x18c0c4186301106,0x4186318c0c01063,0x3c0f0112341863,0x18c0f18cd003c04,0x3c0918c0f011e8,0x3e0103c090100f,0x18c0418c633420a,0x18c0418c1701063,0x18c093406301063,0x18cd018c0901063,0x106318e17010d0,0x18c1118c6318e18,0x300f18c1103c11,0x18cd0340630300c,0x8641118c1104463,0x18c0f03c815a80f,0x3401105c0f18e16,0x7308170c81044d0,0x3e1a03c0f05c0f,0x7a41103c113400f,0x5cd082c0f8080f,0x5c0f86c6303c11,0x124d0044d004463,0x2406124631246f,0x1240f0180f12406,0x124061240901806,0x12409018090180f,0x1bdcd125c41240f,0x3c6f0186f01806,0x246f0180603c0f,0x18090180f1bc06,0x1bc6318c0f1bc09,0x3c09019291bc63,0x24060240602406,0x24490180612406,0x180902409019ea,0x180903c0601809,0x3c0603c060240f,0x30490240602406,0x24060a04902406,0x3c090240602406,0x240603c0902406,0x3c558700603c55,0x300603c5504806,0x3c0618c0603c55,0x3c06024090180f,0x24060300903c06,0x3c550a06303c06,0x8780603c5587406,0x185518c5114463,0x3c0603c550196b,0x24060186303c0f,0x738847148401809,0x3c061540601855,0x8680f18c0f03c51,0x18c060245101806,0x192b1446314463,0x3c09018090180f,0x180603c0603c06,0x15406155eb18c0f,0x3c0618c0f01806,0x240618c0f0180f,0x18c681a07202406,0x18c0f03c725b40f,0x18c723407203c72,0x48721c8681a072,0x87c7218c6818c68,0x18c0f1a0631a00f,0x86c6318c6318c68,0x1a068340684b068,0x1a12d1a0681a063,0x1a00c1a01118c63,0x3c0c18c0c1a063,0x18cd003c0f03c0f,0x1a06803dec18c0f,0x1a0091a00f03e0c,0x98263400918c0f,0xf00f1a01703c0f,0x18c6318c630f063,0x18c63340631a068,0x24d018c6802468,0xf0631100f03c68,0x110120f06311220,0x1100c1101118c63,0x110631100c03063,0x3c09110090f00f,0x18c4418c630f00f,0x18c3c024440243c,0x13c4f1100f03c44,0x3c0f4b96e03c44,0x18c1703c6318c63,0xf03c11063340d0,0x1104f1104f11044,0x1104f18c4418c4f,0x110631104f1104f,0x3c1703d2f11044,0x18cd003c0f18c0f,0x3c3c111ed18c0f,0x3c4409c2709c44,0x1101703c0f18c3c,0x4418c3c0f063]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8 : List (List Nat) := (((n117_d8_0 ++ (n117_d8_1 ++ n117_d8_2)) ++ ((n117_d8_3 ++ n117_d8_4) ++ (n117_d8_5 ++ n117_d8_6))) ++ (((n117_d8_7 ++ n117_d8_8) ++ (n117_d8_9 ++ n117_d8_10)) ++ ((n117_d8_11 ++ n117_d8_12) ++ (n117_d8_13 ++ n117_d8_14))))
theorem n117_l8 : LevelN true n117_T 8 n117_d8 := (LevelN_append (LevelN_append (LevelN_append n117_l8_0 (LevelN_append n117_l8_1 n117_l8_2)) (LevelN_append (LevelN_append n117_l8_3 n117_l8_4) (LevelN_append n117_l8_5 n117_l8_6))) (LevelN_append (LevelN_append (LevelN_append n117_l8_7 n117_l8_8) (LevelN_append n117_l8_9 n117_l8_10)) (LevelN_append (LevelN_append n117_l8_11 n117_l8_12) (LevelN_append n117_l8_13 n117_l8_14))))
def n117_x8 := toC16 n117_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len8 : 179 = n117_d8.length := by decide +kernel
def n117_d9_0 : List (List Nat) := [[w95,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w183,w200,w222,w236],[w34,w104,w132,w157,w200,w222,w236],[w75,w104,w132,w157,w200,w222,w236],[w100,w104,w132,w157,w200,w222,w236],[w81,w104,w132,w157,w200,w222,w236],[w103,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w200,w222,w230,w236],[w5,w104,w132,w157,w200,w222,w236],[w83,w104,w132,w157,w200,w222,w236],[w104,w127,w157,w200,w222,w236],[w104,w132,w146,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_0 : LevelN true n117_T 9 n117_d9_0 :=
  levelStep_fast (nl := 179) (nx := n117_x8) (hintWords 512 7 [0x30141102848240a,0x502405088281805,0x8c18050608c2405,0x480b30120480a12,0x14500f0b8166224,0x28140a0505c1e12,0x480a12054c8240b,0x2824120508c240a,0x3c142b050901424,0x28200a028281605,0xc8200a084cc1410,0x14160508028200a,0x2c0a0b0282c0a0b,0x3c4624120481605,0x901e0f090ac4612,0x2c260b1982c1e2b,0x2e680b0902e6412,0x2c240b0482e6814,0x3817389b82e6d35,0xcc660b058ccb80b,0x44160c05cea7211,0x2466130c04c1833,0x4c661319cec2633,0x48240b198386613,0x4f01612048481609,0x2c1c0b0702e7a0b,0x2c18090602e7c09,0x512874205d06813f,0x2e8e17a303a8a0b,0x5c1628141701c28,0x26945c04d241348,0x1701c0e2e024b80e,0x30141105048240a,0x4c240b08828180a,0x24180a06024240a,0x48154b120481412,0x28500e0b82a9824,0x28140a0505c1c12,0xa4240b0902c240a,0x534480a09028120a,0x48140e05090240a,0x28660a19828160a,0x21c660a19d381433,0x24160919828660a,0x2c1c0b1202e9e0b,0x48122404848160e,0x391009090381212,0x440a139a02c480e,0x14220b06014180b,0x14180ba80142412,0x54c175202d44160c,0x2c2e05aa82ea805,0x401617058a00a28,0x2e680b09014540b,0x481623ab02c5212,0xac175905d601757,0xa80a0b058141e0b,0xa8215a150404610,0x14202a0803c2810,0x2c0a0b09014240b,0x56c1605058141605,0xac475d0788eb823,0x281e2b1583c1e99,0x28180a08828180c,0x48161205044140c,0x580240b0902abf5e,0x90240a090482561,0x5c1563120481562,0x282e12090285012,0x28161205028140a,0x30140c09032ac0b,0x481564120282412,0x2c1412050481424,0x28180a06028180a,0x3014aa060284965,0x598160c05848180a,0x2d5a0b5682c480b,0x302412060904812,0x915a24568302412,0x30181108830180c,0x4aa01208844180c,0x482412094fc2412,0x5a024120959c2412,0x4824120b8482412,0x44180c0885c2428,0x4aae12090482412,0x481812060301812,0x4824120904ad212,0x301811060442412,0x44196a08830180c,0x48181106045680c,0x5badb6cb5848180c,0x4818125c2e170b8,0x30241206048240c,0x48240a5c2e170b8,0x1c18070601c2207,0x480f6f058480e11,0x1c18120901ee00b,0x1c2c1203848240c,0x5c4e12038a04e17,0x28160a038281407,0x48481205048140b,0x9c1412038481571,0x1c9c070581c240a,0x1c0f72039380e4e,0x489c072701d7607,0x1c480b0382c240b,0x9048070589c16bc,0x482427138482407,0x341a241381c4e07,0x5629a249b4d44815,0x92d2121204ac824,0x92e62409036e212,0x557a2413092e616,0x34240d0a8342a0d,0x342a0d06836e80d,0x441a0c06b0aea11,0x981a150c054180d,0x36f1770904aec0d,0x36840dbddeaf20d,0x2f44c265edf6f954,0x37017f090341b7e,0x6057a0c095a01a0c,0x48240d092f44c26,0x342e26068981a26,0x481417068a04c28,0x601812050441412,0x29841109028180a,0x60c1612056081612,0x48180a06048240a,0x982e0a0a8481a12,0x484c12050a05012,0x28140a0502b0817,0x48140b0902a6e0b,0x34240a090481412,0x284c0ac28484812,0x34140d0502c1412,0x34140dc30281a0a,0x2c240d0503414be,0x354160d05e1c1612,0x481a0d0902c4c0b,0x982412130982412,0x1c2b73120344c0d,0x440e0c038300e11,0x928a07c4092a407,0x300e0c1259c0f89,0x5c0e120901f1424,0x1c2e271401c5027,0x56449381201c9c4e,0x902407090902424,0x9c4e24c28484973,0x1380e4e039380ed6,0x1c0e07c581c9c07,0x4b184e039380e16,0x3580e241201f1a12,0x1c482403b584e27,0x1c24d61389f1cd6,0x47218f0889c0e27,0x442365ad53a7733,0xa0bf8bc35d2e56a,0x472411c8844be28,0x4430180c0442211,0x6502211c997c225f,0xa0505fcc65f2d95,0x66cbe11cd047325f,0xa0505f088a05011,0x480a1108040225f,0x16a005090273809,0x481209090141209,0xac560fc604aec12,0x44200c080440a0f,0x300a10080141805,0x442193088401210,0x1420110803c3210,0x6780a1ace824180c,0x174209d00173e09,0x5c1228028a01217,0x674120c028315c09,0x141205048141205,0x2b81e09570255c09,0xac560f04b945609,15]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9_1 : List (List Nat) := [[w40,w104,w132,w157,w200,w222,w236],[w104,w132,w152,w157,w200,w222,w236],[w104,w132,w157,w200,w222,w233,w236],[w7,w104,w132,w157,w200,w222,w236],[w45,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w191,w200,w222,w236],[w9,w104,w132,w157,w200,w222,w236],[w104,w132,w157,w198,w200,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_1 : LevelN true n117_T 9 n117_d9_1 :=
  levelStep_fast (nl := 179) (nx := n117_x8) (hintWords 512 7 [0x2e7e0bd102c240b,0x30160c198441612,0x674120c0602c2233,0x69417a411e8c1619,0x2c500e0b82f4c23,0x4416330585c1c28,0x2c120b0582c160b,0x38178d05ddc1612,0x30660b058cdd00b,0x446794088cc1233,0x24660e198443433,0x8c18ae04830179d,0x2c1c0b0702c460b,0x3a15ce804ab812ae,0x3a1d0097403813a7,0x1c201003ba01c0e,0x6b357aad4ea02405,0x4f00b5202ebb5a12,0x1ed62311d980b4f,0x3c4e270781f0f78,0x1422070601c2205,0x400e05038400a0c,0x1c0e07ca81c2007,0x6bc0a10038400e1b,0x300a0c11e780a1d,0x5c0a1ed881f6023,0x142e0f14014500f,0x1769b3d908c0a23,0x3c0a0f02ec40faf,0x3c0fb7db08f6a07,0x9c0e0f8009c4fb8,0x2c380b1982c1e07,0x5b016090582c160b,0x2c240b1202c1a0b,0x3817b9058481742,0x70660b058ce060b,0x346796068cc1233,0x2d85ba088cc3833,0x60380c19844160c,0x24160919838661c,0x2f760dda6cf640b,0x38160ede07817bc,0x6f81209068377a0b,0x40c1809d282c180b,0x741a098183813bf,0x7001c0d070344dbb,0xa2060e1402f8217,0x70848120285c1628,0x40220509092a805,0x70c200c02860181d,0x6800a1bd78158411,0x378823060141823,0x14500f0b81439bb,0xa820101205c1e28,0x904624028927a05,0x981e2406834496d,0xa80a10080141e24,0x342197068404610,0x1420260803c3a10,0x6ec1baf0288c0a23,0x3c0a0f02f1f8dc5,0x3c47ca0683793c8,0x341e0f8b8984dcb,0x1f980b0901c1a26,0x300e11038481745,0x73780b0881c1807,0x241807060274607,0x382e070dec40fcd,0xcc0e17070a00e28,0x2c160b0582c0e0b,0x1c177903db81609,0x1c16078d82c1c0b,0x6600e33038cc0e33,0x1c66070f01c0e07,0x6c40e0b0482c1233,0x2c1dc7e3717780b,0x46c0fce0481c160e,0x380e098d83813cf,0x480e4e2701c4e07,0x747a01203d6c2548,0x301812b381c2412,0x9c2407095f80e12,0x1c9c072701e3e27,0x300e11038300e11,0x1f32072701c9c07,0x1380e4e0387c0e07,0x1fabd4e9f4b3c07,0x6d40eae060315da3,0x9c4f1f03f2791bd,0x301807107595d1f,0x9c50071409c2e07,0x1facae570301817,0x323e2713aba3e0c,0x90240d1381c4e07,0x441a12125a01bd7,0x34180d0c030400d,0x76bb3a006b0823d8,0x7facaeee76f4a0d,0xa04c1706830180d,0x341a240b898500d,0x30495c125244811,0x90480d068902424,0x34220d08c844826,0x37340d068301a0c,0x344c0d088801a0d,0x376fb65703018ae,0x4844c2690f3b940d,0x31d8ec706037acae,0x981921130995d21,0x44180c088344c0d,0x4bba17ae84a9412,0x6042412060302417,0x441811060471c12,0x30180cef044420c,0x30220ccd844180c,0x315c17f077c2e21,0x72f7fb8d3ab818ae,0x5fc217110a051cf,0xc570315de2]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9 : List (List Nat) := (n117_d9_0 ++ n117_d9_1)
theorem n117_l9 : LevelN true n117_T 9 n117_d9 := (LevelN_append n117_l9_0 n117_l9_1)
def n117_x9 := toC16 n117_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len9 : 20 = n117_d9.length := by decide +kernel
def n117_d10_0 : List (List Nat) := [[w104,w132,w157,w200,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l10_0 : LevelN true n117_T 10 n117_d10_0 :=
  levelStep_fast (nl := 20) (nx := n117_x9) (hintWords 512 7 [0x4ca63300c0603018,0x4de6d35572ba6933,0x605028140a27338,0x6030180c0603018,0x6030180c0627418,0x4f15cae9d8603018,0xa05028a04fe7d3d,0x50c50aea12ba8228,0xa05028140a05028,40]) n117_cfg n117_l9 n117_len9 rfl (by decide +kernel)
def n117_d10 : List (List Nat) := n117_d10_0
theorem n117_l10 : LevelN true n117_T 10 n117_d10 := n117_l10_0
def n117_x10 := toC16 n117_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len10 : 1 = n117_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_L : LowN true n117_R n117_T 11 :=
  lowSearch n117_B n117_l10 (by decide +kernel)


def raw : Nat := 18032137339437798751
def wit : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [14, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n117_T) (V := 13) (p0 := 0) (p1 := 5) (p2 := 21) (p3 := 23)
    (by decide +kernel) (by decide +kernel) n117_B n117_L h hlt

end PEqualNP.Outside.V_meta_127904__k13

theorem PEqualNP.Outside.V_meta_127904__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18032137339437798751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18032137339437798751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127904__k13.upper, PEqualNP.Outside.V_meta_127904__k13.lower⟩
