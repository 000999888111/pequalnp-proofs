import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130103__k13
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xffff000000000000,0xff000000ff0000,0xffccffccffccffcc,0xf0f0000000000000,0xff000000ff000000,0x3300330033003300,0x3333000033330000,0x33000000330000,0xffcc000000000000,0xffffcccccccccccc,0xffccffcc00000000,0xffccffccffcc,0x5544554455445544,0xccffccccccffcccc,0xf0f000000000000,0xfcfcfcfcfcfcfcfc],[0xeeeeeeeeeeeeeeee,0xaa88aa88aa88aa88,0xff33ff00ff33ff00,0x3333000000000000,0x5454545454545454,0xf000f000f000f00,0xff00ff00ff00,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xffcccccccccccccc,0xaaaa0000aaaa0000,0x5500550055005500,0xff00000000000000,0xffffff00ff00ff00],[0xffaaffaaffaaffaa,0xf0f00000f0f00000,0x3030303030303030,0xf3f0f3f0f3f0f3f0,0x330000ffff0000,0xffaaaaaaaaaaaaaa,0xcfcccfcccfcccfcc,0xf0a0f0a0f0a0f0a0,0x300030003000300,0xf3f00000f3f0000,0xccccffccffccffcc,0xf000f000f000f000,0xfff0f0f0fff0f0f0,0xf0c0000000000000,0xcccccccccccc,0xfff00000fff00000],[0xabaaabaaabaaabaa,0xffccffff00000000,0x4444444444444444,0xffccccccffcccccc,0xf3f0000ffff0000,0xbbbbaaaaaaaaaaaa,0xcc00cc00cc00cc,0xf0cffccffccffcc,0xcccc000000000000,0xaabbaaaaaabbaaaa,0xf0c0f0c000000000,0xffffaaaaaaaaaaaa,0xee00ee00ee00ee00,0xf0f000f000f000f0,0xcc00cc00cc00cc00,0xf000f000f000f0],[0xc0c0c0c0c0c0c0c,0xf0f00000f0f0000,0xf0f0c0c0c0c0c0c0,0x5555550055005500,0xfcfc0000fcfc0000,0xcc00cccccc00cccc,0xff00ffccffccffcc,0xaaff0000aaff0000,0xff000000000000,0xf3f000000000000,0xff33ff00ff00ff00,0x5555000000000000,0xfcfcfc00fcfcfc,0xfc00fc00fc00fc00,0xf0f0003000300030,0xc0ccccccccccccc],[0xff0cffccffccffcc,0xeeeeeeeeeeee,0xeeaaeeaaeeaaeeaa,0xfff0ff00fff0ff00,0x5544444455444444,0x5444544454445444,0xcccccc00cccccc,0xc0f0c0f0c0f0c0f0,0x3300000033000000,0xffcceecceecceecc,0xffccff00ff00ff00,0xaaaaeeeeeeeeeeee,0xcc00ff00ff00ff00,0xf0c0f0f0f0c0f0f0,0xffcccccc00000000,0xa0a0a0a0a0a0a0a0],[0xffa0ffa0ffa0ffa0,0xeeee0000eeee0000,0xccff0000ccff0000,0xf0f0f000f0f0f0,0x3f003f003f003f00,0xf0f0a0a0a0a0a0a0,0xcc000000cc0000,0xffccff0000000000,0xf5f00000f5f0000,0xcc00ff00cc00ff00,0x1111000011110000,0xecececececececec,0xc0c0c0c0c0c0c0c0,0xbbbb0000bbbb0000,0xf0fff0f0f0fff0f0,0xfffff0f0fffff0f0],[0xfc000000fc000000,0xfcff0000fcff0000,0xf00ff00ff00ff00,0xf0c0f0c0f0c0f0c,0xfcfccccccccccccc,0xf0f0f000f000f000,0xf0f0f0f000000000,0xcccccccccccccc,0xa8a8a8a8a8a8a8a8,0x2222222222222222,0x3000300030003000,0x3330333033303330,0xfff00000fff0,0xff000000ff00,0xf0000000f0000,0xeafaeafaeafaeafa],[0xffccccccffcccc,0xf0c000000000000,0x4444554455445544,0xddddcccccccccccc,0xff00330033003300,0x3232323232323232,0xfafafafafafafafa,0xccfcccfcccfcccfc,0xfcccfcccfcccfccc,0x5555000055550000,0xaafafafaaafafafa,0xccfcfcfcccfcfcfc,0xf0000000f000000,0xf0000000f0000000,0xcf00cf00cf00cf00,0xeeaaeeeeeeaaeeee],[0xff00aa00aa00aa00,0x3333330033003300,0xf5f000000000000,0x3333ff00ff33ff00,0xf0f0f0f00000000,0xff330000ff330000,0xff44ff44ff44ff44,0xaaa0aaa0aaa0aaa0,0xf0f0f000f0f0f00,0xafaaaaaaafaaaaaa,0xcfcccccccfcccccc,0x300ff000300ff00,0xc0ccc0ccc0ccc0cc,0x330033003300,0xf0f0fffcfffcfffc,0xaa88aaaaaa88aaaa],[0xffff00ff00ff00,0xccccff00ff00ff00,0xf0f0fff0fff0fff0,0xfff0ff00ff00ff00,0xaabb0000aabb0000,0xffffffccffffffcc,0x2233000022330000,0xeeffcccceeffcccc,0xff0000ffff0000,0xee00ee00ee00ee,0xf0cffcc0f0cffcc,0xf0c00000f0c00000,0xaaffaaaaaaffaaaa,0xffccff00ffccff00,0xa0a0a0a0a0a0a0a,0x8888888888888888],[0xbbaabbaabbaabbaa,0x4c4c4c4c4c4c4c4c,0xaaaaaa00aaaaaa00,0xccc0ccc0ccc0ccc0,0xf0f0fff0f0f0fff0,0xf0f00000f0f0,0xfcccccccfccccccc,0x3c3c3c3c3c3c3c3c,0x3f3f00003f3f0000,0xeaeaeaeaeaeaeaea,0x33ffccffffffcc,0xf0f30000ffff0000,0xccffccffccffcc,0xee00ff00ee00ff00,0xffff00ffffff00,0xaaaaaa00aa00aa00],[0xffff444444444444,0xf0c0f0c00000000,0x11ff000011ff0000,0x8888aaaaaaaaaaaa,0xff33000000000000,0xffff550055005500,0xaaaaaaaaaaaaaa,0xbb00bb00bb00bb00,0xee00eeeeee00eeee,0xeeee000000000000,0x5544550055445500,0xbbbbaaaabbbbaaaa,0x33cc33cc33cc33cc,0xffaa0000ffaa0000,0xffeeffeeffeeffee,0x5050505050505050],[0xff00ff00ff00ff0,0xaafaaafaaafaaafa,0xfc00fc00fc00fc,0xffc0ffc0ffc0ffc0,0xff22ff22ff22ff22,0x555f0000555f0000,0x5550fff05550fff0,0xf000f0f0f000f0f0,0xff0fff00ff0fff00,0xff00f000ff00f0,0xf0ff0000f0ff0000,0xffcc0000ffcc,0xf0c0c0c0f0c0c0c,0xfccc0000fccc0000,0xc000c000c000c00,0xf300f300f300f300],[0x3f0000003f000000,0xf3000000330000,0xf0c0ffccffccffcc,0xffffccffffffcc,0xf0fcccccccccccc,0xf0f0cccccccccccc,0x33ccccccffcccc,0xf0f3000000330000,0xf0f0c0c0c0c0c0c,0xf0f3f0f0f0f3f0f0,0xf0c0c0c000000000,0xff000000330000,0xf0cffcc00000000,0xcc33ff00cc33ff00,0x3333222222222222,0x7733550077335500],[0xf0c0f0f00000f0f0,0xccffcc00ccffcc,0xaa00ff00ff00ff00,0xbbbb000000000000,0xffffcc00cc00cc00,0xff00ff0000000000,0x33ff000033ff0000,0xcccc0000ffff0000,0xddccddccddccddcc,0x55000000550000,0x2a2a2a2a2a2a2a2a,0xb0b0b0b0b0b0b0b0,0x3222322232223222,0xfaaafaaafaaafaaa,0xfa00fa00fa00fa,0xaaa00000aaa00000],[0xf0f0ff00f0f0ff00,0xf0000000f00000,0xffff0000ffff00,0xf0ff0f00f0ff0f0,0xff00fff0ff00fff0,0xf0f0f000f0f0f000,0x3333303033333030,0xffffccccffffcccc,0xcccc0000cccc0000,0x33f0f3f033f0f3f0,0x5444444454444444,0xff000300ff000300,0xff00ab00ff00ab00,0xfbf0fbf0fbf0fbf0,0xefccefccefccefcc,0x1414141414141414],[0x30fc30fc30fc30fc,0xf0fcfcfcf0fcfcfc,0xff0c0c0cff0c0c0c,0xfffcfcfcfffcfcfc,0xab00ab00ab00ab00,0x1010101010101010,0x3f0f00003f0f0000,0x5454000054540000,0xfcf00000fcf00000,0xfcf0fcf0fcf0fcf0,0xeecceecceecc,0xf3f000000330000,0xf3fffccffffffcc,0xff88aa88aa88aa88,0xf0f0ffccffccffcc,0xcffccccccffcccc],[0xffff000000330000,0x33000033330000,0x33ff00ff33ff00,0x3333cccccccccccc,0x8888aa88aa88aa88,0xcfccffccffccffcc,0xeeccffccffccffcc,0xeeeeee00ee00ee00,0xfffcffccffccffcc,0xffccaa88aa88aa88,0xf0ff000000ff0000,0xff00cccccc00cccc,0x5544550055005500,0xf3f00003f3f0000,0xf3f3000033330000,0xffccff00ffffff00],[0xbbaaaaaaaaaaaaaa,0xffbbaaaaaaaaaaaa,0xcccc00cc00cc00cc,0xffaaffaaffaa,0xbb000000bb0000,0xff00aa00aa00aa,0x3300ff00ff00ff00,0x33ff000000000000,0x33ff000000ff0000,0xf0a0f0f0f0a0f0f0,0xf0f0303030303030,0xffff00cc00cc00cc,0xff55ff00ff00ff00,0xffff330033003300,0xffffffccffccffcc,0xf0c0c0c00000000],[0xf0c0f000f0c0f00,0xf0c0f0f00000000,0x3300000000000000,0x33ff330033ff3300,0xf0c0f0f000000000,0xccffcccccccccccc,0x44ff000044ff0000,0x44ff444444ff4444,0xaa88aa00aa88aa00,0xeeffeeeeeeffeeee,0xffeeff0000000000,0xeeff0000eeff0000,0xf0c0c0c0f0c0c0c0,0xf0c0f000f0c0f000,0xf0e0f0e0f0e0f0e0,0xffbbff00ffbbff00],[0xffeeffeeaaaaaaaa,0xee000000ee0000,0x1100110011001100,0x3322332233223322,0xaaeeaaeeaaeeaaee,0xffeeff00ffeeff00,0xffeeffee00000000,0xf2f2f2f2f2f2f2f2,0xcffccffccffccffc,0x3332333233323332,0xa0aaa0aaa0aaa0aa,0xccdcccdcccdcccdc,0xecfcecfcecfcecfc,0x30003000300030,0xaa0aaa0aaa0aaa0a,0xa0f0a0f0a0f0a0f0],[0xfffafffafffafffa,0xaaaaa000aaaaa,0xdc00dc00dc00dc,0xfa00f000fa00f0,0x202aaaa0202aaaa,0x5454fcfc5454fcfc,0xa8a80000a8a80000,0xb0b03030b0b03030,0xff44ffccff44ffcc,0xf4f4fcfcf4f4fcfc,0xff20ff20ff20ff20,0xffa00000ffa00000,0xffa2ffa2ffa2ffa2,0xffe0ffe0ffe0ffe0,0xe2e2e2e2e2e2e2e2,0xecec0000ecec0000],[0x2020202020202020,0x4444cccc4444cccc,0x5050f0f05050f0f0,0xa2a2a2a2a2a2a2a2,0xeeeecccceeeecccc,0xfafaf0f0fafaf0f0,0xafaf0000afaf0000,0xc8c8c8c8c8c8c8c8,0xd0d0d0d0d0d0d0d0,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0,0xfafa0000fafa0000,0xf4f4f4f4f4f4f4f4,0x555fff00555fff00,0xf00ff0f0f00ff0f0,0xc00cccc0c00cccc],[0xf00fff00f00fff0,0xf0fff000f0fff000,0xff00f0f0ff00f0f0,0xf00ff000f00ff00,0xf0f0c0c0f0f0c0c,0xfff00000fff0000,0xaaaaa0a0aaaaa0a0,0xccccc0c0ccccc0c0,0xcfcf0000cfcf0000,0xf0f000f0f0f000f0,0xf0f0c0c0f0f0c0c0,0xff0f0000ff0f0000,0xffff00f0ffff00f0,0xffff0f00ffff0f00,0xffff3030ffff3030,0xffff3300ffff3300],[0xfffff000fffff000,0xfffffff0fffffff0,0xccccffccccccffcc,0xfcfcccccfcfccccc,0x3f0f3f003f0f3f0,0x5044444450444444,0x544400005444,0xfccc0000fccc,0xfcfc0000fcfc,0x54545400545454,0xfcccfcc0fcccfcc,0x3000330030003300,0x3300030033000300,0x5054545450545454,0x5400000054000000,0x5444000054440000],[0x54ff000054ff0000,0xab00ff00ab00ff00,0x5455000054550000,0x5504040455040404,0x5554545455545454,0xc3ccc3ccc3ccc3cc,0xc3f0c3f0c3f0c3f0,0xf0ccccccf0cccccc,0xfffafafafffafafa,0xffff0300ffff0300,0xffffabaaffffabaa,0xffffeafaffffeafa,0x3f3300003f330000,0x30f0f0f030f0f0f0,0x5400540054005400,0xc0ccccccc0cccccc],[0xcc0c0c0ccc0c0c0c,0xffc0c0c0ffc0c0c0,0xfcf0f0f0fcf0f0f0,0xeeaaaaaaeeaaaaaa,0xccc0ccc0ccc0ccc,0x30f030f030f030f0,0xcc000000cc000000,0xf0f3000000000000,0xf033f000f033f000,0xffccffffffcc,0xfffffccffffffcc,0xf0fff00ffffff00,0xf0fffccffffffcc,0xf3fff00ffffff00,0x3333330033333300,0xf0f30000f0f30000],[0x33000011330000,0xffff000033330000,0x55550055005500,0xccff00ffccff00,0xff33cccccc00cccc,0xf0c5f4c5f4c5f4c,0xf1f00005f5f0000,0xf000ff00f000ff00,0xf3f0c0cffffcccc,0xf5f00005f5f0000,0x3f33ff00ff33ff00,0xf0c0ffcc00000000,0xf0f0c0c0c0f0c0c0,0xf0c00000ffcc0000,0xf0f000f000c000f0,0xf0f30000f3f30000],[0xbbbb110011001100,0xf0a0aaaaaaaaaaaa,0xff00ff33ff00,0xffeeffeeffee,0xf0f3f0f0fffff0f0,0x55ff000000ff0000,0xff0000ccff0000,0x313000003130000,0xf0a0a0a0a0a0a0a,0xf0affaaffaaffaa,0xf0c0c0c0c0c0c0c,0xf0c0f0000000000,0xf0f0f000f000f00,0xf3f0f3f00000000,0xf3fffff00000000,0x3333000000330000],[0x3333110011001100,0x5550550055005500,0x5555110011001100,0xaaaa0000aaff0000,0x5555554455445544,0xcc33cccccc33cccc,0xccccffeeffeeffee,0xffffccccccffcccc,0xee00eeeeeeeeeeee,0xf0c0f00000000000,0xfffff0c0ffff0000,0xf0c0ffff00000000,0xf0e0f0e0a0a0a0a0,0xf300330033003300,0xffeeaaaaaaaaaaaa,0xffee0000aaaa0000],[0xffee000000000000,0xffeecccc00000000,0xf0f3003300000000,0xddcccccccccccccc,0xf0c0c0c0c0c0c0c0,0xaabbaaaaaaaaaaaa,0xaeaeeeeeeeeeeeee,0xf0a0a0a0a0a0a0a0,0xffaaeeaaeeaaeeaa,0x550055005500,0x33000000000000,0x55000000000000,0xff000000ffff0000,0xff00cc00cc00cc,0x1111000000000000,0x3300330000000000],[0x5500000000000000,0x5544554400000000,0x5555444444444444,0xaaaaffaaffaaffaa,0xaaccaaccaaccaacc,0xaaee0000aaee0000,0xaaff000000000000,0xaaffaaaaaaaaaaaa,0xccff000000000000,0xeeeeaaaaaaaaaaaa,0xfafaaaaaaaaaaaaa,0xff00cc00cc00cc00,0xffaa000000000000,0xffee0000ffee0000,0xffeeccccffeecccc,0xffffeeeeeeeeeeee],[0xffffffaaffaaffaa,0x3300ff003300ff00,0x5500000055000000,0xeeeeaaaaeeeeaaaa,0xffaaaaaaffaaaaaa]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 10 8 [0x428d3e8719e5712,0x59f62c781c0815e5,0x6b1aab8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
def n1_x2 := toC16 n1_d2
set_option maxHeartbeats 0 in
theorem n1_len2 : 8 = n1_d2.length := by decide +kernel
def n1_d3_0 := decStates n1_I wBank 10 7 [0x3c78443c791e570f,0x21878203c5f1e5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 8) (nx := n1_x2) (decHints n1_P 10 [0x7806504321]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
def n1_x3 := toC16 n1_d3
set_option maxHeartbeats 0 in
theorem n1_len3 : 7 = n1_d3.length := by decide +kernel
def n1_d4_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 7) (nx := n1_x3) (decHints n1_P 12 [0x7531b6120b4a90]) n1_cfg n1_l3 n1_len3 rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x1e1e1e1e1e1e1e1e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10]
def n3_QM : List Nat := [1,0x20,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x2e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,0x20]
def n4_QM : List Nat := [1,2,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x2e2e2e2e2e2e2e2e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20]
def n5_QM : List Nat := [1,0x10,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d2_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

def n6_T : Nat := 0x6e6e6e6e6e6e6e6e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x20,0x40]
def n6_QM : List Nat := [1,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x1e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x20,0x80]
def n7_QM : List Nat := [1,2,0x10,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 := lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0xbcbcbcbcbcbcbcbc
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x10,0x20,0x80]
def n8_QM : List Nat := [1,2,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 7 5 3 8 0x1249 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := decStates n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 2 [0x1e0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x18001800180018
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x10]
def n9_QM : List Nat := [1,2,4,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 16383 2 14 16384 0x4001 0xfffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d5_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0xcfe0]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 := lowSearch n9_B n9_l5 (by decide +kernel)

def n10_T : Nat := 0x28a028a028a028a
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,0x80,0x200]
def n10_QM : List Nat := [1,4,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x2ee02ee02ee02ee
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200]
def n11_QM : List Nat := [1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x3ec03ec03ec03ec
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n12_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n12_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n0_B n0_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200]
def n12_QM : List Nat := [1,2,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0,1,3,2]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d5_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 15 [0x7e011131132e13e0,0x1e2]) n12_cfg (LevelN_nil true n12_T 4) rfl rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 := lowSearch n12_B n12_l5 (by decide +kernel)

def n13_T : Nat := 0x18b818b818b818b8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n13_B n1_B n1_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x1000]
def n13_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0xafe0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n15_T : Nat := 0x1efe1efe1efe1efe
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n15_B n3_B n3_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000]
def n15_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x4e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x2acc2acc2acc2acc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n16_B n4_B n4_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000]
def n16_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0x5e0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x8bf08bf08bf08bf0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x1111111111111111,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n17_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n17_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n17_B n7_B n7_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def n17_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0,2,3,1,4,6,7,5]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := decStates n17_I wBank 10 3 [0x2b1f01474151f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 4 [0x21e14]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 3 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 3) (nx := n17_x4) (decHints n17_P 13 [0x722656e136e032e0]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n19_T : Nat := 0xa8aca8aca8aca8ac
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,0x20,0x80,0x800,0x2000,0x8000]
def n19_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0xaafcaafcaafcaafc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n20_B n7_B n7_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 1 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 := lowSearch n20_B n20_l3 (by decide +kernel)

def n23_T : Nat := 0xacf0acf0acf0acf0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n23_B n8_B n8_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x10,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x5e0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0xbcdcbcdcbcdcbcdc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[1,3,0],true),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5500550055005500,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n24_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n24_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n24_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n24_B n0_B n0_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(3,0,1)]),(1,[(3,0,1),(1,2,3)]),(1,[(0,0,1)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(0,1,3)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,4,6,7,10,11,12,13,15],[0,1,5,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,0x10,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n24_QM : List Nat := [1,2,0x20,0x100,0x200,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 10 10 63 10 6 64 0x41041041041041 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0,2,3,1,10,12,4,7,6,8,9,5,11,13,15,14]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 10 6 [0x2e2c0052e0f80527,0x782e080784e08064,0xb01e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 13 [0x20e0baaa2120002]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxHeartbeats 0 in
theorem n24_len4 : 6 = n24_d4.length := by decide +kernel
def n24_d5_0 := decStates n24_I wBank 10 4 [0x7c3e1f0c87c051f,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 6) (nx := n24_x4) (decHints n24_P 94 [0x63361100223b21b0,0x5161114216214,0x270005021127337,0x8338111282202027,0x905050001841e14,0x11214b22b9339002,0x292]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxHeartbeats 0 in
theorem n24_len5 : 4 = n24_d5.length := by decide +kernel
def n24_d6_0 := decStates n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 := levelStep_fast (nl := 4) (nx := n24_x5) (decHints n24_P 22 [0x20103303301b02b0,0x3e341151e3]) n24_cfg n24_l5 n24_len5 rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 := lowSearch n24_B n24_l6 (by decide +kernel)

def n25_T : Nat := 0xbcfcbcfcbcfcbcfc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n8_B n8_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n25_QM : List Nat := [1,2,0x100,0x200,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := decStates n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0xae0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0xeacaeacaeacaeaca
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,4,0x10,0x20,0x100,0x400,0x1000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 := lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0xeefaeefaeefaeefa
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n27_QM : List Nat := [1,4,0x100,0x1000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xeff8eff8eff8eff8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n28_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0],[0,2],[2]],[3,4,5,6,7,8,9,10,11,13,14,15],[0,1,2,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 2 2 15 12 4 16 0x111111111111 0xffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[1,0,2,8,14,6,5,39,7,18,66,20,4,15,12,3],[9,19,22,16,28,10,13,38,76,11,21,29,30,64,65,80],[23,43,116,45,40,81,37,74,59,31,49,34,27,33,61,112],[77,26,41,55,73,17,111,60,42,71,47,87,58,100,57]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d2_0 := decStates n28_I wBank 10 2 [0x5d582105cfc21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxHeartbeats 0 in
theorem n28_len2 : 2 = n28_d2.length := by decide +kernel
def n28_d3_0 := decStates n28_I wBank 10 21 [0x230983f292143f29,0x2e68119a02e159a0,0x7008223105c7a230,0x2527e0e9a2111502,0x995a2c564741721,0x460b84e460b85646,0x14871d56c74173f4,0x60e90c439482e439,0x87344b15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 2) (nx := n28_x2) (decHints n28_P 4 [0x224b6]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxHeartbeats 0 in
theorem n28_len3 : 21 = n28_d3.length := by decide +kernel
def n28_d4_0 := decStates n28_I wBank 10 29 [0xfcac150fc9d5d1f,0x561f95abc1f97044,0x7cac170fc9c3f1f0,0x67f0f90e1f9690c1,0x4222d05c222b1e87,0x4310a5a010445a07,0x1f57c7c7b1f21474,0x460b8564e158f9a2,0x7c231f09c7c170ac,0x404eb00f82e3e7e8,0x21c74170]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 := levelStep_fast (nl := 21) (nx := n28_x3) (decHints n28_P 68 [0x10db75b1a8c690cb,0xb20b0146b9c19074,0x30ac0138876b1db7,0xc9b8b6401fb72eb1,0xb148bab12b051b8b,0xa6b1c0b02bcc0c3]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxHeartbeats 0 in
theorem n28_len4 : 29 = n28_d4.length := by decide +kernel
def n28_d5_0 := decStates n28_I wBank 10 5 [0x7c2b1f0887c3f1f,0x2e3e43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 := levelStep_fast (nl := 29) (nx := n28_x4) (decHints n28_P 117 [0xfcab1006ecdc0b70,0xd5b1d3fb5110d21c,0x141e03d4b351bcb2,0x14100015d24d3b11,0xd17d06d01bbb12b1,0x5c4c7b3c2c853b18,0x9d06c06c2e02c5,0x5b7c00ad8b010101,0xed0cdd7ccdeb9bbd,0xf10fbb00ffd09b0,0xca35c4c7b9130f12,0x38a3]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxHeartbeats 0 in
theorem n28_len5 : 5 = n28_d5.length := by decide +kernel
def n28_d6_0 := decStates n28_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 := levelStep_fast (nl := 5) (nx := n28_x5) (decHints n28_P 24 [0xb1bb00b030601001,0x3b251b912b14b1a]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 := lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x18a8b80018a8b8
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,5,21)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0x3030303030303030,3,[4,3,0],true),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0],true),(0x3333333333333333,4,[2,0,3,4],false),(0xffff0000ffff,4,[0,2,1,3],false),(0xf000f000f000f0,3,[4,1,0],true),(0xff000000ff0000,5,[0,1,2],false),(0xaa00aa00aa00aa,3,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n29_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 16) n29_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n29_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 16) n29_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n29_B n5_B n5_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,1,2)]),(6,[]),(1,[(3,1,2)]),(1,[(0,0,2),(1,1,4)]),(7,[]),(1,[(2,1,2)]),(1,[(1,1,2)]),(8,[(1,1,2)]),(8,[]),(1,[(1,1,2),(0,0,4)]),(1,[(0,1,2)]),(0,[(0,1,2)]),(8,[(0,1,2)]),(1,[(0,1,2),(2,0,4)]),(0,[(0,0,2)]),(9,[]),(1,[(2,0,2)]),(1,[(0,0,2)]),(8,[(0,0,2)]),(1,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(1,1,4)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(8,[(2,0,1)]),(0,[(0,0,1)]),(1,[(0,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[3,4,5,7,11,13,15,19,20],[0,1,2,6,8,9,10,12,14,16,17,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x2000,0x8000,0x80000,0x100000]
def n29_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 33 33 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[2,5,1,0,4,7,3,14,10,9,20,38,35,36,39,41],[40,44,45,28,33,53,37,21,59,48,52,50,61,58,27,46],[43,51,34,42,55,60,29,54,47,49,56,15,57,24,6,8],[31,63,81,12,13,19,26,25,30,18,22,11,68,75,79,65],[76,66,69,64,32,71,80,77,23,62,16,17,78,70,72,67],[73,74]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d3_0 := decStates n29_I wBank 10 1 [0x302c246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
def n29_d4_0 := decStates n29_I wBank 10 29 [0x24530716323ac437,0x564178386911c5f3,0x1a300445334c792a,0x22f180b12a838589,0x1c1e09c3c2cc4e59,0x6080f05c1ac782e0,0x473501c23ace0e12,0x4238c00e11d68070,0xe13569070966983,0x71816b23ad4371ac,0x1800f29ada375b06,0x2caa35ade4d5b87a,0xc03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 1) (nx := n29_x3) (decHints n29_P 1 [0x9b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxHeartbeats 0 in
theorem n29_len4 : 29 = n29_d4.length := by decide +kernel
def n29_d5_0 := decStates n29_I wBank 10 49 [0x385713cd21b9fc37,0x410100ba0e0804f0,0x79278443c975701f,0x3c95c6c1e4ba0e0,0x4f17c222d9f43f35,0x45c49e428f41c088,0x279623d17cb12e83,0x615e4f0507c0e2e4,0x1805f2b8382f93c1,0x78d62f9740f17cb6,0x9e3c0f8781fae63,0x384f5d01c278d80e,0x5761781e0e13d750,0x3f5dc7a368bcfb1d,0x58fd7a1faf23f5e0,0x882f5ec5e308bc6,0x6e300dc961b9a837,0x2e8d63d5f076698,0x782]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 29) (nx := n29_x4) (decHints n29_P 136 [0x3cc9db9d2b41b1e0,0x63b0ad30bdb7eb0,0x11bd4b97ecdcfb1e,0x1c70c5bab1e0cd5b,0xc13c1c11b02c134b,0xc67b0d6b64c2593f,0x57c776c8468440d5,0x2161e0222b706b8c,0x254631d99b31e042,0xc161e0ddebbb52e,0xd6c0b12d9c3b2c2d,0xc9ab67b00041161e,0x94c3c3c9a]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 49 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 10 13 [0x7e3c8fc401f95c3f,0x71f99e3f0c87e110,0x1b07e0e0bc5f1f95,0xf1f90c3f0407e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 49) (nx := n29_x5) (decHints n29_P 397 [0x52253483001461a4,0xd0018464fd1b4004,0x1bb5225318341111,0xb001118411100f2b,0x8b20f8b8c310f440,0xbc5b10015225338b,0x1446000b8b8b3b4b,0x66b3b6522533d631,0x64d3d641414d7b,0x340f60030f40010,0x5022205330050fcb,0x160006100060f,0x220530cb3a01070f,0xbc10041e0680f502,0x5225315d3614100,0x415d6190ffb66011,0xc1eb0bb0fa0ffc14,0x2533aac0facc300e,0xb9cd0fab04406652,0xe0f5dc51c5222aa6,0xab05b0fb75750c5,0xe77b2b6dac1e701b,0x11f0fac4b105c015,0x25331111f01f1361,0x7d0bc3e010114152,0xf503cb0304021fbb,0x1f013e0405220231,0xcb00330044c06004,0x67d5220251f5039b,0x6d6c4040db42c49c,0x8d8411684641418d,0x261f5437c8443344,0x5224]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
def n29_x6 := toC16 n29_d6
set_option maxHeartbeats 0 in
theorem n29_len6 : 13 = n29_d6.length := by decide +kernel
def n29_d7_0 := decStates n29_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_0 : LevelN true n29_T 7 n29_d7_0 := levelStep_fast (nl := 13) (nx := n29_x6) (decHints n29_P 28 [0xb9b6b5bbb1b5c3b,0xb7c7b8c1e24b21e3,0x1e31e21e31e21e32]) n29_cfg n29_l6 n29_len6 rfl (by decide +kernel)
def n29_d7 : List (List Nat) := n29_d7_0
theorem n29_l7 : LevelN true n29_T 7 n29_d7 := n29_l7_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 8 := lowSearch n29_B n29_l7 (by decide +kernel)

def n30_T : Nat := 0x3ecefec03ecefec
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 16) n30_B n12_B n12_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,12,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n30_QM : List Nat := [1,2,0x10,0x1000,0x10000,0x20000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d6_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x1efe0]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 := lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0x8bf0f3f08bf0f3f0
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,26,27),(1,8,10),(2,0,4),(3,0,8),(4,11,27)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n31_B n24_B n24_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[4,5,6,7,8,9,12,13,14,15,20,21,22,23,24,25,27,31],[0,1,2,3,10,11,16,17,18,19,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def n31_QM : List Nat := [1,2,4,8,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x4000000,0x10000000,0x20000000,0x40000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d7_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x20fe0]) n31_cfg (LevelN_nil true n31_T 6) rfl rfl (by decide +kernel)
def n31_d7 : List (List Nat) := n31_d7_0
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := n31_l7_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 := lowSearch n31_B n31_l7 (by decide +kernel)

def n33_T : Nat := 0xa8afffc0a8afffc0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x3333333333333333,6,[0,2,3,4],false),(0x55005500550055,4,[1,4,2],false),(0x5555555555555555,6,[1,3,2,4],false),(0x44004400440044,3,[2,4],false),(0x4444444444444444,4,[2,3,4],false),(0x101010101010101,3,[3,4],false),(0xffff0000ffff0000,4,[3,2,1,0],true),(0x3333000033330000,3,[3,2,0],true),(0xf000f000f000f0,3,[0,1,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x1111111111111111,4,[3,2,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0x202020202020202,3,[3,4],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n33_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 2) n33_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n0_B n0_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,2,3)]),(1,[(3,2,3)]),(4,[]),(5,[]),(6,[]),(0,[(1,2,3)]),(7,[]),(8,[]),(9,[]),(0,[(1,1,2),(0,3,4),(1,2,3)]),(10,[]),(11,[]),(0,[(3,2,3),(3,1,3)]),(0,[(3,2,3),(1,1,3)]),(0,[(1,2,3),(1,1,2)]),(12,[]),(13,[]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(2,3,4)]),(14,[]),(0,[(3,2,3),(1,0,4)]),(0,[(3,2,3),(1,1,4)]),(15,[]),(0,[(3,2,3),(2,0,4)]),(0,[(2,2,3)]),(0,[(1,1,2),(2,2,3)]),(0,[(2,2,3),(1,1,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(1,1,4),(1,2,3)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,1,3),(1,2,3)]),(0,[(3,1,3),(1,1,2),(1,2,3)]),(0,[(3,1,2),(1,2,3)]),(0,[(1,1,2),(3,0,4),(1,2,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(1,[(3,1,3)]),(0,[(3,1,3),(1,1,2)]),(0,[(3,1,3),(1,2,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(1,0,3),(3,1,4)]),(0,[(3,0,2)]),(0,[(3,0,2),(2,3,4)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,3,4)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,27,29,31],[0,1,2,3,4,5,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n33_QM : List Nat := [1,2,4,8,0x10,0x20,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 61 61 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[8,2,7,1,6,10,0,3,14,19,20,15,12,11,4,71],[5,13,18,26,61,73,63,62,64,66,68,21,65,67,69,72],[77,76,93,126,70,85,78,75,79,115,88,44,104,112,84,92],[74,82,114,109,23,117,80,86,90,91,103,105,108,113,122,42],[9,49,24,29,87,119,101,110,127,81,102,89,53,94,100,99],[107,106,118,111,83,125,121,120,123,124,43,137,39,116,37,34],[48,97,95,96,28,30,25,98,131,139,36,38,33,52,22,16],[27,17,47,35,45,56,58,40,51,32,46,60,41,31,141,140],[132,142,133,50,134,135,57,54,143,136,144,130,138,129,59,128],[55]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d3_0 := decStates n33_I wBank 10 1 [0x17afa46]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 0 []) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
def n33_d4_0 := decStates n33_I wBank 10 13 [0x14d6104b46a8f84e,0x5e6a938180bc7b3,0x3c9733030179fe66,0x198180bc1c330301,0x405e59994180bcb2,0x14c17400a6bf0ec1,0x298dc5314cb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 := levelStep_fast (nl := 1) (nx := n33_x3) (decHints n33_P 2 [0x49b]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxHeartbeats 0 in
theorem n33_len4 : 13 = n33_d4.length := by decide +kernel
def n33_d5_0 := decStates n33_I wBank 10 67 [0x3c7d2b82e108fa73,0x23e13c531f4ae1,0x1c971f0bc3d8f85d,0x383f1781805c7c3,0x5c531f8ae6b8fc5b,0x4b6068fc5d0607e2,0x27c408012b8dc80,0x4ae178024f1141c0,0x27514c012b9b000,0x4b60e1b25e0600d0,0x34bf975021b8426c,0x103104b60bb005b3,0x82096c17070413d,0x982f0300b882734,0x2e4c1ccb2260bc0e,0x42f1ecba818ec180,0x2e6b1781805c7b3a,0x65e05cd52f1ac3e0,0x173b05e4b9782f3f,0x5e1b81c2f0300b9,0x1c3b05e0e178d807,0x41805cb23b0300b8,0x300b966750bcb32e,0x212d83002042670,0x581096c6e084b65a,0x505398300b842730,0x306d15d001f8300b,0x4181b8ae0c302570,0x2f27b043f14c042b,0x61799c530bcae0c0,0x2f238301795c1805,0x2995c180b0ae0c0,0x3701a5d06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 13) (nx := n33_x4) (decHints n33_P 168 [0x4c00b0a6b044b0b,0x92766b89b17a428b,0x70f06bab00b0a9ca,0xb666b22b4ab9c02,0xa1402512b426ab0,0xa00b0f2f4b050cb1,0x14070bb03fbb08b2,0x9a6cb01110006611,0xdb671c0db69bdb2,0x2c80f2c0670ebeb,0x6b03c3c0808b90fb,0x241b4104ab14c2b4,0x6beb6ba023104b13,0xfb6b1c1b6b2cbb3c,0x6ba06b13f1b1b6b]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 67 = n33_d5.length := by decide +kernel
def n33_d6_0 := decStates n33_I wBank 10 84 [0x7c412d4b60096a5f,0x4be008fa57010b52,0x363f05c7d2b8423e,0x45f1f07e0b8f85f3,0x1404be3f0fc011f,0x62087e5b0043f2f8,0x5e104012f8301f97,0x12f88a009741c004,0x97c21004be6b80,0x7004be0b8025f1b8,0xc00257060012f8d,0x295cd91f81a00974,0x70412f306370601,0x582e2096c18104be,0x1303f61076378825,0x765d6147e0c1305f,0x45d4187a3d8f4171,0x1c2f02e4b9786f41,0xe1786f070bc0b8,0x182c8bc37b0c5e06,0x637b0e5d05cb32e8,0x20425f6207e310f,0x305c212d8301097c,0x62876c48ec6f084b,0x687e5a0fc18414be,0x7e0c008571b87e6,0x1a1f9b03f62c7e82,0x41f85e3f05c2f2f8,0x1f8300b97c531f85,0x3c7ec70fd8d1fb18,0x4531bb223f6407ec,0x121e9683b060172b,0x64c7a440f40d1eb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := levelStep_fast (nl := 67) (nx := n33_x5) (decHints n33_P 1699 [0x1e04dac000b13b1b,0xf112fa00050090f,0x1b2b454e16d5d15a,0x8d7d00b0a51111b,0xe10b41119b1bb2b4,0x180f1117b11b1002,0xcb1b9b1141b4480f,0x351e23772666571b,0xb252e21331050b0,0x1011a4440b222524,0x52c81c2b23feb0c0,0x1503223775666578,0xdb5583e510010511,0x89d4c6c5c5b413b0,0x2283778666874b3c,0x3ffb0c81b8883382,0xb1bbc5b481b4b3,0x1b041b1b801b00ab,0x1100110580001b00,0xa11b0501b57ba000,0x15c0800b101811b0,0x99cc22249766743f,0x1513b3e150fbb0f0,0x9d9d024498b8b91,0xb42b453fcc442b2b,0xf181000b3c0800b2,0xab9dd0f1bc5b40c0,0xb108507b0804ad08,0x3fa0f00bdb6c45b3,0x113b112b445b3b16,0x1e561e14bad2bdc1,0xcd0f0b345b244211,0x44dc470f1e4dc0b4,0x155188132237667,0x551be0f8873fbd10,0xf132f122f1ec17b1,0x79e0a0ffe1004432,0x1fbf0f1059229766,0x4b100500cd00a2e0,0x1441105fca083f7d,0x3fcd880011851188,0xbfc00800d800b0b9,0xd501e561e058581,0x50b1e45e2001b550,0x671e45e2a3fae200,0x110181b155322376,0x1551b882b42f01f0,0x766755ed42fdd04b,0x11aa6e11e03223,0x2424244300044411,0xb44404011f411f84,0xe281c87c421f0080,0xb00b0404011f0bf,0x404052f0bfe21e4,0x5252553001e40b05,0x5450b505052f58b2,0x62f16a111001b4,0x1110112429290910,0x18eb841f131f0180,0xa182f72f1717171e,0x1011242929091000,0xfb55fd11d01cd011,0x25292909aa0a0,0x2f515100bd151505,0x1101f05011d29299,0x929096a0a0115151,0x1b151505000252,0x50100f292965151,0x9090011515111dd,0x242e08b08b8b09,0x61f1b51f00804040,0x8b50909095082b8,0x1b551b0d50500025,0xb32223b3f2676700,0xb0b025b221220b25,0xa267671122311300,0x22144130032e2323,0x71f100c1c3f40004,0x18c2b4a010f081f1,0xa0a01110f052d1b,0x3d0110010b5e040,0x3e0a0a0559b2d008,0x100e0f54d5050005,0x10111e01e11e0aee,0xe2a01fe21e11e011,0x47e01e202e202201,0x520f818c2b4a01e,0x231e4a2f167671e1,0x5501e18558d3e123,0x1f32423d3f167670,0xe1ec188118080239,0xb0f6767b2f811ec5,0x8c0f1b8882323b2f,0x1111bad100111b51,0x51510f1a1f51e3f5,0x300a06767116d51,0xf010100020b2323,0x3a06767155155009,0x1b811b1000101232,0x23f3ff0f6767001b,0x105c1b8881518823,0x22232304f2676701,0xa1224431310b00b0,0xf108107c61f0c41f,0x60c6767c2f788530,0x188101023230cfd,0x1fd1fc1f0cb10b1f,0x867671711886ccbe,0x1242323834414f16,0xc1a1f1e1881f1e,0xa06a6767071e080,0x1f001012e023231e,0x17b18110cbcbb8c7,0x80505c1f180142ba,0x2323036a676707a0,0x1b5501010152e025,0x567671751001b151,0x225e180508523236,0x2020026a676727a2,0x1030300222320322,0x2656767275222414,0x3110b05010b23232,0x676717aa11122131,0x555e13e01023236a,0x2523235365676757,0x2e0aae05551b5855,0x19cbb8cb1f02fe0a,0x47b00f7b1d7b31f1,0xfc2d114421f51f4,0xce1fd1f30fed020f,0xf01fe14b008c04b2,0x8d1e11e41e11e4a2,0x19e224fee21e1855,0x21e10b550b1110b1,0x41e0b1e49e270fee,0x2e10111e2aee21e,0xe2a01fe21e15e21e,0x1e45e24e04003]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
def n33_x6 := toC16 n33_d6
set_option maxHeartbeats 0 in
theorem n33_len6 : 84 = n33_d6.length := by decide +kernel
def n33_d7_0 := decStates n33_I wBank 10 19 [0x7e1f8fc7d1f96a3f,0x21f8823f0547e008,0x707c030fc051f84,0x7c0f1f8423f0ac7e,0x63f05c7e010fc041,0x181f8de3f41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 := levelStep_fast (nl := 84) (nx := n33_x6) (decHints n33_P 1178 [0x2030770060660070,0x1000d1f011e03020,0xcb04fe0aee040f00,0x11616611719b55bb,0x33112134f2113177,0x22f01e144fa0f1e1,0x11e492fee150f2e1,0x551c111eb111e41e,0x71606071db3e11b,0x60f001113020203,0x10101e1f00054f00,0x3e0a01002e101101,0xe010100111e01001,0x3b63b71ab1cc15d2,0xb2464f2cd435b716,0x9cb1fe0f04c33bc5,0x41e150fac3d0dc4b,0x13b5c2e13b13b141,0x5b144145b45b3b3b,0xb91fbd1ab6d145b4,0x171db11ac3d116c9,0xf113121213171616,0xe1c1f11174f3e160,0x401114111e084fe,0x11fc118080102e14,0xb20b30706a6a701,0xa1f1b1840f7c8302,0xadd0a0a9e011b4b8,0xb000d000d0f1fa0,0x5d04d800b00b00b0,0x1bed1bcb007c8008,0x21e323796262796c,0x22294f2221222422,0x29292929321e381f,0xe325e32333a29229,0x262791e44e040022,0x302220b222323796,0xe3c0f222a4f22233,0x4f29229292929291,0x33322e3233322e3b,0x1e10b00b01110b11,0xb22232379626279,0x94e3122242220222,0x3c4f292292929292,0x4033323e323322e,0x6669e71e40b00b04,0xfd1292929292929,0xe15c100f1dd01d01,0x2131aae161716172,0x1e11e0213131d4f1,0xf111e4f3e10111e0,0x2e01e11e02e10162,0x2030aae06070607,0x100fe0203030f4f,0x1f11e015f05f0,0xd1e0ec2e07d00f1f,0x929291e3bd1c20f2,0x9292962627962727,0x23323323e38b2922,0x2124e04003e322e3,0x1e42202220222022,0x12f6e161716176e1,0xe41e1213121311e4,0x1b2d3e10125f1111,0xe130f113b2e11bbb,0x7929292929321e31,0x3335f29229627962,0xb4122e323326e32,0xb00b00b2e202410,0x22c2228c24141333,0xf72e101101101012,0xfd1660f6a716a7f0,0xb4140040060fa1a,0x243024310f300b10,0x100101404041fc2f,0x2f10004d8087d02e,0x845fd0f6deb1e2fd,0x9321e34b83cfb02f,0x955f292292929292,0xe323362627962727,0x50404023323e325,0x21f20b2e2ad2020b,0xa6e033342e2121e4,0x61f7040fa0a1d0a0,0xb2e0640f6a706a7,0x2538d300b0500b0,0x808031fb0f20b3,0x51b7cf1f87c800ec,0xf1b1502f511b91f5,0x17b17b1414100090,0x1f7150f7b1500f2e,0x42b650f67b716575,0x432b4542b144142b,0xc1cce2fd2f124352,0x2f5071fed5520ff,0xd1130f1172f82f05,0x111ac3b3dac3]) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
def n33_x7 := toC16 n33_d7
set_option maxHeartbeats 0 in
theorem n33_len7 : 19 = n33_d7.length := by decide +kernel
def n33_d8_0 := decStates n33_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l8_0 : LevelN true n33_T 8 n33_d8_0 := levelStep_fast (nl := 19) (nx := n33_x7) (decHints n33_P 29 [0xc32c3ab31e69cae6,0xbb6c4b3c35c3fb3c,0xcbdc5deb9bbc4c1c,0xdb]) n33_cfg n33_l7 n33_len7 rfl (by decide +kernel)
def n33_d8 : List (List Nat) := n33_d8_0
theorem n33_l8 : LevelN true n33_T 8 n33_d8 := n33_l8_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 9 := lowSearch n33_B n33_l8 (by decide +kernel)

def n36_T : Nat := 0xacccf0f0acccf0f0
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,28,29),(1,16,18),(2,0,4),(3,21,29),(4,2,18)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xcccccccccccccccc,5,[0,4,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0x5500550055005500,4,[1,2,4],false),(0x55005500550055,3,[1,2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,4,3],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n36_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 20) n36_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n36_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 10) n36_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n36_B n26_B n26_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[4,5,6,7,12,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,3,8,9,10,11,16,17,20,21,24,25,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def n36_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[3,1,0,2,4,6,5,7,8,9,10,11,12]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d5_0 := decStates n36_I wBank 10 5 [0x6e840f4891f19e3e,0x106e158]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 38 [0x555e011477e04711,0x651e0643e02200,0x333e0643e033]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
def n36_x5 := toC16 n36_d5
set_option maxHeartbeats 0 in
theorem n36_len5 : 5 = n36_d5.length := by decide +kernel
def n36_d6_0 := decStates n36_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := levelStep_fast (nl := 5) (nx := n36_x5) (decHints n36_P 26 [0x292e132e182e11e2,0x31e01e30b31e2a6e,0x1e31b]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6 : List (List Nat) := n36_d6_0
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := n36_l6_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 := lowSearch n36_B n36_l6 (by decide +kernel)

def n37_T : Nat := 0xeff8fbf8eff8fbf8
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,10,26)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0xffff0000ffff0000,7,[0,1,2,3],false),(0x5500550055005500,5,[2,4,1],true),(0xf0f00000f0f,3,[0,3,1],false),(0x3333000033330000,4,[0,2,3],false),(0x1111000011110000,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n37_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n0_B n0_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,2,3)]),(2,[(3,2,3),(1,1,4)]),(1,[(0,0,1)]),(2,[(1,2,3),(3,2,3)]),(3,[(1,0,1)]),(5,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(2,[(3,2,3),(1,1,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(2,[(1,1,2),(2,3,4)]),(1,[(3,1,2),(2,1,2)]),(3,[(2,0,2)]),(3,[(3,0,1)]),(2,[(1,2,3)]),(2,[(0,2,3)]),(2,[(0,2,3),(3,1,4)]),(6,[]),(3,[(3,0,1),(1,2,3)]),(3,[(2,0,1)]),(2,[(2,2,3)]),(2,[(3,1,3)]),(2,[(2,2,3),(1,1,4)]),(2,[(2,2,3),(1,0,4)]),(3,[(1,0,2),(3,1,3)]),(3,[(2,0,1),(1,2,3)]),(3,[(1,0,1),(0,0,1)]),(2,[(0,2,3),(1,2,3)]),(3,[(0,0,1)]),(3,[(1,0,2),(0,1,3)]),(1,[(0,0,2)]),(2,[(1,1,3),(3,1,3)]),(3,[(1,1,2)]),(1,[(0,1,2)]),(2,[(3,1,3),(1,1,2),(1,2,3)]),(2,[(3,1,3),(1,2,3)]),(3,[(2,1,2)]),(1,[(3,0,2)]),(1,[(1,0,2),(3,1,4)]),(2,[(1,1,2),(3,3,4)]),(2,[(3,1,3),(3,2,3)]),(2,[(0,2,3),(1,1,4)]),(2,[(3,1,3),(1,1,2)]),(3,[(0,0,2)]),(3,[(0,0,2),(2,1,3)]),(2,[(3,1,3),(1,2,4)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(2,[(3,1,2)]),(0,[(1,0,1),(3,0,1)]),(2,[(3,1,2),(1,1,2)]),(2,[(1,1,2)]),(0,[(1,0,1),(0,3,4)]),(2,[(1,1,2),(3,0,4)]),(2,[(1,1,2),(0,3,4)]),(1,[(0,1,2),(2,0,4)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,26,27,29,30,31],[0,1,2,10,16,17,18,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n37_QM : List Nat := [1,2,4,0x400,0x10000,0x20000,0x40000,0x10000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 62 62 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[10,4,1,3,23,2,14,11,0,15,35,12,27,6,39,38],[18,53,30,33,58,59,81,82,84,57,79,16,5,62,69,67],[83,76,85,70,78,112,103,66,74,68,20,80,64,65,77,26],[88,90,73,28,63,86,71,75,89,93,92,95,107,110,111,116],[19,52,72,17,113,96,124,146,157,91,9,97,101,106,121,122],[119,109,100,25,54,115,123,143,158,162,159,160,172,173,87,118],[22,125,94,104,140,126,155,108,120,133,138,141,102,49,29,98],[156,142,152,168,169,114,174,127,117,99,131,136,145,31,135,105],[55,165,166,167,153,170,163,154,129,130,134,139,147,144,137,150],[176,24,161,132,171,148,175,211,205,21,209,42,51,191,192,202],[36,37,7,128,8,32,149,151,164,43,188,46,185,183,56,179],[189,48,216,219,180,34,186,193,60,207,204,40,45,13,44,41],[50,187,212,182,208,181,213,199,214,200,201,215,184,210,178,61],[203,217,218,206,196,190,194,195,47,197,198,177]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d2_0 := decStates n37_I wBank 10 1 [0x58130a860]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 1) rfl rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxHeartbeats 0 in
theorem n37_len2 : 1 = n37_d2.length := by decide +kernel
def n37_d3_0 := decStates n37_I wBank 10 25 [0x804650861309845,0x16c029842c150153,0x20080791402a002c,0x1fc05400664c80a6,0x60100f424c20201e,0x1548c162144a6545,0x1828624305523216,0x3200886828620102,0x4438143200813028,0x1190c04098543200,0x63080811934611c0,0x4642c30230581984,0x2046181890c0c0,0x23264c40204c1819,0x20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 := levelStep_fast (nl := 1) (nx := n37_x2) (decHints n37_P 2 [0xe2c]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxHeartbeats 0 in
theorem n37_len3 : 25 = n37_d3.length := by decide +kernel
def n37_d4_0 := decStates n37_I wBank 10 115 [0x385565c9c2ab2c4e,0x9a0a3324e0c1982,0x380409856329162b,0x8140c663228562,0xcd40201e028c681,0x102618cc6020283,0x382a2611c281308e,0x3c05130ca028984,0x20984e01005130ca,0x502833116261341,0x1850631c02823808,0x3285802050630102,0x40c0283300813050,0x26936470509b2700,0x5230ca0204c20194,0x4618c542309c1980,0x5330aa0a9580408c,0x415015330080a02,0xa9982c0cc15318,0xe0200a6e194040c,0x65c2dd0f2e008cd1,0x4a020463d18c0f43,0x23088c602134cd9,0x16ce19414440b802,0x5080202802998042,0x5005330080782802,0xcc0415005420082,0x298c0403c5701502,0x328e00291c2c2340,0x426805328084580a,0x299404444053280,0x20216c029940f1c0,0x4014ca890080299,0x2810b033014ca898,0x1e02a040403c2301,0x84500a660b0040,0x6405330081800a66,0x1e0041fc05330084,0x60088491c0f1fc05,0x3c14190e80a16e5,0x233a4e03c142e0d8,0x1559f27028cf1380,0x71ba2a938044289c,0x1114050ccd00284,0x70ae0a169a10509c,0x168710509c380284,0x50d4868285a08c14,0x17026050b8160080,0xc9c183444e43814,0x3484e0b05427008d,0x4c6369876d28f404,0x81191a630b0040,0x464b1342329b4e2f,0x4960201e1198c440,0x4c650b0b6258e211,0x660204c650100f0,0x100f228d4d41144e,0xae181689c0c0b80,0x38710c09c220604e,0xb4d50604e6a4302,0x324e098302e04618,0x47f2d3563f938332,7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 25) (nx := n37_x3) (decHints n37_P 102 [0x9d133f8d4cb70f7d,0xc6c38d42c2cacc3c,0xf7cfb80fdb5fb4d,0xd48c4c0cbdb7c2b8,0x7c1dbb1d9c6c50da,0x8b08fec343dc8d2b,0xf332d3a30d8dfb2d,0x3cecec4caddbcc33,0xd3d6ccddc4cd3dbd,0xbdcfbfb8c8b9dbb1,0x1bb9c2c6c2dbdfbf,0x4c8c7cdb5ccbcc]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 115 = n37_d4.length := by decide +kernel
def n37_d5_0 := decStates n37_I wBank 10 158 [0x1015158ce318ac4f,0xa2b194581589a0,0x54633191a2b13c04,0x1ac0401463338080,0x781e2613c0403c63,0x50671305e020984,0x7008028506701015,0x16c9c0a0ba0a0505,0x209e268505715c28,0x13c0403c28338881,0x20b602050471c428,0x505e098282e8461,0x3c9b278884d93c30,0x80a9bc6726c5e0,0x1415100ea131bc5d,0x806501015100ce0,0xba470805d01005,0x13c040148c3384c2,0x19380282a750cc8c,0x1415398ae0282a7,0x29d426014153a846,0x278c80a95c0f0141,0x2978b80549ed602a,0x338084e02a670501,0x737c152b8081302a,0x279100a95c4d054a,0x70100f054ce2202a,0x198080a99c710549,0x54bc160080a98c,0x21b84f2e4152f06,0x7051153e0288a978,0x3d16c040147a3381,0x22f008028446708c,0x5b03c14088f80a04,0x2e808d692c23088,0x2979160149e07a2,0x53381e0a00a7c050,0xf15c053c8082b80,0x4680a67238052b8,0x52b8081180a6701,0x60299c440149e268,0x5338e20293c0403,0x42c0100533866020,0x8029b40f134053a,0x4ca0201e029940f1,0x3c23014f21980802,0xfe0297830014bc0,0x40472dc7a0796e5d,0x4e0178c87013c643,0x2a078c85d0106423,0x65c135161781e321,0x2b154bc0a35c5e03,0x7370aa3e220552f0,0x5e051172701e0a22,0x78d80a1f114050,0x2b050bc0787c0a1f,0x6220286e134142f0,0xf050dc220284e03,0x2a138040509c020,0x2f26866020a86e01,0x1f1b40f15cb6023,0xb27808d81340f11,0x4d13c042388e021,0x2c234960204c4701,0x6021be4701111278,0x4f13470278081191,0x41349e380bc0f1c0,0x279ba2f220dd2788,0x40bd194609e0216c,0x13c71178e20793d1,0x445e898084f44804,0x1e1196c2c0cc9ed,0x300403cd6023644b,0x1e471740422c9a1,0x380f098ba021344d,0x7c078605e0108a2,0x85c938042649c18,0x25c011b3270fe3e0,0xf2e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := levelStep_fast (nl := 115) (nx := n37_x4) (decHints n37_P 870 [0xc2b43f10ccec4d7b,0x1001144000110104,0xf66f00a1f3356f01,0xc70f3e176f118b53,0x3c090f3b1f1b86f3,0x3c18c1bd064f8c4d,0x28d7d7b6c19c7b0a,0xf7b51fb7b7b3d115,0xcd7b7b111e7b5518,0xdb12b93a0fdc7b7b,0xc0f3cbac1b0b3b0f,0x73f74f0d63f4c1f,0x83fbb8d0f194f84f,0x2f1fe1fbb7bd1fa,0xb502fa93f7dbb0d6,0x5550c9cb0bdb67cb,0xf880f12f3c5c66bb,0x2b80f822fcb02fd0,0xc93fa4f12f22f8db,0xaa1aaa32fada0517,0x333b05d72073f77a,0x52f05d1099042f70,0xb3fdde0f0a3f362f,0xf111320dd6d53f0,0xd188db128f0bed4c,0xf1dc1ed372e1f11f,0x5cc4f00f72f350b4,0x11100f1f0f22196f,0xf8b22b1a0f74f22f,0x94f11f7746438f01,0x41101bc6bc77211f,0x2fc1f00082f2e014,0x23a2f910f3621f9,0xc0820fc3f20f048f,0x11f30f0d3f8bb2f0,0xd1fac8d0f0231fcb,0xdac021f372f1fac1,0xc2f3520ac102fc,0xf051fd2f41f5fc5c,0xf31f40faa40f630,0x6610f336366222,0xf3d6c51f40f8c41f,0x1f334b34b4b22066,0x1f0001f51fddd2f6,0xa2fc3fb0f84f12f3,0x1e3f401d4f4171f,0x111000144000140,0xe211000100014405,0x101101014450501,0x158f010040e4f444,0x3f4440101401e100,0xf9d04f8fd4e2f00f,0x44a49b466fd62cf4,0xf615f49ba405fe2f,0xd4f71ff2f35f4625,0x4a403f82f3f3fe4f,0xc03f10f3ad03f4ab,0x1f6f2f62de2f0d69,0x4b44b64ed6bd14f2,0xf4b6d45fc2f4b444,0x4444b461f34b472,0x4a192f55f001e11e,0xf24fcc100111e04,0x21e170b15b1b27b9,0xb52f2a3f65f11552,0x4cb4f5de1fdb71e5,0x5f1a6f70fc4f0022,0x8b1196f130fa6f17,0x2b27ba1f1085f38b,0xbcf1f1e955792299,0x54dfce0fb2fcb722,0xba7b40f03fabb32f,0xf5a0c11a11acaaab,0xf30ca1aaa504fa32,0xaa50c2a75fd3f34,0xcaaa5063fa0ca1e,0x1fc6f352042fb6f3,0x505111e044527b5,0x8c1f0100fd2f145f,0xe11e044f1fd1fd0f,0x4f05c141f114f001,0x144f24ffb1124f12,0x3f65f165f18d8d1e,0x1f2b8c0f0e2b1111,0xf81fec1164f1d6fe,0x83f6833f33f1e1b1,0x3f150f66a5f95f1d,0x1050f4e162f50f1b,0x155f001144000100,0x100123f1e1b5f11,0x71f444001e1441e,0x101004]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 158 = n37_d5.length := by decide +kernel
def n37_d6_0 := decStates n37_I wBank 10 63 [0x7c0418c9e020ac4f,0xbe028505f054282,0x2a6f17c281f81e14,0x422100ba0a8805f0,0x1e158805f014402e,0x4f0adb42f808201,0x152b8440a97c0423,0xa97c6c054be028,0x2b054ae1302a5f27,0x60202a4703c152f8,0x1117c7a1f80a3d17,0x7088be470445f014,0x78445d010222781,0x297c041609eda8fc,0x14be1180a5f15c0,0x780a5d010052381e,0x1702f1906e320fc0,0x584f0507c078285e,0x4571f81e36174041,0x7e0787c5d011b627,0x60211a4f0987e470,0x3f03c2b2f9101597,0x703c4d2f8463f37c,0x13d191f9103f1347,0x100f278882f03c44,0x580213c330109e0,0x1723e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 158) (nx := n37_x5) (decHints n37_P 1533 [0x54b01068f0003043,0x1044045502220,0xf2ccc2de6f0001d1,0x1178f81f13009de6,0xa8f01198f88f1033,0x1f554d22215fc111,0xc81f2c113c181f18,0x3f04d4d4c81f4e1e,0xd6cdba3f2b20f93d,0x3f1bf2f0b3b6f0b7,0x5fc5f6b8fdc3d5c0,0xcfb79ccd6c8f02d,0xbdb8866d8f67c80d,0xbb5550c0c79c95c0,0xe7cb0c76667e8f0c,0x1f27220dd06d61f1,0x73f10fde0f000f6,0x80f400072f100441,0x202070333b00180f,0x9e0f990991e01199,0x3093910700ed0,0x6f902220010f8f07,0xd90001010009909f,0x9f50f1310700fd9e,0x1129f19f1033110,0xfe5f50f111fc139f,0x3e1a0f50f101f150,0x31000bc1213b2b2b,0x7f07f22043f11f03,0x3111e3f71f122330,0xc2342f0be0f13f1e,0xbbc26c00b144f2bb,0xf0db6d10f43f82f2,0xf1e322822c2f1211,0x327200c5f1122130,0xf2bac220f13f21f,0xcb7d17fc2fdd1e39,0xe3152b51c122210f,0x119da1f11fd90f1b,0xb1f34f7714c140f1,0xb13b171815b841f1,0xb11152f52f5552f0,0x3f34f277220e0b10,0xf4010b12f5fb0f1c,0x71315b30100062,0x27f0b12220b0b1e1,0xf0b11101015b15b,0x81e0154f0010b11b,0xa2f54f154f11f5f1,0x4837f137f100154f,0xb220b00220001284,0xb00010404405500,0x4b13106f300b000b,0x101011106f2e01e1,0x191b1b1e11b06f1d,0xfe4f1b0202345f3d,0xf3b5cb1fe2fe3ff4,0xfd5f35f0271f02a5,0x2f000f3f32720b47,0x2221e392f1b05f2f,0xe2fcbdc57f35f41f,0x92f0de3051b51b1b,0x15f63f0b0fed0c0f,0xa0fecc1f04f1b2d0,0x272211f4fa5f166,0x666785f336366110,0xf14f27225f13f700,0x844877c0f67f767,0xf0c4f003b220b022,0xf4043b3b405505b2,0xf03bbc3b3b12e0d0,0xbc3b11e01e42e053,0x42e01e45e094f01,0xe0b2f7e04ce0d1f0,0x49f14e002f005e45,0xf86646b31f6b44f1,0xf62fa2f483f4ab64,0x5f44abab85f93fa2,0xab422fab12fcd669,0xd2f6b4abb3fabab4,0xb84f6675f646b6b6,0x2f46b4abab4474fa,0xf66a4f1e4f3f6646,0xb46b5fabab44ab21,0x44030377f0436a,0xb2f10059f1000b0,0x1001053f3b02220,0x440087f040013b00,0x73fc6f0104083f4,0x2f1e0d1fd0f00,0x181869f123f80101,0x12223b0123f123f,0x55511001223b00b1,0x13b3b11147ff1f11,0x379f0433b3b113b,0x6f10089f11e04403,0x1e010011b1b01b08,0x3363660600156f11,0x1e070d4f0106093f,0xb5b85b807097f22,0xb72ff5f720b20e5b,0x115510b1022034f0,0x5b5b0b0b27f10b0b,0xb75b2b5b0b5b85b8,0x2b2b0b0b00fc5fd,0xb2b552b0b220b022,0x13a7f30b0b17f2b0,0x76fcc11099f01a7f,0xf111c1c1114d104f,0x11e1f38b8b1e1b7,0x8b1910a4f38b130f,0x9200202090999898,0x6f0905500061f972,0x3fd5f2e98989900f,0x16f16f995c72020c,0x957f16f915510220,0x7026f225f1095f69,0x72666868d7fc7f9c,0xc20f70202f2f70b2,0x155d7f536f1a9f79,0xd6fb4f6868686677,0x70202117710b1166,0xf5c9f1b9f722730f,0x6068686677155d9,0xf722700772e02020,0xe9b0705505f9f0e9,0x22f12f9ba0e9ba3,0xf51e014f97f2e101,0xa40fbaac7f32f26,0xea9b1a9b9ba1a9ba,0x5f0a010eb010eb01,0xaa36f1acaa100110,0xb3f6363631e65dad,0x771110b101066b5f,0xf73ce7f00c0f792f,0xbd8c46f36f126f90,0xcb70d22277170f,0xaf4b34b34b31e4b,0x63f4b4b10101155f,0x4b01ff7f11b15f4b,0x251e051f146f1a1f,0x31f0f1f0f250524b,0xf0f1f7f1e7f13f0f,0x11b7f111046f0c1f,0xfcfc1140ff0f1fc1,0x4e025fc52fc2514d,0x3f142e05e49e087f,0x1e077f2e042f12]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 63 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 10 9 [0x7e110fc151f8803f,0x31f87c3f1b07e028,0x20bc0f1f85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 63) (nx := n37_x6) (decHints n37_P 519 [0x6b2e080004080,0x1e050500090f0202,0x42e01e949490004,0x970f3e0bd2e08c3e,0x2e3831e07d2e03c9,0xfb4c1d61f0d0ec8,0x52b52b1c1c2bb1e2,0xb9c4e32e25e31c1c,0x2b2b1c3d2e26c3cc,0x1c2b2b1c2e2bb21c,0xf60f842e25c1c22,0x6b6d5d8460f16,0x1c2f32f20b20b7c1,0x4044091f1505091f,0xb0b460f1460f60f,0x5d0060f4091f045b,0x11e0ad00b08c006d,0xf00dd110016c0b0b,0xcdb22282e3830b91,0x44fed4c2da3f72f7,0x31b1b51b50e1b202,0x1f00f04e32e27e,0x2e21e1b2e202adbd,0x2e2a0f1b221e1b3d,0x43e08080b0f04080,0x1f2e042e043b3b2e,0xe3f43f0020221e09,0xf0071f00050551e0,0xc2e09c3b3b19e082,0x1e29e38333831e0b,0xf00042f0002223e3,0xf1e0505000202e0,0x1e01e22e03e20001,0xe23e3833382e33e2,0x10dcd3f30f013e31,0xb8b11e2170fac17c,0xb58be5f12bb1e218,0x8b8b1bb3e2e5f158,0xb6b66b066b403e21,0x66b6b86b866b6b66,0x6677613f11f6b6b8,0x5d0082f006b406b0,0xf0710f06d91f5d6d,0xeb000eb001f00,0xfa1feb00ebcb77ac,0xb51feb4ccc272740,0xf0eeb55eb050d2fe,0xfbc1e2be37eb0031,0xfd2c41f21fdd7d31,0xcd9db1f20fa0f2e2,0x2525c2e2]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
def n37_x7 := toC16 n37_d7
set_option maxHeartbeats 0 in
theorem n37_len7 : 9 = n37_d7.length := by decide +kernel
def n37_d8_0 := decStates n37_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_0 : LevelN true n37_T 8 n37_d8_0 := levelStep_fast (nl := 9) (nx := n37_x7) (decHints n37_P 23 [0x24c1d2c3ccc00fe8,0xc2e59d22ec1e52d2,0x25528]) n37_cfg n37_l7 n37_len7 rfl (by decide +kernel)
def n37_d8 : List (List Nat) := n37_d8_0
theorem n37_l8 : LevelN true n37_T 8 n37_d8 := n37_l8_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 9 := lowSearch n37_B n37_l8 (by decide +kernel)

def n38_T : Nat := 0xf0b3eecceeffeecc
def n38_R : List Nat := [0,1,2,3,4,5]
def n38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,51,55),(3,1,9),(4,0,16),(5,18,50)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0x5555555555555555,8,[2,3,1,4,5],false),(0xf0f0f0f0f0f0f0f0,9,[0,3,1,4,5],false),(0xffff0000ffff0000,8,[5,1,3,0,2],true),(0xffffffff00000000,9,[2,0,3,1,4],false),(0x5555000055550000,6,[5,1,3,2],true),(0xf0f00000f0f00000,6,[1,5,3,0],true),(0x5050000050500000,5,[5,1,3],true),(0xf0f0f0f000000000,7,[3,0,1,4],false),(0xa000a00000000,3,[1,4],false),(0x5555000000000000,3,[1,3,2],true),(0x5000500000000,3,[1,4],false),(0xf000f000000000,4,[0,1,4],false),(0x3300000033000000,3,[2,0,5],false),(0xff000000ff000000,4,[2,0,1,5],false),(0x303030300000000,4,[0,4,3],false),(0x5500000055000000,3,[2,1,5],false),(0xa0a0a0a00000000,4,[1,3,4],false),(0xf0f00000f0f0000,4,[5,3,1,0],true),(0x5050505000000000,4,[3,1,4],false),(0x2222222200000000,4,[2,3,4],false),(0x5555555500000000,6,[2,3,1,4],false),(0x3333333333333333,7,[2,0,4,5,3],false),(0xf0f0f0f00000000,6,[0,1,3,4],false),(0xf0f0f0f,4,[1,0,4,3],false),(0x30303030,3,[0,4,3],false),(0x3030303,3,[0,4,3],false),(0x202020200000000,3,[3,4],false),(0x3300330000000000,3,[2,0,4],false),(0xff00ff0000000000,4,[2,0,1,4],false),(0x50005000000000,3,[1,4],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xa000a000a000a,4,[1,4,5],false),(0xf000f000f000f0,5,[0,1,4,5],false),(0x5000500050005,4,[1,4,5],false),(0x303030303030303,5,[0,4,5,3],false),(0x202020202020202,4,[3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0x5050505050505050,7,[3,1,4,5],false),(0x5500550000000000,3,[2,1,4],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n38_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 16) n38_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 32) n38_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 16) n38_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 20) n38_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 20) n38_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 36) n38_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 33) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 48) n38_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 32) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 36) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 24) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 24) n38_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 32) n38_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 24) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 33) n38_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n38_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 36) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 33) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 32) n38_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 32) n38_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 33) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 40) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 40) n38_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 36) n38_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n38_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 40) n38_B n7_B n7_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,3,4)]),(1,[(0,3,4),(3,1,3)]),(3,[(3,2,4)]),(7,[(3,0,3)]),(2,[(0,0,2)]),(8,[]),(1,[(3,1,3),(0,3,4),(2,1,6)]),(9,[]),(1,[(3,1,3),(0,3,4),(1,1,6)]),(10,[]),(11,[]),(3,[(2,2,4),(3,2,4)]),(2,[(0,0,4),(0,0,2)]),(12,[]),(2,[(2,0,1),(2,2,5)]),(2,[(1,1,2),(0,0,2)]),(2,[(3,1,2),(0,0,2)]),(2,[(0,0,2),(3,1,5)]),(13,[]),(2,[(3,0,2),(1,1,5)]),(2,[(1,0,1),(0,2,5)]),(5,[(0,1,2)]),(5,[(1,0,2)]),(14,[]),(5,[(3,0,2)]),(15,[]),(5,[(1,1,2)]),(3,[(1,2,4),(3,2,4)]),(2,[(0,1,2)]),(4,[(2,0,1)]),(3,[(1,2,4)]),(7,[]),(16,[]),(2,[(0,0,2),(1,1,5)]),(3,[(0,2,4),(1,3,5),(1,3,4)]),(3,[(1,2,3),(0,4,5),(1,3,4)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(3,[(0,0,4),(3,2,4)]),(17,[]),(2,[(1,1,2),(0,0,4),(2,5,6)]),(6,[(3,0,2)]),(1,[(3,1,3),(0,3,4),(1,2,6)]),(1,[(3,1,3),(0,3,4),(2,2,6)]),(3,[(1,2,3),(2,4,5),(0,0,4)]),(2,[(0,0,4),(0,1,2)]),(2,[(0,0,4),(1,1,2)]),(7,[(2,2,3)]),(7,[(1,2,3)]),(2,[(0,0,4),(3,1,2)]),(1,[(3,2,3),(1,1,5),(0,3,4)]),(7,[(1,0,2),(0,3,4)]),(7,[(3,2,3),(1,0,4)]),(18,[]),(2,[(0,0,4),(2,1,2)]),(3,[(0,2,3),(2,4,5)]),(3,[(3,3,4),(3,2,5)]),(2,[(2,0,1),(0,0,4)]),(3,[(3,3,4),(1,2,4)]),(3,[(3,3,4)]),(1,[(3,1,3),(0,3,4),(3,2,6)]),(2,[(1,0,1),(1,1,2)]),(19,[]),(2,[(3,1,2),(2,0,1)]),(3,[(3,2,4),(1,3,4)]),(2,[(2,0,1)]),(3,[(1,2,3),(2,4,5),(1,3,4)]),(3,[(3,2,4),(1,2,3),(1,3,4)]),(2,[(2,1,2),(1,0,1)]),(3,[(2,2,3),(2,4,5)]),(3,[(1,2,3),(2,4,5)]),(6,[(0,0,1)]),(1,[(3,1,3),(0,3,4),(0,2,6)]),(3,[(2,2,3),(3,2,4)]),(2,[(1,1,2)]),(1,[(3,1,3),(2,1,2),(0,3,4)]),(1,[(3,1,2),(3,1,3),(0,3,4)]),(1,[(1,1,2),(0,3,4),(3,1,3)]),(3,[(1,2,3),(3,2,4)]),(6,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,2),(3,3,5),(0,0,2)]),(6,[(1,1,2),(0,0,3)]),(7,[(3,0,3),(1,0,2),(1,2,3)]),(3,[(1,2,3),(0,0,4)]),(2,[(0,1,2),(1,3,5)]),(20,[]),(6,[(3,1,2)]),(6,[(2,0,2)]),(6,[(2,1,2)]),(4,[(0,1,2)]),(1,[(3,1,3),(0,3,4),(2,2,5)]),(1,[(1,1,2),(2,3,5),(0,3,4)]),(2,[(2,1,2)]),(1,[(0,3,4),(3,1,3),(3,2,6)]),(1,[(3,1,3),(1,2,5),(0,3,4)]),(3,[(3,2,4),(1,3,5),(3,3,4)]),(3,[(3,2,4),(1,3,5)]),(1,[(3,1,3),(0,3,4),(0,2,5)]),(21,[(0,2,3)]),(22,[]),(23,[]),(3,[(0,2,4)]),(24,[]),(25,[]),(2,[(2,0,2)]),(1,[(0,3,4),(3,1,5)]),(3,[(1,2,4),(0,2,4)]),(2,[(2,0,2),(0,0,4)]),(3,[(1,2,3),(0,2,4)]),(2,[(1,1,2),(0,0,5)]),(3,[(1,2,3),(0,4,5)]),(1,[(0,3,4),(2,1,5)]),(2,[(3,0,2)]),(3,[(2,2,4)]),(1,[(0,3,4),(1,1,5)]),(1,[(3,2,3),(0,3,4),(1,1,6)]),(3,[(3,3,4),(2,2,4)]),(1,[(3,2,3),(0,3,4),(2,1,6)]),(5,[(2,0,2)]),(3,[(0,3,4),(2,2,4)]),(1,[(0,3,4),(1,1,2),(3,5,6)]),(7,[(0,2,3)]),(3,[(1,2,4),(3,3,4),(2,5,6)]),(5,[(1,0,2),(0,1,4)]),(2,[(3,0,2),(2,4,5)]),(20,[(3,2,3)]),(3,[(1,2,3),(3,4,5),(3,3,4)]),(3,[(2,2,4),(1,3,5)]),(7,[(1,0,3)]),(6,[(1,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,4,5)]),(7,[(1,0,3),(3,1,4)]),(7,[(1,0,3),(3,2,4)]),(26,[]),(2,[(1,0,2),(3,1,5)]),(3,[(1,2,4),(3,3,5),(0,0,4)]),(27,[]),(2,[(1,0,2),(3,3,5)]),(3,[(1,2,4),(3,1,5)]),(1,[(0,3,4),(0,1,5)]),(28,[]),(2,[(0,0,2),(1,3,5),(1,1,2)]),(2,[(0,0,2),(2,1,5)]),(5,[(0,1,2),(1,0,4)]),(3,[(0,2,4),(1,1,5)]),(3,[(3,1,2),(2,4,5)]),(2,[(0,0,2),(1,3,5)]),(29,[]),(2,[(0,0,4)]),(2,[(0,0,4),(2,2,5)]),(7,[(3,2,3)]),(3,[(1,2,3),(0,0,4),(2,5,6)]),(2,[(0,0,4),(1,2,5)]),(7,[(1,0,3),(1,2,4)]),(3,[(0,0,4),(3,3,4)]),(2,[(0,0,4),(0,0,1)]),(1,[(3,2,3),(0,3,4),(1,2,6)]),(1,[(3,2,3),(0,3,4),(2,2,6)]),(7,[(2,2,3),(3,2,3)]),(7,[(3,2,3),(1,1,4)]),(1,[(0,3,4),(1,2,5)]),(1,[(1,1,2),(0,3,4),(1,2,6)]),(7,[(2,2,3),(1,0,2)]),(7,[(2,2,3),(1,0,4)]),(7,[(2,2,3),(1,1,4)]),(1,[(0,3,4),(2,2,5)]),(7,[(1,2,3),(1,0,2)]),(1,[(1,1,2),(0,3,4),(2,2,6)]),(7,[(0,2,3),(1,0,4)]),(7,[(3,0,2)]),(7,[(1,0,2)]),(2,[(1,1,2),(0,0,5),(0,0,4)]),(7,[(1,0,2),(3,3,4)]),(7,[(1,0,2),(3,1,4)]),(2,[(1,1,2),(3,3,5),(0,0,4)]),(2,[(0,0,4),(2,1,5)]),(2,[(0,0,4),(1,1,5)]),(7,[(3,1,3)]),(7,[(1,1,3)]),(7,[(3,1,2)]),(7,[(1,1,2)]),(1,[(0,3,4),(3,2,3)]),(2,[(0,0,1)]),(3,[(1,3,4),(3,3,4)]),(1,[(2,1,2),(3,2,3),(0,3,4)]),(1,[(3,2,3),(1,1,2),(0,3,4)]),(1,[(3,2,3),(0,3,4),(2,1,5)]),(1,[(0,3,4),(3,2,3),(3,1,6)]),(3,[(3,3,4),(1,2,5)]),(1,[(3,2,3),(0,3,4),(0,1,5)]),(3,[(0,3,4)]),(1,[(0,3,4),(3,2,5)]),(3,[(1,3,4),(0,3,4)]),(6,[(2,0,1)]),(3,[(0,3,4),(1,2,5),(1,3,4)]),(3,[(3,3,4),(2,2,5)]),(3,[(3,3,4),(1,2,5),(0,0,4)]),(3,[(3,3,4),(1,1,5)]),(3,[(1,1,3),(0,4,5)]),(2,[(2,0,1),(1,3,5)]),(2,[(3,0,1)]),(2,[(3,0,1),(2,2,5)]),(2,[(3,0,1),(1,2,5)]),(2,[(3,0,1),(2,4,5)]),(2,[(3,0,1),(1,3,5)]),(2,[(1,0,1)]),(3,[(1,3,4),(0,0,5)]),(2,[(1,0,1),(0,4,5)]),(2,[(1,1,2),(0,0,5),(1,0,1)]),(1,[(0,3,4),(0,2,5)]),(7,[(1,0,2),(2,3,4)]),(1,[(2,1,2),(0,3,4)]),(1,[(2,1,2),(2,3,5),(0,3,4)]),(1,[(3,1,2),(0,3,4)]),(1,[(3,1,2),(2,3,5),(0,3,4)]),(2,[(2,1,2),(2,0,5)]),(1,[(1,1,2),(0,3,4)]),(2,[(1,1,2),(3,3,5)]),(2,[(1,1,2),(3,0,5)]),(3,[(1,2,3),(3,4,5)]),(1,[(0,3,4),(1,1,2),(0,5,6)]),(2,[(1,1,2),(0,4,5)]),(1,[(1,1,2),(3,0,5),(0,3,4)]),(1,[(0,1,2),(0,3,4)]),(1,[(0,1,2),(2,3,5),(0,3,4)]),(1,[(0,3,4),(0,1,2),(2,5,6)]),(2,[(0,1,2),(2,0,5)]),(1,[(0,3,4),(0,1,2),(1,5,6)]),(1,[(0,1,2),(1,0,5),(0,3,4)]),(4,[(0,0,2),(1,1,4)]),(21,[]),(1,[(3,1,3)]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(1,[(1,1,2),(3,1,3)]),(20,[(3,1,3)]),(1,[(1,1,2),(3,1,3),(1,2,6)]),(21,[(0,3,4)]),(36,[]),(37,[]),(1,[(1,1,2),(2,3,5)]),(1,[(3,1,3),(3,2,5)]),(1,[(3,1,3),(1,2,5)]),(1,[(0,1,3),(1,1,2)]),(1,[(0,1,3),(1,1,2),(0,4,6)]),(3,[(0,2,4),(1,3,5)]),(1,[(0,1,3),(1,2,5)]),(1,[(1,1,2)]),(3,[(0,0,4)]),(37,[(1,0,1)]),(1,[(3,2,3)]),(3,[(3,3,4),(2,2,3)]),(3,[(1,2,3),(3,3,4)]),(1,[(1,1,2),(0,4,5),(3,2,3)]),(3,[(1,2,3),(0,4,5),(3,3,4)]),(1,[(3,2,3),(3,1,5)]),(1,[(3,2,3),(1,1,5)]),(3,[(3,3,4),(0,2,5)]),(1,[(0,2,3),(1,1,5)]),(3,[(0,3,4),(1,2,5)]),(3,[(2,2,3)]),(1,[(2,1,2)]),(3,[(3,2,3)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(37,[(3,0,1)]),(3,[(3,2,3),(2,4,5)]),(3,[(1,2,3)]),(0,[(1,1,2),(0,4,5)]),(37,[(1,0,1),(0,3,4)]),(1,[(1,1,2),(0,4,5)]),(38,[]),(3,[(1,2,3),(3,1,5)]),(1,[(1,1,2),(0,3,5)]),(3,[(1,2,3),(0,0,5)]),(1,[(1,1,2),(3,0,5)]),(21,[(0,1,4)]),(3,[(1,2,3),(0,1,5)]),(21,[(3,0,4)]),(3,[(0,2,3)]),(1,[(0,1,2)]),(1,[(0,1,2),(2,3,5)]),(1,[(0,1,2),(1,0,5)]),(3,[(0,2,3),(1,1,5)]),(3,[(3,1,4)]),(3,[(3,1,2)]),(3,[(1,1,2)]),(3,[(3,1,3)]),(3,[(3,1,3),(2,4,5)]),(3,[(1,1,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31,34,35,38,39,41,42,43,45,46,47,48,49,52,53,55,60,61,62,63],[0,1,4,5,8,12,24,28,32,33,36,37,40,44,50,51,54,56,57,58,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x400000000,0x800000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n38_QM : List Nat := [1,2,0x10,0x20,0x100,0x1000,0x1000000,0x10000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x10000000000,0x100000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 303 303 2097151 43 21 2097152 0x40000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[25,242,20,12,30,251,39,4,245,32,2,108,246,14,5,111],[252,0,244,6,16,106,3,17,149,241,69,1,243,38,35,81],[262,29,239,110,107,87,117,142,131,179,86,77,91,260,100,66],[68,92,36,55,226,126,89,10,44,85,281,128,197,145,285,42],[136,11,283,53,31,40,280,104,9,330,26,309,305,306,182,362],[366,73,118,181,46,156,328,337,99,314,307,340,336,282,343,311],[47,312,350,339,348,345,359,412,409,37,250,320,310,313,304,354],[363,335,403,394,395,402,400,43,390,473,64,97,329,322,308,318],[365,333,15,524,396,404,389,57,407,408,393,399,401,96,528,76],[273,319,316,317,332,344,303,349,324,327,338,315,355,356,352,353],[323,542,75,500,413,383,387,388,391,405,406,680,378,457,484,539],[33,529,523,417,78,63,80,72,230,341,364,347,326,325,331,360],[357,430,398,369,385,677,371,418,410,372,433,482,654,499,506,509],[591,694,648,84,253,258,120,8,190,287,225,214,58,172,346,334],[133,358,321,501,488,490,492,514,491,368,392,375,386,382,678,370],[681,691,416,425,423,434,522,436,525,476,454,486,505,531,475,449],[504,537,462,467,160,545,698,643,426,428,122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 0) (nx := []) hs n38_cfg (LevelN_nil true n38_T 3) rfl rfl
def n38_d4_0 := decStates xRoots6 wBank 10 48 [0x102cc316401468c5,0x60600205a04019c,0x2cc30b40102cc30,0x2db8020598671002,0xc0b30c1b0040b31,0x59168d816458327,0xb21d1c02c8b0d0,0x200e64892dc916dc,0x46000e501cc9000e,0x1c731920023a039,0x222c0000ce632400,0x744689c5d1161697,0x408000dce130c1b2,0x600a04000181b802,0x2037004c3000110d,0x200122d01c00a020,0x5020000216c0e005,0x7002a003e1a81c00,0x64005010000223c0,0x222480281000011,0x2000e20300140800,0x2810101682200a0,0x44014100800c110,0x20402200a080d810,0x4c3020e2004c302,0x11ca00a028f0060,0x10116408004c5000,0x1900808000101c40,0x121c84f404000080,0x10068fa02000,0x20dcc30200d204c9,0x12000241b9860037,0x80340e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := n38_g4 (decHints n38_P 1 [3]) (by decide +kernel)
def n38_d4_1 := decStates xRoots6 wBank 10 16 [0x6ecc300012390c9,0x16000a0de186000a,0x200c0d0ca0211b2,0xde916040221a194,0xdbe404084708b02,0x417606194000a00,0x4c9024006fc0c420,0x4006069920405a06,0x3932800048e53240,0x41281a82000738,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_1 : LevelN true n38_T 4 n38_d4_1 := n38_g4 (decHints n38_P 0 []) (by decide +kernel)
def n38_d4 : List (List Nat) := (n38_d4_0 ++ n38_d4_1)
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := (LevelN_append n38_l4_0 n38_l4_1)
def n38_x4 := toC16 n38_d4
set_option maxHeartbeats 0 in
theorem n38_len4 : 64 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 64) (nx := n38_x4) hs n38_cfg n38_l4 n38_len4 rfl
def n38_d5_0 := decStates xRoots6 wBank 10 48 [0x6424020040b27505,0xe172120001c0385,0x38010b941000030,0x4018021728200004,0x120382e4240000,0x4e80009006172120,0x20045141459468,0x18000104028a2800,0x1631c030e0010590,0x141a1b665810008,0x702cc70380702ccb,0x160180e059961580,0x1c0b31c4e01c0b3,0x66693c038166583c,0xcba02c8f0240702,0x5996000e6008168,0xe0040b40c0e004,0x5a0c098020598e01,0x102cc70000c0040,0x18e0c80205986158,0x10040b40c190040b,0xe01802059860003,0x40b32c030040b3,0x6010060081681806,0x40b40c4e0040b32,0xf0020598e0109c0,0x40b32c080040b31c,0x113c008168193c00,0xf024020040b4140,0x471816639c6059,0x602cda0180e02ccb,0x1665892059360601,0x2902c8b064290]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := n38_g5 (decHints n38_P 64 [0xf85f03f75f65f01f,0xfe7f3a5f14f95f32,0xb9b32b5f3f7ff51d,0xdfe1f42fdc0b4b34,0x9d0dfdc24f81f4b0,0xff1f34f52f024fdc,0x1ff1f013f11f850d,0xf2b02f0e2b21f6c2,0x1f01f01f21f21f11,0x23f4613f001ff1f2,0x4b042f]) (by decide +kernel)
def n38_d5_1 := decStates xRoots6 wBank 10 48 [0x102cab0002902ccb,0x1665806030166585,0x2780602ccb138060,0x6060166d1040593c,0x2cd61380c02cda00,0x100180599c0f0180,0x40b26c9e0300b369,0x4816658740593616,0x1d1400302cd34801,0x13c1a8164f036059,0x70082502cd60940b,0x1e03a12001780398,0x208101ccb000031,0x665812000e603a12,0x300e01d0a0003701,0x18100700e658000,0x7424000480e01d,0x1c03a120001a07,0xe40e01d0a0240,0x196048007400e848,0x3030074280012407,0x120001803a180000,0x4180000c1101d0a0,0x203a180003c0880e,0xc9f01d0a0240004,0x48004f80e860000,0x731c001700731c,0x58005e80e638001e,0x2d01ccb0202d01cc,0x2060400603996000,0x601ccb0001200c07,0x7a039960009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_1 : LevelN true n38_T 5 n38_d5_1 := n38_g5 (decHints n38_P 75 [0x611f664b04b4491f,0x421f62f4a1f06a1f,0x3f4042f44ecdb62f,0xf43f2b8c36601f33,0xf68b64c5f91f2c08,0x46685f72f2c72f43,0x30df7b0df631f8b4,0x30df244f3850df3c,0x53f42c41af41f9bc,0x44b30df2c1af]) (by decide +kernel)
def n38_d5_2 := decStates xRoots6 wBank 10 48 [0x201ccb0006501ccb,0x16001200398e0008,0x34074240039c073,0x2001060399a00006,0x1d09024000640742,0x180e84812000ba0,0x40000c07424001d0,0x68120008403a1204,0x801ccd06c0801cc,0x20a000360399a048,0x101d090240004807,0x61c80e85012001d,0x24000e407430000,0x20399c0006a0399c,0x2094074180009,0x1099a000b2e019a0,0x41a2042432dc106d,0x505a121961a0484d,0x6a0909b0b42426c1,0x484e8360d048669,0x1488c7000e62341b,0x46b0009111e0000,0x340e19909000a07,0x200006068cc84800,0x59090000d0383642,0xb86638000181a1,0x503000012f0c7000,0x71d6818002800670,0x4600ceb40c001180,0x206001400098e000,0x7005030003d2f801,0x627802a08003909,0x2081004cb000020,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_2 : LevelN true n38_T 5 n38_d5_2 := n38_g5 (decHints n38_P 46 [0xdfc30df54f648d4,0xf375f53f1af2cb3,0xf351f66654f340f4,0x5f03f5e20b3cb344,0xb4433fd5f42af776,0x8f33af9b52f9b72]) (by decide +kernel)
def n38_d5_3 := decStates xRoots6 wBank 10 48 [0x1504020208100503,0x281812000043980,0xdc0132c0000c370,0x6000041b80281800,0x380140c000dc0130,0x4881c00a060f8260,0x300e0050a000,0x50000101807002a1,0x15040010c0e0050,0x2848000108a070,0x20380140c090e00e,0x60401c009960005,0x50300046038014,0x7002818002501c,0x5a0380140c0202,0x40681c00a820,0x90000203801504,0xa14000b60700285,0xe0050a000390380,0x11e07002850001a8,0x1000023a00150400,0x281800248026581,0x2480132c00008490,0x2000064880281800,0x8014180048c0133,0x181800a84000544,0x20300151000008,0x54920028301200,0x4200019044014080,0x18c000040182200a,0x44014180804401,0x102200a880001,0x752fc01408090,0x2a08001508a00a0a,0x4c70000200c4500,0x185400a06001420,0x4000f42a00503000,0xa06001441500281,0x34940]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_3 : LevelN true n38_T 5 n38_d5_3 := n38_g5 (decHints n38_P 81 [0xe5f28f18f2bbd82f,0x8b4afe0f33d5f92f,0xf8bb1f4a50df38f6,0x7fb1f8b3bd82f472,0x64f6c38fe0f14f4e,0x11f28f8b73f50df4,0x2f18f9b64f9b2909,0x63f2c1f2900092b1,0xd12f8b9b2f5f9bbd,0xb8b7338b8b9bf5fb,0x2b52f8b8b9b2]) (by decide +kernel)
def n38_d5_4 := decStates xRoots6 wBank 10 48 [0x7004c700126004c7,0x60405a009960024,0x503008080b4014,0x1802658000105a,0xc00118030050302,0xa06000a0018028,0x3005030004a00c,0xb4018028180404,0x30012800c0140c0,0x2818000109c00a,0x21940140c000083d,0x108400a060000,0x4c700129004c70,0x51a5400a06000b2,0x4000342a0050500,0x28000100606802a,0x4015040000883005,0x1802a0812000040c,0x300541000021d00,0x8400a8204800010,0x24ac014140900002,0x1a003880099a0000,0x20013341b020013,0x2048002500282812,0x5050081b0200141,0xd80282812010100,0x40006c0141400008,0xa0a000b20098a0f,0x200505024001680,0x42d80282180000,0x60004a0d40141800,0x2830000106a00a0,0x94014181f000350,0x60004a00a0c00004,0x2c000088f0050407,0x990066800071006,0x3200cb000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_4 : LevelN true n38_T 5 n38_d5_4 := n38_g5 (decHints n38_P 86 [0x9b21fe5f63f41f77,0x2b52f2b53f21f52f,0x2f8bcb8b2be5f12f,0x9b8bcb9b52f9b2b5,0xdf739bbd3732bcb,0xfc1f40f40f395f03,0x9bcb9b01f9bf5f01,0xfcb3cb339b39b333,0x4f31e2b1fb5f651d,0xb9b51fe0f7d9b221,0x432f2238f31e29bc,0xa5f2]) (by decide +kernel)
def n38_d5_5 := decStates xRoots6 wBank 10 48 [0x22f8c700002200c5,0x30e427a120005,0x32c000480313d090,0x4018e48180001a3e,0x6808030813680004,0x60e68c010061826,0xda001c526c09000,0xc1b9960501876,0x3736800030373680,0x7386e65800088,0x1403734c080dc9b,0x34000240281c8180,0x4c0e4244304c0e3,0x600c072140001a,0x280010c060390a00,0x7196000720301c8,0x2080e3680024c,0x601c850009601c6d,0x80300e368002900,0x1360001a1c01c848,0x812039032840e,0x12000040681c8480,0x38d9024000480e4,0x10b607230048b4,0x4da07c35038da00,0x2474212001042,0xb30200c250da024,0x49b40538c4d9da4a,0x4449368000304,0x926583000092658,0x20000c0a4ca29400,0xe149c6000221499,0x1a7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_5 : LevelN true n38_T 5 n38_d5_5 := n38_g5 (decHints n38_P 57 [0xfa2f32232fa5f1e2,0xdf48f48fa2f3afa2,0xdf28f31fc5f2c961,0x5f81f2c2af18fc30,0xd5f4b2afe5f1af4d,0x72f6465f6662b2c6,0x6e0f614f34b1ff7f,0x902906fec364f3]) (by decide +kernel)
def n38_d5_6 := decStates xRoots6 wBank 10 48 [0x829424080a48b,0x3200036969920480,0x30343680006d2d3,0x45814088686d014,0x2c1a0203432c080d,0x40684d804040686,0x342ac0a0683432c,0x38684d8bc1a1360d,0x20d0cb0283426c6,0x3904d8621a136000,0x226800074923680a,0x5078076491341292,0x25724da008101,0x5319a000046118e,0x1200c0540c0900,0x28000698609a180,0x413424000345c04d,0x501a09a0a0000606,0xc000a704ccd0004,0xc860000686a09a,0x16406334090000c,0x18000e89700c8480,0x3b8cd024000e4064,0x600006499960001a,0x89332c000f49332,0x6700001b94658005,0x2d030da29400208,0x61b404074061b404,0x800c0c3680a72c0,0x186d0103b0186d0,0x28bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_6 : LevelN true n38_T 5 n38_d5_6 := n38_g5 (decHints n38_P 72 [0x26f16f4b0b30b20b,0xe0b62f16f26f0b0b,0x6664b0b62f0b69b2,0x634b4b9b634b660b,0xb64b4b34b60b6633,0x2421244882263334,0x6f16f5af6bb2c964,0x48f1]) (by decide +kernel)
def n38_d5_7 := decStates xRoots6 wBank 10 48 [0x30dc06c08030dc,0x34048007799a0481,0xe811368080b4113,0x26d010018226d010,0x6c08044dc0207604,0x23a0a04810089b80,0xd170c702400008,0x69660025e2e18e00,0xc0d0e1091d8e,0x780698e511424d8,0x532c000f40d32c00,0x2101a658003281,0x34c7001cc034cb0,0x60c0101699600120,0x21cd26ca50202d32,0x2800681a3c019360,0x4001400340c18000,0x18000102401a0652,0x4e32c0028c1200d0,0x907a65800093,0x2108cb00012194cb,0x160d0105d9960002,0x342a3340a068bb3,0x2000041581a82800,0x35090000235c0d41,0xf01a82800010060,0x4003100d33400008,0x100699a0401a46,0x33340006c0d3340,0x243a00684800091,0x1024000480342400,0x12000242121]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_7 : LevelN true n38_T 5 n38_d5_7 := n38_g5 (decHints n38_P 35 [0xdb12fdb26f63f26f,0xf6af58f03ff5fc1f,0x36fb2f02f2c43f7a,0x1f53f0bc5f46fb2f,0xf208f41f240f425,0xf51df072f53f4]) (by decide +kernel)
def n38_d5_8 := decStates xRoots6 wBank 10 17 [0x3020cd0001b048cd,0x3a528360419a0c03,0x204905164082,0x670000db9e64812,0x14001b4ce0000d4c,0x686a67000e813c6,0x49a00025034ce000,0x70001282467000e8,0x2474d600131048c,0x40504e08220000,0x82704110]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_8 : LevelN true n38_T 5 n38_d5_8 := n38_g5 (decHints n38_P 41 [0xb51f4b4b651df56f,0x9b9b0b60e4b0b9b4,0x24244b42244f2b66,0xe244b4244b31e244,0x442]) (by decide +kernel)
def n38_d5 : List (List Nat) := (((n38_d5_0 ++ n38_d5_1) ++ (n38_d5_2 ++ n38_d5_3)) ++ ((n38_d5_4 ++ n38_d5_5) ++ (n38_d5_6 ++ (n38_d5_7 ++ n38_d5_8))))
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := (LevelN_append (LevelN_append (LevelN_append n38_l5_0 n38_l5_1) (LevelN_append n38_l5_2 n38_l5_3)) (LevelN_append (LevelN_append n38_l5_4 n38_l5_5) (LevelN_append n38_l5_6 (LevelN_append n38_l5_7 n38_l5_8))))
def n38_x5 := toC16 n38_d5
set_option maxHeartbeats 0 in
theorem n38_len5 : 401 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 401) (nx := n38_x5) hs n38_cfg n38_l5 n38_len5 rfl
def n38_d6_0 := decStates xRoots6 wBank 10 48 [0x1274c70080b274dd,0x1a0000c4e99e0000,0x42e4340001c2e3,0x18021721600026,0x2400008010b90500,0x17232000060305c8,0x120b8cd0000200c,0x585c4e8101713a00,0x5133c000d8513741,0x19e098a24f800008,0x500c5126c0001851,0x40289bc00004289b,0x101c1641c000,0x40b20e0000e0b19e,0x436059070000119,0x381c2402c698000,0x41641c002f801059,0x28020b20e0002600,0xe001059070004,0x20e002640082c838,0x1059070002a00416,0x60082c818000680,0x3d0041640c000,0x463800010020b20e,0xbe058c707c0105,0xb2161c01c0b1b60,0x4060590b00003018,0x58004982c678001e,0x38058db00c38058d,0x13e510700b1b61e8,0x70000d058cf28416,0x240b19e0012a0b19,0x201627c000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 := n38_g6 (decHints n38_P 316 [0x377b10df3b5f351f,0x243b4acb32233f0f,0xf5e25d4e2da1df22,0x4dd1dfd12df33f11,0x8af130df8b3366f2,0x12df222bf1f411f3,0x25d4e2512df3222f,0x4a0df42221ff1f3e,0x1f2b4445a0df1e4,0xf32b4b2b42b2b11f,0xf0bf1fba0df3aa0d,0xe234f01f76f6e211,0xe20b1e20b0b220b6,0x4b3e24b4b31e20b5,0x342f2b60333b2342,0x62b2b6cc2b43b446,0xb3362b31e62b2c2c,0xf3362f32332b6cc2,0xf68f4b64b62f9b42,0xdfe1f33cb9b3610d,0xdf5b1df378f6cfa1,0xb4b0bcb0bcb2b6b1,0xf4b2b330b0b330ec,0xb3239b0bb1dfc10d,0xaaf9b39af3510df9,0xe1df3022dff0f23f,0xfcaf710df39bbafd,0xdaf33310df33810d,0xb32b23f2b374f333,0xb1e3baf33bb1df3c,0xf1df6c3610dfcb32,0x33303e1fcb3239bc,0xe3022df3360f32e0,0xf4c32dfcb339b2b1,0x2df2b3b70df4472d,0x72df672df433b457,0x80dfd82df423f405,0x2a2df280dfd82df1,0x2f82df90f2810df2,0x4d92dfad0404ad2b,0xe1f40f00bdc0]) (by decide +kernel)
def n38_d6_1 := decStates xRoots6 wBank 10 48 [0x64cccf00012748cf,0x1e050746d9b60000,0x702ccf01c0b2,0x816678020591e,0x2d070080102cc700,0x81663800010020,0xb23c1302c9f000,0x59bc0000c0599e03,0x1e0300b278000300,0x13e150164f822059,0x30001902cdb0400b,0x4018166d8320593,0x1380b36c0302c9b0,0x40593e270164d804,0x2c970081e02cd707,0x592e040164f83c0,0x45f0240202cdd118,0x68000180203a16e9,0x73cc090000101d0,0x3500e678d24a0,0x74340000c0601d0b,0x180399c048000300,0x3380012c0733c000,0x4f80e670000880e,0x1cb71d86901cf300,0x399e5e80e5b8780,0x4000640732c00040,0x180e858002e80e65,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_1 : LevelN true n38_T 6 n38_d6_1 := n38_g6 (decHints n38_P 493 [0x4ec2643b0c92dfad,0xfbc056fdb06f0b44,0x1e0200003f065f7a,0xb0d81df6c2bc085f,0xa5f03f75f44f24f2,0x21e0282f0c1fe7f0,0xf2b0333b060f014f,0x5f20a2f082f28f63,0x92e002ff5f651dfb,0xdf00e0f038f02002,0xf2bbf1df6c320610,0xf12fd5f95f232fb1,0x72b2b60f2b002f18,0x82f2b002b2b3f0f7,0xb2b64f2b4afe5f2b,0x80df2e5f9f61df42,0x4421e04b243f16f6,0xc4b3af46f2b2443b,0x1fb2f08f58f6006f,0xf06b2f06af961dfb,0x2b2b3e020906648,0x9090299b02b002b,0x4680df026f933e02,0x51df92f41f40446c,0x44b041f00f95f4bf,0x2f0c5f002044f7f0,0xf58f2b40be0f1e07,0xf2b44f2b12f00f41,0x2c2b2b2c2b2b792d,0x3f0e2b81f46f2b2c,0x1f6af2b40b64f2b6,0x1f2b65f2bf5f00f4,0x3f2b442b2b42b2b8,0x9eaf302bc1f1e2b4,0xb88f382f2bdb251f,0x3f2bdb8c4b2b2f2,0x4b2b4b2b2b002b2b,0xc22b4b2b2b4b2b4b,0x1f41f51f40f000bd,0xb0400e2bdb02f2b8,0x32f61f0b3e020442,0x620bbbb62b51f24f,0xf3d30df3cd8b3000,0xf61f384f76f73f86,0xdf8bccfaf067642d,0xf94f4b44f90df830,0x2b4b2b4b8c2b272d,0x62e0207900296f4b,0xb0bfa6f2081df066,0x209d90fc2a4f609,0x6f029029009b9b2e,0x9001bffc98f0fc2b,0xf2b4f009b9b2e020,0x5d6f5cbb82dffcc6,0x3b6c021e0d6f4faf,0xbf83f2e6f0444000,0xf04440006c020002,0xdfeca8f2bf83f2f6,0xf83fa6f98f43ba92,0x44f93f671d]) (by decide +kernel)
def n38_d6_2 := decStates xRoots6 wBank 10 48 [0x601ccf0000301ccb,0x103c03a0e0003,0x200733c0801c8f0,0x6678760000e67800,0x1201cc70240001,0x3a1a0001a0399a0,0x40001ccd02400008,0x99a000720399c04,0x1b3042426c0006d2,0x13c110484f8e6121,0x427c110909e03024,0x486b8561213e0804,0x26c3a0909f0082b0,0x4d8321213e1d048,0x109b3c02427c1909,0x1219e04048479e01,0x9b0682423c1a020,0x70003b98c6e3a812,0x1b318dc000a8318c,0xcc858009a11e000,0x4664340000c01,0x160001a3319a0480,0xd90d00003004364,0x686c6681200002,0x5ccd000011dccd00,0x1c3b9b2001503,0x4773700000c77364,0x18044a1e27980012,0x8763c4f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_2 : LevelN true n38_T 6 n38_d6_2 := n38_g6 (decHints n38_P 371 [0x830df73fc6ff91df,0xc4f94f83f0e2ca3f,0xfd4f93f0e2c330df,0x8f346c6c11fe4fb8,0x3a1df343bf2c2f9c,0x7f200003f4bf21bf,0xf4f2d8fbb40f2e00,0xf2c2f40fbb5bfe8f,0x1df93f6c83f2b91d,0x44015f6c05ffc687,0xf3e020006cb3f2bb,0x2000971df94f296,0xf73f261f07f5bf4e,0xdfb6f61f61f6bf17,0xb91df571dfe6f081,0x91dfb4f7bfc2f24f,0x1df61f76f96ff6fe,0xb71dfe4fc2f61fb9,0xe0209022d71dfd2f,0xdff91df27bf06662,0xfc2ffa2df4b8cc71,0x3e4b3335a1df4b61,0xb0b33dcdb4b4b61f,0xdc008cdcdb1edc0,0xbbd000dbdb0dbdb0,0xcecdc1e090290dbd,0xbdc9bf8bf0b0bdcd,0xbf0b0b0edc0000bd,0xb1e00b8c4b4b9bf8,0x8a1df2ba1df001e0,0xdb0dbdb8c0b6a1df,0xc8cdcdbbdbd000b0,0xcb30b34b4b34b0ed,0xb334b1e74b4b1e3,0xb33cb30b3cb330b,0xbbbb000200330e4b,0xf80f80ffc3930022,0xf000204bbf5d5dab,0xf3bf8fabf447a2d,0x2045d5dcbf80f8,0x3b1dfcbf447a2df0,0xe4b32cb323443e2,0xbcb4b30b0b344223,0xcbcb332e40b0b4b4,0x4b4433cbcb40b6e4,0x1e3cb30b3334b4b3,0xcb]) (by decide +kernel)
def n38_d6_3 := decStates xRoots6 wBank 10 48 [0x8bc35c002f09f,0x5663800009526380,0x135004c7000463,0x2818000189e00a16,0x140141c0000c7200,0x180a00a06000260,0x4090000500507000,0x98e000040280282,0x4304c01438004d80,0x2282600a1a001,0x142c001701300507,0x2600a0e000060980,0x813005070004a0,0x20f8000980283800,0x50d0000d04c0143,0x980287012000260,0x4003b80133c000d4,0x3802678004880263,0x500138004cf0013,0x2670000106400a,0x80c005060000c,0x1c00004258028380,0x10c014180010c013,0x6003aa0099e0f800,0x44013c8003c80131,0x6b03408802730320,0x110050602811004,0x78005f8028300001,0x133c0031c0131c1,0x62280285800798,0x7000021140141400,0x7000a16000b80098,0x380050d000030,0x2638001500267812,0x2a00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_3 : LevelN true n38_T 6 n38_d6_3 := n38_g6 (decHints n38_P 506 [0x44fb6b1df24a0467,0x2031e7aa4bf4b8c,0x200904441e0225f3,0xa2b0008b1df9b1df,0x50df37702776602a,0x630dfb8fcd322dff,0xdfdb1df36f1df8b3,0xe1df33cb3391fcb1,0xb3cb1df1e32b333e,0xe3430df9b323244c,0x25dcb332b3380f1,0x1e032023220cb323,0xcb33020772200cb3,0xdf49b93962df99b,0x409b3a62df0bbf64,0xf37f1df8b3b62df4,0x443dbf9612dfc62d,0x5f7df0f05d9712df,0xc1df7daaf9812dfe,0xdffb3adbf2b41e05,0x3372df3612df7e62,0xb3200772223c7d03,0xcb304bb4fbfebf22,0x272412df2232e23a,0x20322fc32293277,0x307c1df320306600,0x20e1df02709321e0,0xf0008c1dffd1df00,0x3fc732b02402dfb1,0x27f320306600020,0x3002b2b207091e03,0x3fe1df773c3f3a0,0x7b17b117b7bcb33,0x90009f9b09b7b,0x37fdb0fcdb002917,0xdb00bddb292e0900,0x9297071e090037f0,0xb0009f09b20cf020,0xe1df0fc3e1df8b08,0x97071e02b0037f5,0x7e1df09b2b2b2002,0x2772209b8b08b00,0xdf307d344cb33222,0x209e1df33b8b3830,0xa40df02002247f23,0xf00ac1df9e1df002,0xf77d3f982df3810d,0xdf330df3cb3303f0,0x4461f23f31cf4c82,0x2dfbc1dfdd1df2cf,0xaf0033370810df2a,0x33510df810df9afc,0xb33ed1df771e1df7,0xcc1dfdaf2b02b2]) (by decide +kernel)
def n38_d6_4 := decStates xRoots6 wBank 10 48 [0x133c0000c0d0050b,0x1e002638004180,0x4cf000c8004cf0,0x102000a0e00192,0x2c1f000100050700,0x1c80265800138026,0x50300019004cb001,0x6802658000103200,0x4a8030050b0005,0x216000e801802858,0x30050b0000200c01,0x1802858120000,0x200c0140c1f0,0x2818005180600a06,0x740132c1f0000300,0x658009d002658001,0x42004cb00065004,0x58120008400a1600,0x750050300075004c,0x40f0028383e000,0x707c000780141c00,0x80098e0f83c0098,0x33c002400131c002,0x620026780095802,0x200133c080048f00,0x678000d802678000,0x4cf4ec00004,0x98e7a0000099e60,0x1280131c001180,0x2638004b002638,0x700808004c70013c,0x2638000101000a0,0x2005070005a0,0x76]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_4 : LevelN true n38_T 6 n38_d6_4 := n38_g6 (decHints n38_P 644 [0x4f33b302df73fabf,0x19f2230402df02ba,0x9b332737223ddd6f,0x926dcb332b737373,0x1df1e722330666a3,0xb03224400020000f,0x200303cf32093008,0x93008b032244000,0x440006c02303cf32,0x1e030e3f36c02003,0x502df020009f0923,0xf000ad1df29f06c2,0x3440006c02e0f95,0x102df2c330e3f320,0xf602df2c8dd4f33b,0x3338b80f3ba8f339,0xc4e4f63f86f2c1df,0xb332b230df702df2,0xf302df33cb38b2c3,0xe1df8b333b3b9e1d,0xf602dffd1df8b8b3,0x9ff1f702df33db1d,0xc1df3c1df4cf39f2,0xf2b12f2b5cf6c6c4,0x8b333b3b3102df64,0x2b32b57f1e339f33,0xb2b8b8b2b8b3b3b3,0x2bd00df2b57febf2,0xb78ff82df33d00df,0x3b333cf1df334432,0x3b2223441e232b3b,0x438b05f092df323b,0x32b3b333b349f334,0x34432b33b3f192df,0x32b3b3b333ef1df3,0x232b3b802df44d2f,0xb3b3020034400030,0x7e1df091e0303,0xcf3bf03057f2b2b2,0x2f6b1df2235f9b96,0xb3267f9b9a12df38,0x23003330ab1dfc,0xcb3222077441e203,0x32b15f392df39b32,0xdf39b37373339b66,0x77cb333212df3002,0x7a2df3a902df3734,0xe007f200302734bb,0x1df277f2009040f1,0xbb5bfe1f0eb1df1f,0xf86f3b3284f340f0,0xfaa2dfe1f030dc1d,0x40303b32335f04c2,0x412dfbb43003b3bb,0x33b3cbbb44303b3,0xf20770440a00a023,0xaa00202b0007cf8a,0x1df7f1df2dbf2077,0x93070722aa0030fc,0x70722aa0030fc320,0x9291e0302b320930,0xdf022e02df0037f0,0xdf002f00fb1df2f1,0x29f2f02df235f5e1,0x2f02b0d1df5cf6c,0x2cf200770700aa00,0x330001d1df1cf002,0xff1df6c49ffc237]) (by decide +kernel)
def n38_d6_5 := decStates xRoots6 wBank 10 48 [0x131c090000200507,0x7c0000263a7a0000,0x414000080d005054,0x60099a0000408002,0x2400008014340006,0x670120000400a0a0,0x39004ce0005b004,0x99c0006a0099c00,0x23c01338001480,0x27a00012802670,0x500084758c70088f,0x4a5419c000365419,0x2809f0008023c000,0x6001404b9402f800,0x7213cdb1a1d72e,0xc8000180c27a120,0x7242c000080313d,0x4aec1b40000603,0x8204db001d926c0,0x136198bc9f9b60d0,0x30001b768d91793f,0x7433bb64d8bc6e13,0x368675009b329402,0x40d1826d81406182,0x4c9b0280c1ccda02,0x209b61c8e65d0623,0xdb0c54126c31019,0x5014761360101476,0x23d4aa3cc0c2a8b,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_5 : LevelN true n38_T 6 n38_d6_5 := n38_g6 (decHints n38_P 530 [0xe2302b6cef1df22b,0x222b2b2022277271,0x2b2b0207707aa23,0x4a2df0200902b0,0x2a40df1e0233bf0,0x322002d1df302df0,0x3779739379733229,0xf3a0f99fc39342f3,0xfcb3cb2e3c2f920d,0x61f5d277f367f335,0xf902dfa40df384f3,0xdf502df330e1df0c,0x802df8cf702df0c1,0x35f32ff02df8d1df,0x2512df2223443e23,0x6000230324d1df32,0x2df305d1df320036,0x12df336637d87f8b,0x223812df6d1df337,0x32cb3231e2446d6d,0x32247f22446d6d22,0x8f9b2df327d1df32,0x3cb1e36cf663c3fc,0x1121188113a12df3,0x43e247f32e231212,0x4b4b3332cb32e234,0xb30b34b0b3cb333,0xb0b1e34b66330e4b,0x222b442aa2022230,0x6fd12df222f12df2,0xcb33a672b2c12df6,0x200300393ab1df2b,0xb2b32b0b1df2b3e0,0xb9b9cf8332b0e0b4,0x4cb1dfacf4630dfc,0xf7a0df442b3e491f,0x334b4acf4b8f222d,0x8f0bdb1dfba0df46,0x2dfcbf90df772dfb,0x38c69b60b66acf42,0x2c2c3b3b66338c8c,0x2df692df6633cccc,0xb2c3e8f6a1df2c0a,0x33dc0b330b0b30e0,0xb0b331ecbdc0b30b,0xb4b2df890df0ecb0,0x30bdc0331e4bcbc,0xddc0b4440b002cb0,0xcfc001b1bdc0b0bb,0xcc31f1e040b4000c,0x22df33e72df31f33,0xb2c0b1a2df40bdb6,0xb0bdc2e0331fcc0d,0xb4b00330011b1e00,0xbd4dc0b0bbddc0e0,0x3ec0b4440b4922df,0xb3e1330011bdc0b3,0x44100010111]) (by decide +kernel)
def n38_d6_6 := decStates xRoots6 wBank 10 48 [0x3028aa2ec0a2a89b,0x41b9b6000061b9b,0x38db0003726c000,0x400122071b60f826,0x600e3640010c0e36,0x698001501c6d8121,0x46038db00084038,0x71b600094071b600,0x1180e34c001680,0x1c6d0000d81c6c8,0x200035038da0005b,0x18209b40004a071b,0x3cc0010ddc3680a0,0x4061287d0242c128,0x24bb00002124db06,0x14974000924d8042,0x4293ac110a4ba030,0x58340c8527583455,0x190a50b028190a4d,0x47a85279800010,0x30282926c1a0a4ab,0x1052658141497,0xa48b000020a4eb0,0x6d8141d0686d800,0x6c0a0d09b0080a0d,0x6d834ef1760d3ba5,0x4002489b00020248,0xc34156028d059]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_6 : LevelN true n38_T 6 n38_d6_6 := n38_g6 (decHints n38_P 532 [0x3b3e090230040b40,0x42c3b2b3b40b0beb,0x2dfec44cf81f81f4,0x2df3c1df4b22dfc2,0x2df671df52f00fe2,0xf2c3b00f3b81f4f2,0xccc332c2cd22df52,0xf4b4ba22df52f44c,0x1df52f2c1df52f52,0xdfc32df242df444c,0x43b090df5c1df132,0xb4e6980df2bfbf2b,0x3432df2b132df0e2,0xf1e40b0b6627f2b3,0x2b2b0b2b0b0b042d,0x732df8b342bbc1df,0xcc1df4bb30df3b2b,0xb2bcbcb332e4cbcb,0xcf2b2b4b444cbcb4,0xc1dfdc0dfcb3b2b7,0xf832df8b433b43bf,0xdf3b0b1d1df042d,0xb4b0e2b2e42b4bbd,0x448b1df2b2b4b4b2,0xbcb0bcb4e34b2e0b,0x2e42b4b330e4b0bc,0xb2b4b2b4b142df66,0xb0b444d1df2b334,0xb242df0e4b0b4e6,0xe0b666d1dfac0df,0x4b0bcb4b2e6bcf9b,0x1f01e6cbcb0bcb0e,0x62b0003b72df31f3,0xdf031e0209066300,0x6c3b6542df65c642,0xad1df842df942df4,0xc0c2bfb42df92f0b,0x662e40b0b40b69b1,0x5544e3fa42df4b4b,0xb1166c42df605566,0xe7b1b7b17b9b9,0xeb40beb00d42df9b,0xc4469b0000b40beb,0xbe42df04b4c5f0b6,0xb0b0059f0b055ebe,0xb0c0059f00b30440,0xf006cd1f000b01e0,0x606d42df099023d1,0x52df020404c42df0,0xf0059f0b004b4420,0xb04b69b072ff51d,0x91f496690440b36f,0x4491f0b3006c4d1f,0x2404696960634964,0xdcdb0b03030b44b4,0x52df452dfecec0b4,0xc06f952df752df43,0xdf0b33440b9bf0bd,0x40c9bf0b552df852,0xdf68b3b40b40c40b,0xb2e40b0b9b0b6162,0xb6162dff50df4b4,0x4b0b0e4b60b362df,0x88443cff50df334b,0x1febeb422e811144,0x881b288804489]) (by decide +kernel)
def n38_d6_7 := decStates xRoots6 wBank 10 48 [0x2008682cc1d1a0ba,0x30d4868203417,0x27c000486a33c090,0x45b8006111e188d4,0x3c00018a633c0230,0x1aa119e0014c4,0x10d000030185842c,0x30b0798120000c2c,0xc060150b0487,0x18e048000300a868,0x11c0531c0050c05,0xa638001380a6980,0x25014d6000120,0x99bc002700999e,0x3c0010c133780003,0x3102667800238266,0x4cf0000d04ccf000,0x1a0999a0025e09,0x6434000a9df33c0,0x180319c048000e8,0x633c0010c0633800,0x6580c868007900,0x31a40642c090,0x467812000d20321a,0x3c018cf0002a01,0x31960017a0319e0,0x40a0e80636c0009c,0x200c6d8000c80c65,0xb0005d018cb0c54,0xc8580097006032,0x200c0642c0004803,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_7 : LevelN true n38_T 6 n38_d6_7 := n38_g6 (decHints n38_P 313 [0x1b1b11b1551b6655,0x8462df8144880060,0x4488404088181b08,0x42511e8462df1858,0x2dfbbbbaa1e74b2b,0xdd2662df1ccb3366,0x62dfbbbb00fb9292,0xdfdd5b2dffcccfb7,0x80f80f2982df4aa2,0x80f3bb82df20225d,0xe23c1e25d5d862df,0x22cb3932277cb31,0x4244b4449b344224,0x3032df862df22004,0xcb3cb3334b4b334b,0xb69fb692b49b3433,0x3d62df4476132dff,0xb2df640df324bb9b,0xfb42982df2bb4dd8,0xf3faa82df0bc0df9,0xb242b0962dfe62df,0x222a62df00c62dfb,0x2b232dfb62df422b,0x2df680df4fb5af3a,0xdf661e092762df18,0x1e092332dfcc2f62,0x5af2432dfcc22b66,0xf702fb724a76fc4f,0x1e40040faf7074d6,0x4b4b444b448b4b22,0x4b4b444b44004440,0xc44b444b44004440,0x92df94f43b172df2,0xa22df4cc8b80f3ba,0x46f4b]) (by decide +kernel)
def n38_d6_8 := decStates xRoots6 wBank 10 48 [0x642c0028c030190b,0x7a031960f8000180,0x32c001940632c000,0x3a80c658002100c,0x188f00090018cf00,0x6698a0000c678100,0x83018cd00145018,0x6800010200321a00,0x642409000100190,0x603212000e8018,0x1000420190902400,0x1a048000900c8681,0x18cd02400080064,0x2000040321a00036,0x18ce00039018ce02,0x6d800f013e0004a0,0x40048c9d00003244,0x68146613a0012647,0xcf632c003309,0x228010140e8648a0,0xc8de0000207432,0x3c00054411bc6280,0x23c005188f000822,0x20001a0e99e0028e,0x74de024000081d45,0xda0e99c001e60,0x12c2780009c1d368,0x2018670ce6513c00,0x5a0283a030da000a,0x32061b405032061,0x200c0c46800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_8 : LevelN true n38_T 6 n38_d6_8 := n38_g6 (decHints n38_P 410 [0xc3cc8b2c50fb92df,0x2df42bd70dfcc8b2,0x8b3b3b42b4478fd9,0x3b42b4405fe92df4,0x3ff92df4442b3b44,0x44403b3b42b1e4b,0x15f0d23b3b42b440,0x4b4b21e04072df4b,0xaa3b42bb64b4b2,0x4fba2dfaa4b4b4ab,0x72b4b7292b2b4aba,0xfca2df3b3b4172df,0xfda2df42b4b444d4,0xb4b2b4b3b3b42be4,0xd2fea2df446a0df2,0x442b4b2b2b42b42b,0x2ffa2df8c4b0296f,0x2e4b23332a4b4bac,0x62df2b25d6bf42ab,0x1e0294b2b4b8c4bf,0xf532dfcc2272df66,0x4b66c8fbb2df4bc3,0xb43b94a74b4b8c2e,0x4ab2b4bebfd80df2,0xa44dd1df2b2b0e0b,0x2df472df22b3000a,0xb320221e0cb32263,0x3b2c2c3b3b441e0c,0x32322cb2e42c2c3b,0x2232236e231e220f,0x7b2df69f233e2fc3,0xed1dffb872df26f7,0x2df6732df6fbfb66,0xb3bbbbaa02663334,0x9e50df32244aa02c,0x77626669379f9772,0x906628b62200669f,0x6162df62020666,0x6832df6201e60,0x93669061e0dbcc66,0xf3932df666009fb6,0x3dba72df352df331,0x842df620661e031f,0x68b6600c42df0666,0x2dffd1df31fb22df,0xa6f7b0df58fc7]) (by decide +kernel)
def n38_d6_9 := decStates xRoots6 wBank 10 48 [0x1030da00003030da,0x2c0d0ec061f40504,0x30de000020780c4,0x400010061bc05010,0x7808030be0200c27,0x4800061bc188184,0x4da024000080c470,0x1a2599e00006f0,0x62278000484b33c0,0x1b4003c62199c003,0x1d4433680000c43,0x7791e003c84f00,0x30cce0002a490de0,0x26d0cea413c001ee,0x2819044da0283a04,0x8a3400032089b40,0x21044da0000200c,0xa2c0d0ec089f405,0x4044d6000020781,0x1bc0d1ea089ec050,0x20113780a02011,0x100897c040224f00,0x811470310449e0,0x66d0624f93c04800,0x3c002908f000752f,0x188e658005388e6,0x4c70240011ccf000,0x1a5619e0000423,0x452740000c6d32c0,0x188]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_9 : LevelN true n38_T 6 n38_d6_9 := n38_g6 (decHints n38_P 434 [0x1f31f6fc6cccc1e6,0x50003922df366333,0x2fdb2fb6d72dfa1f,0x72df31f323850dfb,0x2082df3db0622dfa,0xdba32dfc72dffc6,0xdf972df202f72df9,0x2df5c510db1e0522,0xdf1e0dbdb542dfd7,0x1df722df60fc6f62,0xc663081df082df0e,0xfc80df6980df6ccc,0xe50df22b6633c80d,0xe26625f9b02ba2df,0x3669066622262b61,0x2b662b666009fb69,0x633c80df2b62b6cc,0xc80df06662b6201e,0x6600062b6201e600,0xcc2182df226600aa,0x9b1e1df5af79625f,0xdb90291e0b77999b,0x9bbd0e9b39b3e0bd,0x29dbccfdb9b452df,0x9090293e0bd9b90,0x2df09b00942df9b2,0x2df9b60309f1e0d4,0xb482df3e1dfa1fc2,0x9bbd9b902998f8b2,0x82dfdb1c30df12e0,0x91bf2bdb2db2df35,0x29b3db3e0bd9b902,0x9bdb0dbbdccfbd9b,0xd482df8b9b2782df,0xdf909029db5e1dfb,0x3e0bd282df202682,0xd582df5b110db37f,0xcf3e0bddb9029dbb,0xbddb9bb6f782df0,0xdf09b008b8b2032e,0x606037e1df1e0c30,0xc6bbbb009fb96639,0x3b2c2ccccc66999f,0xdf8b6663cc2c2c3b,0x97338b679fbb4762,0xcc99fb79f3399977,0xb6631e49279299fc,0x42c2c332c2c3b3b8,0x1e04b4b20228b44]) (by decide +kernel)
def n38_d6_10 := decStates xRoots6 wBank 10 48 [0x2170d7000f7170cf,0x1a768eef28fa0000,0xa127c00034383,0x2151b600006151b6,0x7c002882a36c000f,0x631196003cc4,0xd2dc090006233c,0x699e000200699e1e,0xc0d32c005240,0x1a678000f01a678,0x702400034cf0ec00,0x6929b6f38000699,0xf0d70683c2dc000,0x6000041e1ae01014,0x7c007a09f008c82d,0x4f806649360024c4,0x49f5286127c0a184,0x7800090206780093,0xf0c41027c080409,0x1360014e47800a59,0x30080a09cd302827,0x10169b600004139a,0x26c020202d36c1a0,0x26d834169760405a,0x6c0a0b49b0080a0b,0x41564d8000105a6,0x28ab26c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_10 : LevelN true n38_T 6 n38_d6_10 := n38_g6 (decHints n38_P 310 [0x3f0bcb4a82df4f3f,0x2df2200dbdb0022d,0xda1df1e2642dfb8,0xc82df2442640df20,0xc32df4a6722b32df,0xdafcb43b2b68baaf,0x2b38bbaf42b2b69b,0xf667de1dfb30df3b,0xc3b3b2c2c80f830d,0x9fcb3bb45dcb32c2,0x73f80f219f9219f1,0xb62dfc82dfcbfa8f,0x90f443b3b630df8d,0x2aa2dfdd9b2df90f,0x50df372df22423bf,0xd2392df90f092dfe,0x192dfbb44640df25,0xdf42760df261f90f,0xb0b49cf68b90f292,0x5ee1dfcbf90df3b2,0x6748d6f662df6434,0x4b4b66fe1df5afa0,0x6a793397f6663b3b,0xbbbbaa9fb990f1df,0x4aad62dffb1e9cb6,0xb4440044e50dfcc4,0x44eb2df430044040,0x3004404044b40400,0xb0494b0044fb2df4,0xaf442e044b401e44,0xff4f8a1df4652df1,0xdfe22df972df282d,0x592df41f2f1df752,0xf0e0b4b4b1e0bf4f,0xdf492df552df852d,0xba52df2c8bf0b1f1,0xdf40b1e49cf39b40,0xdf9cf69b8bf0bd52,0x3f91f41f0b29fe52,0x59f00e0b2020b8,0x40b400b]) (by decide +kernel)
def n38_d6_11 := decStates xRoots6 wBank 10 48 [0x63a89b0cc5e3a8db,0x4ef49362f2984d8b,0x103a44c675349b1,0x6010101d1b601014,0x281a0e8db0203a26,0x50746d8341d1760,0x49b7a80a0e8db41c,0x2136188324d8100c,0x5d26c0a3c09b0c54,0x3d65d8622e936050,0x25389b029ec26c02,0x669800f68066981,0x4600cdb000840,0x201996000a0019b6,0x2c001280336c0025,0x40066d800090066,0x336c0800c9b008,0x1800940066d8002d,0x5000cd30004600cd,0x1b600004271b6000,0x86536c000083d,0x3c67800010846d80,0x35c4607897000120,0x91886780001120,0x48cf0ec00048cf00,0x4f800a791e048000,0x9f5400827dee020,0x7604]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_11 : LevelN true n38_T 6 n38_d6_11 := n38_g6 (decHints n38_P 379 [0xbb52df30b2e34cb,0xf40b41e00b323dcf,0xb00040b4db0bc52d,0xdf1afa72dfccfcb9,0xb0bdbdb53fdb752,0x2df852df4e0b4b4b,0x2dfec4db0bdbdb55,0xa52df2cebdb40b95,0xdfdb34b062df440b,0xb2020bdb0b0bd52,0xb00b0059f00b000b,0xbf52df0e0b1e00b0,0xbd52df40b444db0,0x1e00b0b00040b4db,0xf40b1e40b2c0b69b,0x300040b4db0b742d,0x434433cbcb4cb1e4,0x2af4433cbcb4cb1e,0x9cf433b2b8af2b4b,0xb0b6f1df892df2af,0x444b3b3b1e4cd3b2,0x2c80fc4fad42c2c4,0xf43b7f1dfb30df2c,0xdfa92df222dfca2d,0xf01fda2df3b3b862,0xadcb50f422dfb92d,0xf482df3394f80fad,0x2b5cfe22df0bc72d,0x4b4b1e0b93f4b0df,0xdf1af0b0b3b3b0b,0x468b330df0b86f4b,0xdf3b0b1cf1b0dfcb,0x9f2a0df9cf68b330,0xb42b4442c3b2b3b3,0x49b1df2b2b4b2af2,0xaf44b4f22df1e434,0xdf992df54f4b2af2,0xf1df9cf469b447b1,0x469bd81df2b2b0bb,0x78f2b2b0bcf1dfcb,0x2b0b49f822df468b,0x1dfeccb469b05f8b,0xbb2dfb3f2b2b0bef,0x94b0fa1df2fa2df9,0xb0004b02b002024b,0x9cb2df15f2bed464,0xade92df25f03276f,0x23aadf92df25d6bf,0x25f300aa20931e02,0xdc0bbddc0bbd3000,0xdc0b8b]) (by decide +kernel)
def n38_d6_12 := decStates xRoots6 wBank 10 48 [0x70005927c004a49f,0x622fbe02fbde0513,0x2048c75285f7,0x2189d24d804f9176,0x340a0349d0680d2b,0x1881a4e8000101a6,0x4003e0dd001f3274,0x21b200004419ba04,0x8194640006df,0x10e801a32048,0x200d190001b00cd9,0x10848c8120000,0x3340000884354090,0x2000946e8120012a,0x20dd02400048cd02,0x1036041ba0d8340,0x402020dd06c08274,0x50366e8120413a04,0x1b3740a06c9d0080,0x3e000366e800010,0x10005a374001649d,0x46e980000046e81,0x2081153d0000,0x66e000018b66d012,0x78007d49e0000216,0x5d0621c93c050724,0xdf6368e90e4,0x2604f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_12 : LevelN true n38_T 6 n38_d6_12 := n38_g6 (decHints n38_P 411 [0xda0ff1dfbd3b4373,0x4072dfee0df739b0,0xbd49b0da0002df3b,0x600060b620db0ec4,0x66000b366000b0b6,0x2df0026bf021e029,0x8eb38b1e0d32dfa9,0xb0dbdb3e00b0b40b,0xf0db00dbdb0007fd,0x461f020200900007,0xe32dfa8f0003a2df,0xb0007f5bf003bf00,0xb4b0007f0db00dbd,0x762df6633cb60b64,0x3cb3a4f0b402df66,0x3152df252df3330b,0xdf052df330e4b0b3,0x4fa0df63e6f0b502,0xb34b3d4f0b602df,0xf330e4b0b33cbcb3,0xb702df0b0dffa0d,0xb802dffa0df3e4f,0x4422cb31e2323d2f,0x445d76f1e4b443e2,0xdff32dfda2df4dbf,0xb2296f5d442dfea2,0x82dfd8fba1df38c0,0xfe02df8c0bf72df6,0x4b0e0bd8f1b2df51,0xb2277f0b2df8c0b,0x82df782df4b4becf,0xf9d0dff02df8c0b0,0xdf4b0b8c1e0bb91d,0x40f2261f0b84f9d0,0xb3cb33cb339b40f,0xcb339becf0b23cb3,0x9bc2fa0f51f0b35f,0xb39b5e367fcb3cb3,0x33cb3cb3cb339b39,0x2b2df212dfee0df3,0xf334a1dfee0df13f,0x12df61f0b2cf042d,0xb42b1e43664b3cb4,0x4422324433da0df2,0x2e234422142df322,0x60b620441e2512df,0xdbdb1e0db366000,0x4b1e436600fcdb3e,0xb4433da0dfda0df4,0x6633cb60b64b4]) (by decide +kernel)
def n38_d6_13 := decStates xRoots6 wBank 10 22 [0x30d4da0ec001b4ce,0x3c000941a9bc0000,0x3537800008353,0x6d000018a46d03e,0x257dcda0002704,0x19b41d800139b40,0x82537800094,0x3f04f03e0004a6f,0x2094d6001312780,0x1b801014291b8000,0x209c103c00000852,0x208a004668207a00,0x801045002028200,0x36129b800004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_13 : LevelN true n38_T 6 n38_d6_13 := n38_g6 (decHints n38_P 350 [0x667763668b64b633,0xdf8a0df60b64b4b,0x9bfb3612df66338a,0xf61df0b712df8c66,0x8c6242df67d87f7d,0xb4cb4e43463812df,0xfb2df24644433cbc,0x422244b44b6621e4,0xb2e64b4b9b634b4,0x63363562df6262df,0x664b64b8b34b660b,0x333668b6362df0b6,0xb2e64b4b34b69666,0xdfcb636633cbcb60,0x3feaf0b69b6cf690,0x9ba12dfcb6cbc8fc,0xb6664b4b3334b636,0x64b4b34b6633cb6c,0x4b1e366338c60b66,0xdf8c0e4b8c4b8c2e,0xf690df88f4bfbdb2,0x1e2cb32232333a1d,0x422cb31e232e21e4,0x89e15c11e8443e24,0x8462df2e8321df2e,0xf2e4eb2df41e242e,0x18117b1111e4fb2d,0xb1127b3121217b88,0xdf24222324232e27,0x244b1e220f324eb2,0x72724232e2322422,0x2224fb2df2462f32,0x234e24b472722fc3,0xb34bcb30b3cb333,0x330e4b0b333]) (by decide +kernel)
def n38_d6 : List (List Nat) := (((n38_d6_0 ++ (n38_d6_1 ++ n38_d6_2)) ++ ((n38_d6_3 ++ n38_d6_4) ++ (n38_d6_5 ++ n38_d6_6))) ++ ((n38_d6_7 ++ (n38_d6_8 ++ n38_d6_9)) ++ ((n38_d6_10 ++ n38_d6_11) ++ (n38_d6_12 ++ n38_d6_13))))
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := (LevelN_append (LevelN_append (LevelN_append n38_l6_0 (LevelN_append n38_l6_1 n38_l6_2)) (LevelN_append (LevelN_append n38_l6_3 n38_l6_4) (LevelN_append n38_l6_5 n38_l6_6))) (LevelN_append (LevelN_append n38_l6_7 (LevelN_append n38_l6_8 n38_l6_9)) (LevelN_append (LevelN_append n38_l6_10 n38_l6_11) (LevelN_append n38_l6_12 n38_l6_13))))
def n38_x6 := toC16 n38_d6
set_option maxHeartbeats 0 in
theorem n38_len6 : 646 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 646) (nx := n38_x6) hs n38_cfg n38_l6 n38_len6 rfl
def n38_d7_0 := decStates xRoots6 wBank 10 48 [0x7001f927c002749f,0x85c6782c1713,0xb8cd000130b8dd0,0x600006171b60000c,0x20b8dd0782e27,0x2893e00020289be0,0xdf00036058df000,0x38900b13e000900b,0x1058cf00048058d,0x1be000020b18e000,0x181633c0004c16,0x2c4f8001c02c6f80,0x37c004c81637c380,0x182c6d8001502c,0x58d70003d058db00,0x40b1be0003c0,0x4004cc9f07c1627c,0x10164f800010166f,0x1f02c5f0000b27c0,0x80e67800fd1,0x180733c6a01cbf,0x220397c0600e5f00,0x114072f49f01cbe0,0x60800e5f8d20396e,0x3c5d01cbb064072e,0x678140393e0d00e5,0x201c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_0 : LevelN true n38_T 7 n38_d7_0 := n38_g7 (decHints n38_P 1598 [0x430e3b34f0f37667,0xbbb3aaa3bb22339c,0xcb3cb311f2b2233b,0x4663333f2b3332b3,0x369c460e3b6446fb,0x69bbbbb6aaa6bb96,0xcb6fb2b69b69b31e,0xe2000f2b26633cb6,0xe2b2222b32e2005,0x2df2209e2442b242,0x2722df327cd02213,0x2df320e3b1e2772,0x2dbf220712df0224,0x4422221f1e2130df,0xf1f2e201f2222b24,0xbab2b222230df34f,0xeab0b0eab7c2df0,0xb2e4220b0babab0b,0xfab244f1f2b2b0e0,0x44abab4abab4fb0d,0xeab24ab24ab44ab,0x48c242fb22b0c0df,0x4442ab221f262f22,0x41e2bfb222b42b8c,0xdf4b42b13f48c42,0x793df64422b24b6a,0x449a0df1e48b8b44,0x3df344f53df653df,0xc2c40e3b42c2b455,0x4440b1e442f2b2b2,0x630df2b42b413f2b,0x4b4e24434f2b2b4b,0x4b4b32e20663df02,0xe24b22b9e2e1f4b2,0x2583df5e2893df31,0xf224422fb2225d22,0xe24b244220b0df42,0x21f3e223f0b201f3,0xb71e64b68b0b7644,0xb2b4477472b4ab62,0xbb6630039c42b0e3,0xb7af4b2b4b2bbbaa,0xb06f03f0e2b662b2,0x665f2b644f2b85f2,0x1df6675f2b330e2b,0x92f2b00404ad34fb,0xcd00b8c232df28f2,0x33210df2b03cb33,0xcd03000333332df,0xdf0b2b3e03022e02,0xb2b000b2b2b4b432,0xb18f1e0b4b2b2e32,0x733760f60f3332b0,0x330e3b3323de1df2,0xb56f08f0033302df,0x2328f12f3e303032,0xdf0c1f2b03cb2e32,0x337360ff5fe5f210,0xf33f3ee1df95f373,0x2b63f33d00df3338,0xfd5f9b339b74fc1f,0xdf3cbcb314f24f64,0xb2e39b39b332b210,0x2be0f3cbcb339b39,0xdfcb3cb4af3b1f2b,0x34d140df0b8c2d00,0x51df4b1ff70df29b,0xd4dc70df28c2df26,0x11f4a2df47fbfb74,0xf4e7f0e3bd70df44,0x5f2b2b224b4b1b2d,0xf2b22b22333256fc,0x3df4b224bd70df02,0xf22bc70df4248c41,0x2223afe0f0b82f32,0xf70df2420ba5fa2f,0x8c34f0f7e2002244,0x38f2c70df2b02424,0xf4b613df713df433,0xb2b22b39b780dff0,0xdf4366395fc70df2,0xc2b333fcf3343513,0x2b32f2c2c30e3b32,0x333cbcb3cb302f2b,0x3663334af2b3330b,0xb3333b3343613df4,0x9c2b33480df2b342,0xcb3cb3e7f2b2ba5f,0xb3363f2b3330b333,0xb2b0b3e30b3a2e34,0xf2b30b3cb30b34b2,0xb263df6c3233210d,0x12fcb3239b1d04b4,0x33356f2b2b72f,0x6e022000a03e2f03,0x813df476673e0c1f,0x39c49b0e3b9b449b,0xb2266bbaabb66377,0x9b002b9b2b9b36f2,0x4b0163df6c32669b,0x2c71dff7f2b1d00b,0x71df00fb8f00f88f,0x216f2b0017fb2f08,0x71df0571df00fb5f,0xd04e0df04bc017f8,0x4f090051f0990291,0xf000f200200025,0x5e000f081f004bf0,0x3f0003e0df0006af,0x3b2b443f0f476674,0x2b4ab02b39c42b0e,0xbbbb2baaa2bbb003,0xb961df22b22b92b9,0x2b2be8f2b00f53f2,0xb0bf2b2b00f2b81f,0x8f0e2b02b0971df2,0x92b2b92b2b48f2b5,0xf81f2b22bf61df2,0xdf02b671df00f2b0,0xbb2b971df0bf0b71,0xbb4e0df2b03e0df0,0xf981f929eaf2bb,0xf281f290099009,0x41f203e0df022002,0x3e0df00f81f0000f,0xf03e0df000f81f00,0x73e0df26f003e0d,0x3b04207706993df6,0xf00bc0b0009c400e,0xb1e00b0b2020b71,0x7700822df307000,0x3d0039f300e3b002,0x67f212df00cdcd00,0x6c020d4f2009090,0x9b3f00d000560df,0xf0560df2bf2a6f20,0x2df658b7556b7524,0xffb272298f83f048,0x3b24ac2277223c2d,0x4d4d1e2ba2df420e,0xf00298f2969f4b24,0x22f6f02226c24c0d,0xdf1bf2b6f20d2a7f,0x5c5c05207904c0,0x7e2dfdb06663e055,0x9000c6fdb0dbdb00,0xe07b100e5b01209d,0x29303dfdb009b33,0xdb00fcdb000fc029,0x7b2059000d3fdb00,0xb9b3e07b7b00e5b0,0xfcdb00503dfdb009,0x113df22e0d6fdb0,0xb002022e03df4b6e,0x7e2213df1e200dbd,0x56b6b522081dffaf,0xf4f033df485b6b5,0x207b7b055507b93f,0xdf0b04443e03b6c0,0x94fdb0dbdb00c43,0xc0207b7b055507b0,0x53df0b04443e00c6,0xd81dfdb0dbdb000,0x1e06b3e0873df22e,0xdf31e0a3fdb0dbdb,0x4973df20fd900a93,0xf43df400ecec0,0xb00dbdb003e0dfdb,0xe0a73df22e0a3f0d,0x41d1d0a00573df1,0xc6f0900d3f099029,0x1f0d1f2e4f020002,0x78fd1f06c0094f0d,0xa3f73f0015f00d1f,0x43f16f00]) (by decide +kernel)
def n38_d7_1 := decStates xRoots6 wBank 10 48 [0x70000723c3101c9f,0x7c0680e5e8240396,0x27c0a0909f0e4072,0xfd93e120be01048,0x18de000013e4cf00,0x3319e9a0fe0003c6,0xcf034662f400004,0xa1b1ba000021b,0x362f40000c3636c0,0x1ba000201b1ba068,0x78773740900036,0x47896e000ee4e80,0x2dd511fc61544bf0,0x25b8005493e00952,0x3c000144835c022a,0x80906f800030906,0x9f00003120db000,0x7800fe0906783c24,0x2120d70ec00120d,0x19e0f800241ae000,0x140131c0001401,0x267804028027a80,0x32004cf000130,0x20099e01064009ea,0x4f6030012f80007,0x960099e010180,0x2044013d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_1 : LevelN true n38_T 7 n38_d7_1 := n38_g7 (decHints n38_P 1664 [0x503df900b93df900,0x773dfdc00b73df20,0xbb0d000053df0b00,0xa3f0db00dbdb00,0xacd4f2d6f90d8f90,0xd81dfd1f0d1f6c0,0xb0bbbb0d0d03df6f,0x6c92993f2a3f73fb,0x4f9a4f99009d1f6c,0xe6f22002d1f26c2b,0xc00d1fa7f21f2d2f,0x1f6cd1f6c05fd1f6,0xb1e021e056f0b3fd,0xe0f6fdb0dbdb3e06,0xb000873df3e06b22,0xfdb0dbdb00b73dfd,0xdffc05206b9000d4,0xdb06663e05500c93,0x8fdb0dbdb00b93df,0xb440d20f4933900d,0x4e43df4db0eecd,0x11df9db90b0b001d,0xfdb4a1df20f20d2c,0xcc2fdbdcdbdc5a1d,0xdcfbc0b00d00dbcb,0xbb40d0d0dbdb00b0,0x990290db1d0bc00,0x2f91df09007bf,0xbf06a1df03a1df02,0xecf5e096f0dc009,0xf29dbc11df90bc00,0xdcda1dfdcdb20d20,0xbc0d000d8bf8a1df,0xd9dc92987f2bcdcf,0x1df2dc290099009b,0xc00c8f20022002e9,0x661e0bcbc00bcbcd,0x69c460e3b644624,0x209660269b060b6,0x2070776600060b62,0x77f1df300e3b0020,0x770277079b0cd077,0x308b3207302e7266,0xb1df34b3990df33,0xe4b0b34b368f34b,0xc3f39333cb30b2e3,0x5516b3e30b3fa1df,0xc0ceb6b026b6b05,0x11213bbbb01110eb,0x374c1e0f8f303101,0x4c0033b3b03c070,0x441e0cbf2035f0cd,0xdfabf23b1df2009,0x2e0113df20d5f096,0xcbfdb000dbdb00db,0xc070374c00aaa1e0,0x12df04c0033b3b03,0x41e07b1df2035f04,0xf26b1df020009234,0xf2028f0350df5b1d,0x3203244321e0ac2d,0xd4e48b464441e0cb,0xdf40e3b440b42b41,0x44b33e43853dfd30,0xf2b0dfd30df4ad3e,0x2e020445b1dfd30d,0xfdb0dbdb008811db,0x9939397474007b1d,0xf306f1e3939221e4,0xb0b5dab44339325,0x4bab683df76f0eab,0x4b4b76f76f4b4b33,0x4ab1e4336b1df76f,0x34b4b2234ba0f34b,0x434368f33cb1df33,0x90df32233cb30b33,0x341e3230b29b1df7,0xab4ab24ab22e49b4,0x34334ab24ab240b4,0x243229b39b30b322,0x1df0b40bbb1df434,0x90dfcb42790df4ab,0xdf22790df2223237,0x88111e8114448b1,0xeb1df1e01100114b,0x886b10113e0db1df,0xeb0c0ceb86b6b86b,0x3101103bbbb01110,0x51aa171115aaa500,0x4cf30310111025,0x6643b3b447747467,0xf32020660aa03030,0x811888664cf3e025,0x5501110106b8551e,0x423223e0310101e1,0xb1e22b200322321e,0x73224ab1e23224b4,0xb4228b2df22472fb,0x21e04b22243b3b4a,0x74b2224b4b24b223,0xb660b93823df6606,0xb0b43b3b440b4b48,0xcdcd2e0b1e4b2e32,0xd20df370df0b30b3,0x2023331e0a302033,0x203031e03030020,0x270df00a0030302,0x300032e00b320203,0x98c0bf50df9b367,0x4b0ab0001e4004,0x2024b020029470df,0x4b002b2e04b4b00,0xa00270df000b0,0xb00b1e00b0b202,0x7327431e23c23c00,0x323233c223b3b300,0x332230227f022322,0x32f82df3c22323cb,0x32b7f232cb2e29b2,0x23234c27f2723273,0x9b32233f3022df23,0x232cb239b39b1e32,0xb7c1df3fbf28c1df,0x8881110250dfcb3c,0x11c117b011130110,0xf00027f32e01c11c,0x40e30df492df8d1d,0x92df992df2d1df34,0x40dff3fcc1dfa7fb,0x922df34d1df744d1,0x130df8cf77bc1df3,0x2df0fc1df333b3b3,0x7d22aaf3dc1df081,0xf28cf2fbf0d1df7d,0xf1d1df340df7cff1,0x2f8f202d2df220b1,0xb3b2777244772272,0xf20cf2206cf02233,0x23e7277e1df2512d,0x28328b322e3f2273,0x11132111e821e181,0x2e2312121117217b,0x93d2df01e722e3f3,0x33b3b32392706677,0x7770737279393777,0x21b5115398b3393,0x113660111051151b,0xd1df301101310110,0x1b111b001b1100a,0x170911db0111b1b0,0x3cfdb4e0dbdb1e01,0x30d50df3fd1df000,0x677b4fbe2df7339b,0x3b3b3230f1df2736,0xe1df330a12df0333,0x3ebf773732e73770,0xb001b0932b8b8b1e,0x7b7b707071b00e1,0x1e1df00e7b0929db,0xfcdb008b08b7b0,0x3e1dfdb0070709f,0x37fdb008f0df9b0,0]) (by decide +kernel)
def n38_d7_2 := decStates xRoots6 wBank 10 48 [0x7004b7000ac004cf,0x2678001f0026798,0x845004f5000450,0x20099e000700099e,0x4bf0f0012dc0003,0x7b80008002679900,0x427004bb00810004,0x1832009769c8025d,0x5d004bb00819004f,0x26780001802658,0x700804004e70001e,0x100026792a0095,0x280127c1a004af0,0x20093e000040099e,0x4cf0ec00004cf0c,0xf8000099e048000,0x1a004e7258012dc,0x98e01014009ae01,0x1f0000131c000080,0x27a804068027a8,0x12f839004be00810,0x506791e0097c2900,0x27c004d49f0001e2,0x600006279b6003fa,0x8aa2ec0000c7236,0x1497601032149f60,0x201a0bb0a47b008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_2 : LevelN true n38_T 7 n38_d7_2 := n38_g7 (decHints n38_P 2017 [0x66779c03df777077,0x293231e707372707,0x397aa7a77733b3b3,0x1e81255398b33939,0x11c1aa1101113211,0x3c22ac1e20cf321c,0x2727a22df237443c,0xf2ac2233b3b20023,0xb320027d1df2612d,0x43c3c2020ac2232c,0x4f2727b22df2374,0xaaa3c3c33b3b2002,0x7d1df2740df2ac22,0xfcc1df2209e1df02,0x1b1b14f2260df9a,0x12d22df2100882,0x1dfdb2e0dbdb2e02,0x220d2045f220009e,0x73724442e2313df2,0xf02233b3b1e297f2,0xc7f2ac1df220d12d,0xf40dfdaf22baf222,0xdd2c03df2e0f222,0xf223c2d4f20cbf2,0xdf2c0f222660df29,0xdf02002dd2737f13,0x3b3b22d1df220222,0x40df2ac22aaa23c3,0x4f2660dffe1df327,0xddf4fb13df5157b6,0x1717b17b4e17b111,0xf304f1c11c1aa117,0xdfa1921512331f1d,0x3093fc13df272f1,0x727277746772f1df,0x2df386f7731e7273,0xf1df3333b3b33332,0x375f329f34cf0301,0x723df088138af8b3,0xb55515b86f777128,0x5b115b80285b5b7,0x118b117b13440111,0xf1df301101310110,0x287b17b55511006,0x134401110eb11eb8,0x1310110118b117b,0x81551007f1df3011,0x4401110eb11eb802,0x3011013101e10113,0x8001e800811005cf,0x1e1df07b114b0118,0xe0dbdb0006c1107b,0x80281551001cfdb4,0x1134401110eb11eb,0x39f301101310110,0xffe1dfabf8b338b0,0xdf39af05f2bfe13d,0xdf0e3b32ccd2cbf1,0x8b32c32cd20dfd20,0x38b38b338b3e38b3,0x334c1dfcf1df338b,0xdf35b1df002df49f,0xcf34fef1dfdaf7c1,0xb5c1df33102df337,0x4af3cafff1df30e3,0x3cdb3ff13dfd20df,0x2df3373030360fbb,0x2df32cf2333737c2,0x223bbf38b1df3242,0xd00df33cb33b33b3,0xaa11e0384f77f000,0x11c11c2e177b111,0xa86b8a0080080001,0xb0a0adbdb20094b0,0x7266a7a77702700d,0xf03200220730702e,0x78b33b03b03b6f1d,0x73df2009b09b3077,0x2009a06b0a1e08,0x67fdb00a0adbdb,0xf400973df2049030,0xb0db40040ec4f2,0xe0ed000dbdb20090,0xa73df200067f0db1,0x2341da4c00a0a2e0,0xad1df03707079009,0x2522df0227f02002,0xb03b5cf036c0089f,0xbbf0089f49f3b03,0xf0067f212df0012f,0x3df2009090026f58,0xb0dc0e03df200b7,0xdb2009000b00d000,0xf370067f0db3e0db,0x9b0306677a4f023d,0x366f3733e7373737,0x38b8b3335d1df232,0x2b3b33b33b502df3,0xc1df3030e02df333,0xa6f123df3b1df773,0xdf048d5d5dd2fe6f,0xf02dfbb408d8d740,0x2dff12df37372b2b,0xc1df6b1df622df52,0xf8cfc7f8cf2baf28,0xf702df3130dfef1d,0x3b130df3b33b602d,0x3f2b3acf2b032b2b,0xe2fe2f1e022203,0x7079009bb00a0a0,0x20022002dd1df037,0x74fff1df57f0074f,0x3b03b03b802df03,0x3000c1f2b084f77f,0x3011a8aa2e805510,0xa1a13101101e121,0x9f09290012e06cf3,0xdb000dbdb2e02000,0x4b1e4004091e047f,0xe1df092900bc0004,0xb0ed1e0dbdb02003,0x2df209094e047f0d,0x89f06c09e1df2022,0x6f2bbf0ed0a00a00,0x6c6c9e3f29322df8,0x93cf9700737f79fc,0xc289f26c2ebf966f,0x2622dff12df227fa,0x1cf89f0d1df01f,0xf6c002df89f89f6c,0x47fc12df89f6c89,0x90048f6afb2facf,0x2b074f057f020209,0xa0084f77f0220df,0x74f957f9298af2a0,0x75e1df792b92b9,0x274f257f2ed1df97,0xf20acf021d1df22b,0x7f2b2bcaf74f6d1d,0x7f00902df74f74f5,0x9c1fd00df2b74f5,0x11db2e09f0df020,0xfdb2e0dbdb1e0100,0xb888193e1200222d,0x113191192e133111,0x3939993191911179,0xb021b155133322df,0x113660111051151,0x822df30110131011,0x6d81181551822800,0x1c11c3e123442111,0xd6da22df36d116d1,0x16d8118155182286,0x2e1d22df12344211,0x22df36d116d1316d,0xe3a360f4b4b6d6db,0xb33fa1df33032df6,0x39b1df34bf22df34,0xdf330b2e34b0b34b,0x47667330b30b3210,0x37706643b3b4402,0xf50df32020660aa,0x667663c1df1e0300,0xab00043b3b440247,0x4b2020300aaa0034,0xf64404b002b0004b,0x3df3e48b8b44d93d,0xb453df344063df75,0x2c40e3b42c3b42b3,0x40b44832df2e462c,0x2df4732df8b0df44,0x630df630df44b463,0x3663444c1df8b0df,0x2b3b443343323df4,0x32c2c30e3b32c3b3,0xe90df44632df3663,0xbcb3cb33434932df,0xc1dfe90df3330b3c,0xdf6c01ceb8880445,0xb18b07b1b1b11673,0x88111818d42df017,0xf003b3b00e42df00,0x1e09cf40459f052d,0xf86c8857b2d001c1,0x2df4d62df91fc62d,0x1f000c1c6c99f0e6,0x153df762df882d09,0xb5a62df07b1b1b11,0x11181811962df057,0x72df000f62df0088,0xdf272df00d7f0000,0xf472df009c404172,0x91f87b557b00372d,0x9c9c0eeb1001899f,0x515181b589c91f44,0x18085456557b557b,0x141010148482808,0x9c44572df9cd7f9c,0xb5b7b550c5b7b9c0,0x2df1e5151b566555,0xb5510e1b85811bf7,0x60545657b7b557b7]) (by decide +kernel)
def n38_d7_3 := decStates xRoots6 wBank 10 48 [0x627c005489f1a07b,0x7e0000c3519e003f,0x298bf3087f0486a2,0x6002844f94c3f80c,0x48582dc000185833,0x980a6f814ff93e0,0x4b700006014cf000,0x38000e80a6ba8602,0x1880533c47014b,0x6029b61380a598,0x527c000780535c00,0x6e04800029be0500,0x20014d7048052,0x4029ba01014029ba,0x4c9f0013627c0000,0x6f0000e8266f800a,0x3504cdf000c304c,0x199e000b8099be00,0x401337c003dc1,0x266f800018266d8,0x70002004cdf0004a,0x99be00004099b,0x3741f0001337c3b0,0x1a8266f01200026,0x18be0001d018cf00,0x678002580c678180,0x69018cf000cb018,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_3 : LevelN true n38_T 7 n38_d7_3 := n38_g7 (decHints n38_P 1291 [0x8532df91f87b557b,0x1f449c9c0eeb1001,0x188b1b182df589c9,0x57b57bf72df5158b,0x2df18082df085456,0x848e72df288b08d7,0xb448b8b014101014,0xb63643b3b4966608,0x33dfdd6aaa660b62,0xfb3369b69b21e621,0xdf1e633cb6cb6fb,0x6360643b3b42b6ec,0xb64b4bfc0df7d60b,0xb41e727766338c60,0x44d4b3bf22fb43b3,0xf6698fccf1e7274b,0xbccf7b8bccfb282d,0xb0c0ceb87786b556,0x2df3bbbb3115aa5e,0x4f111c11c1c1e168,0x1bdd1b533582df30,0x25551b6b782df21b,0x6beb0c0ceb1b96b,0x1b0bbbbb91b1b6b0,0x6379979ffb9fc1b9,0x4a0f4b37736e93df,0xf810df3223343b3b,0xe3cb30b34b4b2245,0xb44c227fb274c221,0xf35e2424b3c243b3,0x6c0dfa82df2b82d,0xc82df1e2213df220,0x43341d2e322462df,0x30b3343420f0033e,0xf3f22032320f0bcb,0x640df4329b3892df,0xfb274c22aaa22fbf,0x1f24b4443b3b4227,0xfb24222292df2e21,0xfd82df44219f2424,0x7b21213c124b1c0d,0x321c11c1233e81e1,0x72274777222f82df,0x34b3444334223393,0x39b3322092dfdd33,0x133cb3cb3fbfb39b,0xc133111e81e11b2e,0x2333092df3dd1c11,0x22323222323a2e23,0x123cb32343ac7e23,0x5e17e85e12e8183e,0x2df442e8d72dfee8,0x43341d336631e419,0xf30e3b330b32b344,0xf343433913df830d,0xb3cb344d82df830d,0xdf830df3334b3cbc,0xb243ab324b3447c1,0x43433392df1e3232,0x2cb3cb3444b4b223,0x232333b7fb7f32,0x3220024423444324,0x322cb34400230404,0x3a13df5d225d1e24,0x38c1dfcb319f2230,0xf221e8111e200422,0xdf20f224b8820f20,0x233e200727222292,0x24192df2422449b3,0x232232229b22a1f3,0xe0cb30300301d020,0xa0202322e032e031,0xcb3000300302032,0x67031e027f2e031e,0x34443b3b4420476,0x443245f22aaa2223,0x1df2e2322cb34422,0x43b3b466766744ac,0x662aa229b20b4772,0x96661e2a1f9b2200,0xb792dff3ffb7669,0x92e0b2b0bec0df7d,0xb4f2df7d0e0b9b9,0x8c0e0b4b4b0b4b0b,0xd60b5af0bbc1df7d,0x3df20b309b3fb77,0xdc1df492df140dff,0xdffb0b0bfbfb0b0b,0x49c0df40ba40b4f2,0xe4f03df0b20f0b1e,0x40b4440b44a92df1,0xf0b7d47667760b44,0xb0b60a3df60b0b85,0xdf343b3b42b0b8b8,0xb40b0b2e430b953,0xf90df0e0b4b4b0b4,0x3df447cff3ff90df,0xf20f300b783df91a,0x660b764140dffc1d,0x5d92a3df8c0bfb9b,0xf7d4f0f003013df0,0xf0b0d1df8c0b592d,0x7ffb76a7ff3f961d,0x93a3df8c0bac0df9,0xf692df7d413df20f,0xdf1d1df8c0b452d,0x1e0b783df0b0b414,0xe0baab0b9c0df2b,0xb2b0b8cf2b2b0b2b,0x4b0b77d0b2b2bab0,0xb30b1a3df360b0b6,0xb0b4b0b0bfbfb0e0,0xdf0d0df8c0e0b4b4,0x2f2df92fbfb0b4d1,0x997772279f9782df,0x43b3b44fbfb47266,0x7274bfb7b2df4b77,0xd92df0efb777278b,0x51b051b1b58bccfb,0x6fb1b1b100151b1b,0xb2fb1b20e1b01b26,0xfab2b24b22e92dff,0x4fce2df7749b9b5a,0x9b2df4b2b474b66b,0x24b43b3b4ab42b4b,0xb7fb774b770a2df2,0x2771e8b4b2b2b774,0x7fb27722766222e7,0x2ab1e243b3b47aa7,0x228bcc21a2df45af,0x427fb732e23c3c3d,0x40df42243b3b44aa,0xa2df23a2df22ab21,0x3c0df2]) (by decide +kernel)
def n38_d7_4 := decStates xRoots6 wBank 10 48 [0x70f0062fc62018af,0x1e3080c5797a0317,0x9c062ec00040063,0x62e80c5d83203176,0x780633c0000c0632,0x678000900c678000,0x41a018af00020018,0x40319e0500c4f,0x18cf0c40627c0,0x19e048000319e1d8,0x2040063f41f00006,0xc5f0120000c6680,0x2449f000ee27c390,0x6660fa011985e800,0x78003d88f0013727,0xe8647a0000e8646,0xdd000030c8db008,0x4191ba0101419,0x461fc3b000323780,0x1bc004004fa8e3fa,0x11c1d33c0012c1d,0x60e9b60683a5f80,0x74df0281d27c000,0x6010140e9ae04800,0x341d2f8000081d35,0x1003a6f04e0e9743,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_4 : LevelN true n38_T 7 n38_d7_4 := n38_g7 (decHints n38_P 1775 [0x220f1221a16b1a22,0x7b520f20f4b22a2a,0xb5a8f78f4f11706b,0x51b3bf83f11706b7,0x4b7a7aa56b5a7775,0x3dfa7a1e728b1b4b,0x2474747774693fe2,0xbb2dfabbcf774b77,0xbfb22a8f43b3b4ab,0x555b8bcc4b44ffb4,0x881001eb88eb805b,0x22e808881b2881e4,0x447a2df4248e72df,0x1eb88eb801b551b,0x2482888081e48810,0xeb801b551b445bf4,0x8081e4881001eb88,0x8b44ba2df4248288,0xca2df40e3b8bcccc,0xfa82df42cf90df2c,0xf05f1bfa53dfda2d,0x2c42c3a0df4b2a2d,0xc8b48bcc448bcc44,0xf444b8bcc8bcc8bc,0xa2df44732df4cb2d,0x4db2df4b4d82df4e,0x32df4fa2df44b13f,0xb02f0b2df4b0e3b9,0xa7fab4b24b4b60f4,0x332b3f563df40d4b,0x74b74c2df4bfb723,0xb4b41c2df4b4b44b,0xb43b44b24b20e4ba,0xb4b222d70df0e4b3,0xad2c4f002ccf2924,0xf210f23c2f6f01e2,0xdfa4a422fb727210,0xfda2df3b43b42fb2,0x774c70df2ab22c4,0x7fb2721e72661e20,0xdf2420c2df242422,0x78bcc3b23b43b7a2,0xa200200236f24b7,0xfb01df220a0aa06b,0x23292269f4b2b01d,0x20d2320024ec2400,0x22a01df07f040444,0x73df02002269f24b,0xcf42a4c02a0a2205,0x2df2fb72727fb22b,0x4422c2df222424e9,0x2df3b23b43b5bf24,0xf4b224b442c0dfea,0x2df29241f53f2269,0xb20022dc20b00248,0xfaa2df0201e20d20,0xfb2269f24b22942d,0x24d66a4f963df777,0x74b1e7fb8b74b724,0x8bccfb4fb42b2b4b,0xb3b43b2b2dffb41e,0x5d772fb25b2df3b8,0x4abab2e6fa63dfab,0x2dfabbb44aaba4d4,0x4bab4b7fb7ab2bbb,0x19fab2c2dfab4bab,0x4b4d4babab4abab4,0xb4b3b43b6bf4b40e,0x2321e044211f24b3,0xb727272bb04e2f02,0xdf242422bf92df2f,0xb4b2df24b70df0b2,0xdf1e24b23b23b43,0xcf71b1197b7b12d7,0xb2b282df1a2df2bb,0xb2dfb82df4b8c8c4,0xa2dfd2fb6f883dff,0xabab2b0c0df2b4b3,0x2b8c2baab2ba5d4b,0xd92df2b0c2df2b4b,0xdf4b8c4b8c4b5e2b,0x4b5a0df4b2b2bdb2,0x5a0df4b2b2beb2df,0x4b2b2b4b4b2b2b4b,0x1b51b01b551b0eab,0x266fb1b1b100151b,0xffb2fb1b20e1b01b,0x6ec0df6fb7223c2d,0xb300343b3b46674b,0xe4b664b4aa4d4770,0xb2bfb7d4b4b7dfb0,0x7dccac0dfccfbfb2,0x4007667665d1df7d,0x224320b400243b3b,0xdf0222b00442aaa,0x22552df6c2df20f8,0x2d80df6d1df2e24b,0x17b7b1111e83e17b,0x11c11c1c1811182e,0x4049c2df32e0881c,0x1181181e17b10003,0xe181182443200288,0x81181c1811818189,0x344ac2df35e11c1,0x43b3b440bab47667,0xbab44abab2e43003,0x338c0bae0df1e0ba,0x329b447d1dfbe0df,0xc24cb244a3ca3c42,0x4bb4bb2ab3ca3ca3,0x39b3223433449b34,0xab4ab24ab22e439b,0x4cbbc2df43424ab4,0x69d6623239e0dfcb,0x75d2df6660666776,0xdf7766266d2df767,0x722dc2df22676ec2,0x17b7e17627778b62,0xc2e15cae1121dfbe,0x2cc2df31e25c2e15,0x4642332dc2df3233,0xe3b440b42b43434e,0x3444644d03df8b40,0xf8b48b1e43448b66,0x2e2424324433cb0d,0x34422fd23cc2df23,0xe2442244431e220f,0x2e2493df22242432,0x449327727dc2df23,0xe3f2e234422fc322,0x70b1e636677441e2,0xec0df1e6f93df767,0x8b8b1e64b664b733,0x556b777663376677,0xa8eb0c0ceb80286b,0x1c11c13bbbb2118a,0xb556b221d2df3211,0x8eb0c0ceb6b026b6,0x1113bbbb21aa18aa,0xdf66222d2df32312,0xb466c73df4b64990,0xfc3f6963643b3b4a,0xb60b64b4b34ba90d,0x6fb66390df1e633c,0x606662667662b677,0x666fb73fb9b76776,0x6a77767637778b8b,0x76796967771e6969,0x66779fb677767676,0x1956b7578298b639,0x466446cc4663d2df,0xb60e3b660b62b636,0xb68b33e68b903df8,0xb68b666cc8b3cc68,0x3344394006633cb8,0x33229003941d3334,0x993cb33939390303,0xdf5dabd73df99393,0xdf4d2df679696a03,0x44434300678b6d92,0xb9cc2df23322e94b,0xfcc331e9fd99fb9f,0x43001e9331e9c11d,0xb03df2e94b994443,0x7797fc9dc2df2332,0x9fb4d2df3399fb99,0xb55333e9fccc99fb,0x665511556b6b1551,0xd2df67657571b11b,0xe54e5b5551b55776,0xb1e61e1b1111b119,0x162e5f72df2e51e5,0x1e7621e67d2df65e,0x2df662762206769a,0x7769b02e78b6667d,0x76]) (by decide +kernel)
def n38_d7_5 := decStates xRoots6 wBank 10 48 [0x127cca1f8ad328be,0x184f8140613e0540,0x30fa2900c2f8000,0x7d0320617401032,0x5821030ba0082103,0xd0185f004020187,0xc278020280c378,0x613c00004061bc05,0x5f0000312cdb0000,0x20259bc00004259,0x127c3b0004b37800,0x64f8010113e0511,0x10cde00043278001,0x7913e778fe0f800,0x64113e8ad520be00,0x89f40c8225d0040,0x2010113d802084,0x1014089bc0d0225f,0x2044de028112780,0x13e0f8005f9bc000,0x41fc0080c9f0005b,0x3f028fe014085b94,0x2fc008189f001542,0x65b8002391e5388e,0x20727c0211]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_5 : LevelN true n38_T 7 n38_d7_5 := n38_g7 (decHints n38_P 1955 [0xb11b10e1b6b00e1b,0x2df01b51b51b51b1,0xb001b1bfb1b01b24,0x69d2dffb001100f,0xe1b1e106fe500066,0x5e162e59d6e51e61,0x334434b4331e69d6,0x3c11df0039334034,0x322f0b3330b2e34b,0x4439400c11df0b8c,0x9003941d33403433,0x939393002e32932,0x97669993c11df330,0x9696740743b3b476,0x962703df9d6aaa66,0x6069d696960632e6,0x56639d9d6fc6fb9d,0xe51e1b55051551b0,0x9d659d51e6551e11,0x17b7b2e166ad2df6,0x1b131015c03e11b1,0x6606cd2df33e0101,0x61e1b1e106fe5000,0xe162e5962df6e51e,0xb7b2e11e6dd2df65,0xf01515152e11b115,0xe01011b13101d42d,0xe500066060e2df33,0x3e51e61e1b1e106f,0x11e69d65e162e55c,0x310102e11b177b2e,0xb907b5054e010101,0xc05c505052011b11,0x1b1562df1e2df005,0x5e2df6e2df2e01b1,0x2fd0909320006606,0xdf03dbdb0cc02000,0x642df031f00cd2,0x323923e06032e0db,0xcc2900393933002e,0x3200232db2200232,0x31f331fbd2df3300,0x31f000e2df3442df,0x3e2df2e0303262df,0x32f91dfdb005e2df,0x2df0200029070909,0xdd2df060cc2029e,0xdfed2df7e0df0fc6,0xcf2e02e2df1e07e0,0x7f005e2df4e2df03,0x3c6f0009d1e054ff,0x696963602e626960,0x62fc6ad2df9d69d0,0x592df28e2df22002,0x63606e92df209d02,0x67e0dffc6fcfd2df,0x9d0003039d9d609d,0x4462b42e6ad1df00,0xb8b60b6363643b3b,0x4b8b0b1e63668b69,0x633ab0df8b68b0b6,0xb2b60604b2e73df6,0xbebffc8b667fb39,0xab66644664b4f72b,0x377d50df76776244,0xb8b6662b1e634b73,0x7763662b67637778,0x4b64b7a77d50df76,0x6633766778b0b666,0x34334439400777,0x3030333939393933,0x3b4762b7669993bd,0xaa6674ab7360643b,0x332b6632b69b9b6a,0x41e6332b62b64b2b,0x697760743b3b4469,0x2e69629b96aaa667,0x6fb9606969696063,0x2e626966633962b,0xf96290df06969636,0x2b2200262cc6ee2d,0xf20290df02692df2,0x2bfe2df63606f92d,0x90df6652df980df6,0x303290df980df602,0x6dd1df00390df000,0xb2b2002207099066,0x80df600f2df06002,0x1df3e02b0362df09,0x6390df1e030300ed,0xceb8aa86b556b060,0xb8aa86b006beb0c0,0x5f1b21e1b22bbbb0,0x47667222f2dffb22,0x76643b3b443923df,0xd50df2b3aaa33730,0x3cb3cb30a2df2b66,0x29660e1df2b3330b,0x7b77b71b1b50e1b0,0x5b05b1b5b7b00e1b,0xdb001b1bfcdb00,0xb9b005f2dfdb0077,0x1b5111b7b17b0009,0xb5b07b1b1b1111b1,0x7b07b1b1b9b7b07,0x9b3007f2df9b3e,0x117b7b1e17b7b1b0,0x1b15e7b1b11b7b7b,0xb21b01b11b7b111b,0x7b17b7b2e19b1b31,0x19b7b17b7b1a62df,0x17b11e1df7b17b7b,0x7b09b308f2df9b7b,0x1111b11b5111b7b1,0xb8b07b10e7b11b1b,0x7b07b1b1b9b7b07,0xb300af2df9b00770,0xb1b111b7b17b0009,0x7b10e7b11b1b111,0xb07b07b9b7b07b8b,0xdf2df9b0077007,0x16b06b90290009b3,0x10fc20177b70290,0xf2df005b05b15b7b,0x9f2e01b10701fcb,0x3df203df1e0ef2df,0x990290009b30010,0xbdb022f02000230f,0x2f0bd007f2df09bd,0x3e09b09b2e0db002,0x99b99b9fd29fdfd2,0x9fd9db9fd90fd0,0xb2db220029b2bd29,0x2df9b9b009b20029,0x2df9b22fbd9bbd6f,0x9b09b22fbd00af,0x2df3e1df000df2df,0x297bfdb00103dfff,0xdf020002909d0990,0xf2df09b0fc202403,0xfc9f2df8b08b008,0xdf037f2e0cf2df1e,0x51f2b00103df003,0x99009bd3f0077700,0x2b2b200220390df0,0xb08b00603df09b00,0x9b005e1df3e02b08,0x44479b00707009b0,0xb62b626346644ab6,0x3b3b447746262b62,0x36aa9b72b6760634,0x644332b62b6abab3,0xb449b649b6639b66,0xa9b79b67677343b3,0x66332b62b6fb2b6a,0x55511b5506b5556b,0xc0ceb6b1b1b6b50,0x6bbbb6556b116beb,0x966703df69d659d5,0xb121df1b111b1b88,0x1b91b91b1b1191b1,0xb114b99911888198,0xb86b3e9fb1b91b91,0xc0ceb86b6b85586,0x6bbbb6556b116beb,0x69063e469659511b,0x706743b3b4477469,0x5f6ab9396aa96969,0x4b46667674433962,0x92e6700743b3b449,0x69933990b0b4b94b,0x4fe7803df9891b6,0xb79f9233df803df9,0xdf97a7a77698b6f,0x9368b8b66bb6bba9,0xdffb092df39b03df,0xf63636792dffba03,0x193938b8b68b903d,0x881b98111b77971e,0x91b91b114b911998,0x99b03dffb2e9fc1b,0x44964696901e6266,0xaa96779706743b3b,0x3396f50df6fb9396,0x66]) (by decide +kernel)
def n38_d7_6 := decStates xRoots6 wBank 10 48 [0x7000c727c0d2b0bf,0x1e001e64f8005813,0x36c000d49f0006d2,0x40507c6e8000187c,0x24b7000020f8dd00,0x1c1b6000b84f8043,0xdd0783827c0000c,0x78001513e048001c,0x1f0006223c008209,0x17e0801a5f800a29,0x27c000348f5240d,0x784f8004193e001f,0x3207f0083c2dc000,0x81926f8002913e,0x8612fc003249f00,0x4124faaa3097e0,0x102fc0000c1036c,0x50206f8340817e09,0x1037c0a0409f0080,0x12000206f800010,0x752c7f07c00040df,0x7600040139b6538f,0x2cc0009c9b008272,0x65d834559760104e,0x22a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_6 : LevelN true n38_T 7 n38_d7_6 := n38_g7 (decHints n38_P 1672 [0x3df19286b579257,0xb47722027666767c,0x2aaa2223234443b3,0xb3442224241d2df2,0x2666440cf2e2322c,0x243b3b472679b662,0x1e26aa269b60b477,0xdf0b67662226a1f6,0x2df7dabab60b7ec0,0xb470bab760b0b65d,0xbabab4e4300343b3,0xe7447e1df7d8c0e0,0x3df776d2df9e7ab3,0x2248b247a7a2e7f9,0x4bb2ab2f8f2b63df,0x24ab4ab42423e4bb,0x38b8b48bd03df434,0x3632e6fb64b66232,0xb6767d67d67d60b6,0x770b606343b3b47f,0xac0df6fbfb4aa7d4,0x34a3df46466337d6,0xb440b42b435e48b4,0x34bc2df430df40e3,0x234433cbcb4cb4e4,0xf0202003022ea3df,0x1e01e41e0cb39c2d,0x202003022fa3df23,0x202593dfac2df0,0xb1e1443e04400cb3,0x1c1113188211e817,0xf467673e21c11c1,0xb3043343b3b443f,0xe30df510df3aaa34,0xdf510df223013df,0x3330b3cb3cb333cc,0xb48b6433aaf510df,0x53df443b3b444cc0,0xa0df4a0df40b434d,0xa0df40b2e40b4443,0x4a0df32f0b180df4,0xbc0b2220b0b44daf,0x20b5e20b1e200220,0x2b1e0b393df2220b,0xb7c2df2b0b0c0df,0xb2b0b2b0b752df1e,0x334ab1e4baf2b2b0,0xffc2df67673f2df7,0xf0f2b22b21e30d2d,0x2340343b3b44a2df,0xf40b00f2bf61df04,0xdf4d4dc92dfaaaf0,0x4bf0ff0f852df513,0xf0fde1dff0ff0f4b,0x20424676733ee1df,0x2232200443b3b41e,0x229b32233e20b0b3,0x39b39b3222e329b3,0x2e232cb24c22ac22,0x32cb2892df2a13df,0x3bb2bb45f22a2a22,0xfcb3cb913df33223,0x21e067672323dd0d,0x43b3b48b2df1e20b,0x22aaa2234ab22004,0x6b56b24b1e24b4b3,0x2c13df2b13df6b55,0x2d13df2b13df6b95,0xddd13df22ddc13df,0x2dde50dfdd90fdd2,0xfdd023dfdd3d2df2,0xf290f2d4f4c2be2d,0xb1df2a73df22660d,0xdf2123df313df227,0xdf290f2b92df992,0x8d223df22a2a2266,0xf22660df982df42,0xdf90fe13df660df9,0xf13df660df90f660,0xd9676272662208f2,0xf336699fb922fc99,0x743b3b4fb9fbd73d,0x99aaa9992b90b740,0x7671e61e9fccc79f,0x2b0b0b4be73df666,0x3b3b49b2df2b4b2b,0xaa2b2b74ab730034,0xf1df2e2b9b9b2ba,0x26334276d3672266,0xf734737439b39b62,0x3b4a8f04f333623d,0xaaa330b32b36643b,0x3cb3cb3582df04f3,0x111b661f1df04f33,0x7b51557b11818181,0x11b18811181817b1,0x1c11c11c131682df,0xdf3523dff4f423df,0x1826b8186b123623,0xdf6b86b813104f1e,0xa5eb0c0ceb111723,0x4f13bbbb31aa15a,0x4661e49b64304f31,0x66d66d69b69b6263,0x3b4ab6d333ab7474,0xa6d69b60b677343b,0x474436d6d6a1f66a,0x74746647671e62b6,0x343b3b44b4b0b4b,0xb0b6a23df0b3e630,0xb576629f97f338c0,0x3df8b5dd6b7b7017,0xc23df8b5101576b2,0x474697f60b263e46,0xb606343b3b4abab7,0xf697f66aa97f6770,0x8b362e4646443397,0x4cc8b336668b68b6,0x6a23df0b66363466,0xb663b3b8b665f2b6,0x6b54433db0df8b68,0x56be23df57ba7b89,0xf5b857570423df91,0x3df933fd2224f23d,0x343422f3300fd052,0x92e393fd34b222e4,0xf39b30b300343349,0xf22f322f3300b23d,0xf9936722287ff23d,0xf8b667670623dfbc,0x6793f7eaff23df86,0x8b667672b4bbb2df,0xf8b6606d23df6747,0xa1ba5556b56b478a,0x1aa1eb0c0ceb0e1b,0x1651c1e56bbbb655,0x6b56b66133df6dd1,0xbfb1bdd1b1b991b5,0xb5aa51aa1eb0c0ce,0xdfb1bdd1b0bbbbb0,0x626fbfb233dffbd,0x246420967d2df1e6,0x6006b72df63b6620,0x8166606069b60b00,0x7b5b1b1e15c11881,0x818111e85155b55b,0x21df085b85b85b1e,0x414101018848083,0xf64402e4333df42e,0x68b3466448b95a3d,0xb97a3df697d2df60,0x4533df02e4606968,0x8b040b44b4192df2,0xb9c434047a2df24,0xb8b408b4c72df0b4,0x6f1df008b0003038,0xb5e80b3df8188444,0x411b11b1b11b15c1,0x8321dfae813e8141,0xf41e042e8082df2e,0xb1e4533df2e4433d,0xc06c20181857b57,0x933df072df0b62df,0xdf0b2e08181a72df,0xb111810004404d33,0x88181888515157b7,0xe041018848083b08,0x402e4e33df42]) (by decide +kernel)
def n38_d7_7 := decStates xRoots6 wBank 10 48 [0x32b54d2ec33530bb,0x141d136010141d1b,0x64bb00804064f30,0x24d804050326d834,0x6c000081936c0a06,0x5d8042e976000324,0x4008280336c02538,0x70066d8003a0066d,0x5b0002000cdb0001,0x146019b600004019,0x336c3b0000336c00,0x3e000066d8120000,0x849b0080a084db0,0x9d1360007a4d814,0x6536c001949b00,0x211b6000844d8760,0x4db0007526c09000,0x40f1be0f8003a,0x1e27c1f0001e37c0,0x1ae000040f1ae0f8,0x71780427c1f0001e,0x4050086b8140213,0x8425c002109f0,0x6004164f8004813e,0x3c003109f0004627,0x478002513e0012a4,0x48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_7 : LevelN true n38_T 7 n38_d7_7 := n38_g7 (decHints n38_P 2224 [0x1c123001e1515111,0x300880818131010c,0xe1b0004404143df,0xc06e851b51b57b0,0x4001104400884808,0xcccc33402e4343df,0xfdb39b36f2dfdb9b,0x2eec44333434bd2d,0xf4444b772dfa33df,0xdb543df444db443d,0x9b34db46fdb743df,0x9b39b30b1e343344,0x344b434db2e439b3,0xb343407f4943df4,0x4a43dfb33df4ecec,0x344db3872df672df,0xbdb643df0bdb3db,0x117b7b2e15a1dfdb,0x10131011c1881188,0x181857b57b4e010,0xc01ceb0eb0eb2,0x843df072df0c62df,0xdf0b2e08181972df,0x990230004404b43,0x4cd2df03007f2df,0xec0ececdb440204,0x343e0444004444b0,0x939393003433449,0x404344b42402e430,0xec0b40b70f434042,0x2dfd62df40e33df4,0xb43df0b1e0440317,0x2df0990239bfdb00,0x20404dd2df06068f,0x3b06c44202083df0,0x62df00662dfc33df,0xcf2e04b44372df0e,0xbf88f00b43df0b01,0x44494f000d7f1e04,0x9696960634664496,0x40b44b42402e4606,0xc46c4045bf24d7f0,0xc09c4862df0b40b9,0x3572dfd7f9c91f49,0x4445cf00d7f00030,0x88515157b7b11181,0xc8eb8eb8eb881818,0x2e041018848080c1,0x11181402e4f43df4,0x8181888515157b7b,0x80c1c8eb8eb8eb8,0x53df42e041018848,0x3644464644402e43,0x6cc8b9b46468b60b,0x63bb0df8b68b8b66,0xc3b3b2c3b8b63b63,0xdf4e48b644644332,0xf9b0df4440b44183,0xf48d8d48d444cb2d,0x42c3b42b3b34e53d,0xdf9b0df2c2c40e3b,0xb338a3df36344cf1,0x1df34283df34b468,0x43b40e4b0b34b3bb,0xb333cbcb30b3333b,0x30b3d20dfd20df30,0xcc8b2e636668b63e,0x9c6466cc8b9b4643,0xf8b68b6b32df6646,0x3b8b69b60b3363a1,0x2df8bcccc336663b,0x2dfed2df68b68b9f,0x3434832df183dffd,0x2df80f42f383df33,0x53df9cc33df444ea,0x52df252df152df4e,0xf4b4b440eec6c6c3,0x2df80f49f80f80,0x8f2bc53df0bb53df,0x3b80f80f0be8f2bb,0x3664405f80f78f0e,0xf444ae2df36368b3,0xfa2df1a0df34e53d,0x50f50f350f1e3434,0x2df1a0df3330b344,0xe3b32c3b32b3b10,0xb631e68b442c2c3,0xcc464cc8b6668b66,0xb66bb0df8b68b8b6,0x3b2c68b663663338,0xb383df68b68b3b2c,0xf2b4b2b2b0b40b44,0x2b4b2e8d0b0bdb2d,0x32b3ef1df2bea0df,0x42c3b2b3b2c1e44b,0x2b68b68b2b8b3b2c,0x42b40b2df2bfe2df,0xb770df2e50f6c2df,0x2b2b0b30b3770df2,0xe30b0bcaf2bff1df,0x3b2c32c3b2b3b2c1,0xf0300af2df099023,0x33df440204040e2d,0xc40e33df04b42dfa,0x4004441d0ec59f0d,0x3433449343e02c4,0x2402e43009393930,0xdf434042404341d4,0xeecc42df0b40bb33,0xc00bc0b1e04401d0,0x6363466449b64bcb,0xf2e469b69b69b60b,0xf2b40b42b434263d,0x41b2df480df4480d,0x2c43b0b40b3b4343,0x2b30b32b32ccb4cb,0x302df480df3480df,0xb6263466449b61e4,0x2422e46269b69b60,0x24ab24ab240b4ab4,0x22c43b0b40b3b434,0x4d0df2223232c8c4,0x6448b61e4402df22,0xb68b68b60b636346,0x42b434363df2e468,0x42b2df8b48b8b40b,0xb8b0b48b0b3b4343,0xb32b32c8b48b2c43,0x44502df8b38b8b30,0x668b660b631e68b4,0xb8b666fb464fb8b6,0x663663333b668b68,0x6449b648b468b68b,0xb69b69b60b636346,0x42b434463df2e469,0x8d0df47d0df2b40b,0xb0b40b3b434346bf,0xc2c8d8d49c2b2c43,0x38d0df2b30b32b32,0x69b444602df8d0df,0xb40b44b483df69b,0xb0beb2df2b4b2b2b,0xb3b2e8d2b2b8d2b0,0xb1e44b32b3702df2,0x644962e47d0df0e2,0xe460696969606346,0x80df040b42b42402,0xb3b434044b2df24b,0x50f49c02c43b0b40,0xdf0003032c2c50f,0xdf09444802df00b8,0x4200f2df0606603,0x50f050f0050f2b24,0x2df3e00b03b050f,0x4b80df1e0303009,0x93df39b99a3df04,0xdf0edfb1dfcb3232,0x3f60f0bf0bbbf610,0x2193df39b9aa3dfb,0x232df220dfcb3cb3,0x2023002e377f2b03,0x332df0303032e02,0xdf4bfb333e084f1e,0xe2dfcf2df4b4bda3,0xb24b233ab4b44b42,0xb8c0e4b8c4b440e4,0x4beded4b000c1df4,0xdf971df2b871df2b,0x2b2b0b0b3315f610,0xe0b4b2b4b2b0b0b,0x20df2b0b002b0b2b,0x32b1e3432df2b0b2,0x323202002033003,0x31e03031e0cb330,0x42024040330033e,0x31e04031e0cb334,0x400df2df0990233e,0x101df443df44024,0x367672e032e04b1e,0xdf2242ab24204322,0x4243b43b41e24583,0xaa2203234422cb33,0x2d0df1e2323cd22a,0x33449b3444dbf222,0x3229b39b39b32234,0xab42ab4583df22e4,0x43424ab24ab24ab4,0x4952dfcb4cb553df,0x232d0dfcb422d0df,0xe22df222d0df2223,0x990df3673339b444,0xdf439b39b6336637,0xdf3ab34293df3073,0x43b45b2dfc3f3763,0x33077366cb3cb33b,0x3f1e32bcdc3f3aaa,0xba3df36766e02dfc,0x4b334a0f34b46737,0x33b43b44b4b22333,0xaa3304ab333cb3cb,0x790092e32bcdcd3a,0x4042024042404676,0x2df653df3b43b48c,0x663df4b04400a5,0x2df0003d0df1e02b,0xaa00000f2b003071,0xca3df0b6744cd00a,0xb40bab4abab670b7,0x4abab0b40b40bab0,0x3038c0e0b3b43b,0x49ab5e435f0e0df0,0xfb99009900949ad4,0xa04ab24ab02e44b9,0xabab4683dfab4a24,0x853df4ad404ad404,0x3d00fd0dfad4ad,0xb4bb0ab092f04b4c,0x83df24042067674b,0x3b43b4b30df02027,0xb1e0b52df953df,0xaa004300b812df2e,0x29e23df2010f440a,0x99009900925f9ad9,0xf2ad2ce2df9963df,0x292df20573df02c4,0x83dfa63df2a20a02,0xfad00c4f10f62f28,0xada53dfc4fad00c4,0xdff6f4c0c4fadc4f,0x2f0863df0c5f0563,0x3f51dfe]) (by decide +kernel)
def n38_d7_8 := decStates xRoots6 wBank 10 48 [0x70013c27c002589f,0x3e0004a4f8010613,0x2400080df028202,0x6f8340413ea78fe,0x7c0a0209f0080a02,0x10104f800010106,0x9f0205f0000827c,0x70be198bc4f8140d,0x2d19c9f0001b27c5,0x13e000b44f8ce2f9,0x227cce0289f5400a,0x46faac0113e1880,0x2400008df0ec000,0x7070ff068fe188be,0xce27d5617d551f,0x1e8004fa760013e0,0x4c50009f3000027d,0x7c1e0013e7a0004f,0x174f80027e100009,0x16e010245b800231,0x70080a080d7008cd,0x40697a00004101a,0x80a040dd0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_8 : LevelN true n38_T 7 n38_d7_8 := n38_g7 (decHints n38_P 2037 [0x939d067607066022,0x3b43b44420270744,0x36cf2e034400fc3,0x2244f8f00aaa0003,0x3390df0676070660,0x2b33b43b42024049,0x307a12df2e036600,0x9b4b669b00aaa007,0x660b7990df0b670e,0x20b44b49b4b60b0b,0xb3b43b9c0b44b4b2,0xb0073738c0e0b3b0,0x632e69b69b4e69b9,0x69b69b69b60b6663,0x9c64fbfb9b4643fb,0xc3f6a1f63b63b43b,0x6aa9b6770b337673,0x2404200300032266,0x1f3ec0340333df04,0x3e049b00b0032e0a,0x8d4b0c2df693df76,0xb11216769b69b8b6,0xba8a810156b56b06,0x1010c00ceb0ceb1e,0xbbbb38aa801013,0x83df900900b63df3,0x2df633df20200229,0xf0dc00d33df00bc3,0x1dfbb040f5e05e0d,0xff2dfa3f00ecf0ba,0xa33df2e83df3e2df,0x8c0b5e0df543dfec,0x40f4e0dfdb04b44b,0x63df93939dbbcdb0,0xb4f83df0b4b40b9d,0x44bbc0b24b23f2f0,0xec0b0b40bb33df0b,0xdf1e0b643df0b0b,0x40f00b4303bc0b5e,0xbc00bbc0b00dbbc0,0x2df003dfdcfbc0b0,0xdf2c83df2093df4e,0xdfb53df8c0b6cc33,0x2bc12df04b44b5e0,0x902973fbc017f00d,0x5e2df0900103df09,0x4b20022a83df0002,0xdf00b5e0df733df0,0xb005e0df0dc00b43,0xdb00f017f47f4e04,0x96767a3f000bc1e0,0xa0f0b4b40b9e63df,0xb2d83df0b4b230b4,0xb9c0b44bbc0b23f0,0x53df0b0b3b0b3b43,0x3bc0b5e0df1e0bc,0x212dfbc072f00b43,0x3df2bc0b0dbc0b00,0xf990090b9dc929f2,0xb2dc290090b9c63d,0x3f2b83df4b220020,0xb69f20bc020b2,0xdf0e0b833df0bdc,0xf00bbcbc00bc0b5e,0xcfbc67f00bc00072,0xf042024043009bcd,0x743dfec0ec40e33d,0xbc0b00042e0542df,0x23ecf0db2e0bb400,0xdf00022a9f003009,0x143df03d32dff33,0xbb033e0042df0dc0,0x9393002e329323e0,0xb2200232dc230093,0x330032002332a9f4,0x3e32df0b30b043df,0xb2e0303bcbc00bc,0x6739b39bbcbc00bc,0x4b093df33cbcb367,0xbe1f4b24b0b2333,0xf4b4ba0fa0f4b4b,0x3b43b9c4b41c2dfa,0xf43038c0e4b3b4b,0xb042abbc0b4b2cfa,0x90330d0d4baaa4b4,0x9d2df09005f2df09,0xdf04dbdb44240444,0xb00342df0dc40343,0xfb43e0bb44004444,0xb9fb9900949dc449,0xb44b42402e490090,0x243df4dc40424040,0xc40bc4142df0b40b,0xbc0b1e04400bbcb,0xdf067670790bcbc0,0x2393df2404448d2,0xf3b03b43b9c04442,0xb04400c52dfd53d,0x300bc0b0d12df3e0,0x30b3440d00aaa000,0x422fdb3339b4341e,0x22f3ec3343253df3,0xdfdbd63df390401d,0xdb30230f03300173,0x1e0ec0340353df04,0xdf0990293e09b09b,0x27e2df0900303,0xc00c43df00b04b02,0xd1e0dbdb742df0d,0x4e0bb0d401d0b1e0,0x11b1151515fd02e1,0x13122f01515152e,0xbb6461d3001011b1,0xffc8b62367fb34e0,0xf0763df66f6c363d,0x6f63dfa4f72be63d,0xdf5d2ab8e2df2b06,0xdf6c463df8d4b2c2,0xbe6f5d2b4b04bf12,0xc929033df2400304,0x90b9db990090b9d,0x20d220020b2dc290,0xdf0bdc000b20020b,0xbc0ba42df0e0bd43,0xb2e00d00bbcbc00,0x5556b56bbcbc00bc,0xb0ceb5eb0e1ba1ba,0x111a1a65050c00ce,0xbbbb6bb273df6055,0x1b7b1b56b56b606,0xb0c00ceb0ceb1beb,0x5aa57ba7ba9b1b01,0xbbbb0bb373df0b0,0x7ba5156b56b06b00,0xc00ceb0ceb1eb7ba,0x5aa501010131010,0xbbbb0bb473df3,0x51e1b1e61e106fe5,0x3df65e122f2e566e,0xb9c6420629d3e627,0x6006fc63b63b43,0x71df2b66273df0b6,0xab446767666aa06d,0xc2b41e2b0b4ab4ab,0xdf2b003b2b3b43b9,0xaababb1e40303412,0x2df2676727abb4bb,0x4222b2b24043e2de,0xe22b23b23b43b9c2,0x232040ab22022df3,0x766abb2bba2abb23,0xabab44ab493df676,0xb9c2b41e2b0b7ab7,0x3512df2b3b2b3b43,0xb4bbaababb1e4030,0x99980df9ec2df9ab,0xdf967697992b669,0x5c2df4947b2df939,0x93b43b9c94992b2b,0xabb1e6070799333b,0x93df6767abb6bba9,0xb0b4ab4abab44ab5,0x2b2bce0df2bcbcb2,0x333b2b3b43b9c2b4,0xbb1e40303612df2b,0x31e62babb4bbaaba,0xfbfb2b336662b62b,0x3b43b9c642b62b66,0xbb62b660663333b6,0x46420390df66abba,0x63b43b9c64062b62,0xbbabb69b6660003b,0x2201f2df0676707a,0x3b43b9c04002b2b0,0x2b00acf2e02b3b0,0xbb0bba0abb00f02b,0x99009498c449ab4a,0x42402e490092b92b,0x404ab24ab04ab4ab,0x2df4b42bf53df48c,0xd0df8c403d0df4d5,0xb71df2b0663df4b3,0x42c1df003d0df000,0x8802080800112944,0xb88806b80dbdb1e0,0x1b100573dfdb5e04,0x1b77b71111b1b3df,0x1b7b881b8118811,0xe07b1107b9b1b01b,0x909222b3df232,0xc04433df04020404,0x40fd0044b1e0dbc,0x9223b3df232e030,0x3df0204049fb0707,0x4533df0420269,0x4e04b4770700fccc,0x6b82108200901103,0xe0dbdb2e09f0df10,0xdb000873df000db1,0xa73dfdb000973df,0x39322b3df2333220,0xdf2e3fd93e393393,0x9339393939393c11,0x1e]) (by decide +kernel)
def n38_d7_9 := decStates xRoots6 wBank 10 18 [0x3078dd00002040dd,0x46e8000d93a0003,0x2f80016c9e024000,0x1a93c1c8fc01072,0x5227821148ba00,0x668205f04e081740,0x41e3780008010378,0x1bc0004a4f00012,0x74008522f03b0002,0x1040081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_9 : LevelN true n38_T 7 n38_d7_9 := n38_g7 (decHints n38_P 805 [0x797323b3df233322,0x3f3377972e39393,0x333939393fc39333,0xb3df2e31e9322df9,0xb3cb3e30b1df334,0xf30b3ab4b333cb3,0xb1e30b334bf22dfa,0xb39b39b7e30e4b0,0x73df3e39b39b39b3,0x83df3f32dfcb3cbf,0xba0f3e52df0b30b2,0x4b3093df3a0fcb3c,0xa0fa0f30b3193df3,0xb83df0b422dfa0f3,0xfa0f4b0be1f4b4b,0xdf333b91dfa0f4ba,0x2df403df4d2df693,0xdf083df4b4b339e,0x5d5daa0df383dfaa,0x4bababaa0df483df,0x2df5d522df5d5d4b,0xf0bc83df4b34b362,0xf5d5d0bc71dfd83d,0xf4b093dfd2f5de4,0x61f5d225d61f0b3a,0x62b626346644ab64,0x93df22e46262b62b,0x4ab24ab4ab42ab48,0x42b793df43424ab2,0xc425d0df4f52df4b,0xd0df2223235d0df8,0x7b2e1444722df225,0x152e11b11515156b,0xb13101842df01515,0x606a93df33e01011,0x1e1b1e106fe50006,0x65e162e59d6e51e6,0x3632e6fb64b1e69d,0x67d60d0df67d60b6,0xb34b2a3df364b4b6,0xd0df7d4b0b4b4b0,0x3636ec0dfec0df4b,0x62df0b60b0a3df6,0xd0df8c68c0d0df6,0xd0df7d30b33a3df3,0x8666922df0d0df30,0xe81c3e89e5de818e,0x49b462e46d45e142,0xab2ab4fa3dfab22e,0xab6d46d6d4ab4ab4,0x6d69b69b62634664,0xcb4a3df4342466d6,0x6d46d6d4de0dfcb4,0x4a22df2e6d23236d,0x80b3df14e80e5b44,0xdf2e81e5b9e515de,0x5a3df45e142e8182,0x8111b3df11b571e4,0x65757b88581e5158,0xf221e76655116b6b,0xe626276464223b3d,0x5a3df647af6646d1,0x767764b22e78b664,0xb1df34b4b3df34b3,0xe36360e4b0b34b3c,0xdf30b371e3cb30b1,0xb63e30b3032dfb90,0xbda3df9a3df36cbc,0xb0b9b669b392df34,0xbb90dfc3f4b0b4b4,0x636364c2dfb90df4,0xdf6a32df6666a3df,0xdf6162df0b60b8a3,0x663b90dfcb6cbb90,0xdfc3f30b3aa3df33,0xbc22dfb90df3b90,0xb3fb1e69b69b69b6,0x67a3df66fb6fb764,0x63377766778b8b2e,0x6990df6677660b1e,0xe17b4e1811877766,0x81181c1811818189,0x5e18881c181181c1,0xdf32344ea3df31e2,0x6b11186e12344fa3,0xb3df188e16b115c,0x2e15c2e15c4e1811,0xdf1816b115c6b15c,0xdf31e21e132e11b3,0x3323b3df323322b3,2]) (by decide +kernel)
def n38_d7 : List (List Nat) := (((n38_d7_0 ++ n38_d7_1) ++ (n38_d7_2 ++ (n38_d7_3 ++ n38_d7_4))) ++ ((n38_d7_5 ++ n38_d7_6) ++ (n38_d7_7 ++ (n38_d7_8 ++ n38_d7_9))))
theorem n38_l7 : LevelN true n38_T 7 n38_d7 := (LevelN_append (LevelN_append (LevelN_append n38_l7_0 n38_l7_1) (LevelN_append n38_l7_2 (LevelN_append n38_l7_3 n38_l7_4))) (LevelN_append (LevelN_append n38_l7_5 n38_l7_6) (LevelN_append n38_l7_7 (LevelN_append n38_l7_8 n38_l7_9))))
def n38_x7 := toC16 n38_d7
set_option maxHeartbeats 0 in
theorem n38_len7 : 450 = n38_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n38_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 450) (nx := n38_x7) hs n38_cfg n38_l7 n38_len7 rfl
def n38_d8_0 := decStates xRoots6 wBank 10 48 [0x70001627c000b89f,0x7e0300e5f8020397,0x3e4bf01c7f008072,0x6008cc5f9f23f802,0x6c050d8bd004362f,0x4f8081b17e1086c5,0xbf040362f4000d8,0x904f9523f8082b,0x5004b7014012fc0,0x3a0097e190025f8,0x70f8012fcac004bf,0x7e068025f88a0097,0x2fc04004af040012,0x2478040097e10002,0x487f008012dc0000,0x5f8d43f80c3517ea,0x52fc581fc06160,0x100a5f83a0296e03,0x4014b7084052ec6,0x293e0100a5f8,0x7008052f420014b7,0xa98ff088f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_0 : LevelN true n38_T 8 n38_d8_0 := n38_g8 (decHints n38_P 3676 [0x3e2df442dfabab74,0x4ab4abab4770eab4,0xdf9cab43b43b3bab,0xdfaa2dfab2ab4792,0xa2df3bfab2ab48d2,0xab2bb49a0dfabab7,0xabab4bbbbab2a4aa,0xe2bfb222b42b8c44,0x2ab442f22e42b222,0x24ab2ab4f1f2eab4,0x48c42434f1d0dfab,0xdf4ea0df4b42b01f,0x3f4bea0df8c421d0,0x21d0df22211f2b21,0x3542df37344421f2,0xd52df28fab37333f,0xdf39c3abd5fb5f3,0xf9ce5f33b33b3b77,0xe0f2b60fb1f3692d,0xba3aab9f2bbb3e2f,0x39b39bbbbb970df2,0xb339b39b39b39b6e,0xf24f3e1f14f33cbc,0xbb9f03f11f2b2b56,0xf2e37afb9f2bb9f2,0xb9f3770dfcb3cb18,0x2bb1f3770dfcb3cb,0xb9f385f75f06fe0f,0xfb9f44fb9f3b9f2b,0x1abf10780033365,0x91df100e3b012077,0xd3004a1df003d00e,0xf20090909bfdb00c,0xef0df06c032f2043,0xdb002009db00d2e0,0x712200c1fdb2e0db,0xc227721b402df1b2,0xe26f1df820e3b28a,0xa7f244d422bf1df1,0x1df002f5f29ef1df,0x5f2246f02226c2c0,0x22020220d2a7f22a,0xb2282fa7f2a7fa7f,0x205c7b014e2df107,0xf801c2d1c08dd2df,0xe0a009d2df00982d,0x296c2df0d041d41,0x202f0900e7f099,0x3af099f099f020,0xd1e00d0d0099f06c,0xf0d04c00092f0000,0x72f0d000d0d00c5,0x505e2df516f96b00,0xac43f26b6b651df9,0xf0c00c0c99f6ceb0,0x3d46f0ebeb08f99,0xb0bbbb0e0d04c92f,0x2ac2df0df51df0db,0x9009fc6c6c929a2f,0x26c20d90d94c004c,0xd20d22002200299f,0x6c004c6c6c0099f0,0xe00d6c0d6c0d0d4c,0x36f0d4c4c00d00d1,0x21116b714c04c4c0,0x1b91df110e3b1121,0x17551131317b7171,0x111751151b021b7,0x3171101171171366,0x581e57748f371171,0x50c0c55eb585551b,0x55755155ebeb550c,0x14e571e565bb5bb5,0x1e61e71111b11ee5,0x3e75e162e576e5,0x13b3b13c071174c,0x1b0db030c8f004c0,0xad88800f7f2091b,0xdb0020094b442e08,0x8080053fdb2e0db,0x11171174c00aa8aa,0xaaa004c0013b3b,0x87b117bdb030c8f,0x81c1c88800eaf2,0x120109114b44011,0x54fdb00101dbdb0,0xe81818802df17c10,0x3e14848080817c11,0x9e181185e11e8118,0x181181c181181818,0x5b8034451f35e11c,0x83b8eb1e85b88858,0x8a8a8882d88eb83b,0x8188482c82c8883d,0x8141411b11b1e14e,0x10142e83dbe817e,0xb3b4e11e43d44141,0x300aa04c104c1013,0x818110118085e130,0x1014101111c11c11,0xab4942df97400110,0x3b43b4ab43cab479,0x2dfabab44cab09c4,0x3d4ba2dfabab40d,0xca2df3dab0a4aa3d,0x949ad4ab4988fab4,0x2e490094b9fb9900,0xbfab451fab2ab0ab,0x4ab243d04abab44,0xdfad4adf61df4ad4,0xf04b3d3d403d4ed0,0x844454f003d000e1,0x1e811b16b18816b8,0xe848481b81b811b1,0x2e1411df4e188112,0x81818be181181e13,0x1318118611df1811,0xb3b4e1334488f35e,0xaa114c10a4c1013,0xe108185e130300aa,0x1c11818230011101,0x1101014101111c1,0x6b1816b185556b10,0xb50c10c1eb5816b1,0x3111a1a10bf1555e,0x512e515111bb1bb1,0x5115515151515515,0x1b21b01b11117f11,0x11df151151515366,0x1871df2e13151156,0xf9700366971df31e,0xdf2ab079b2f0e42d,0xb0b9c0ab212f0062,0xbe2fb6f09c0b3b03,0xdf081df060fa6f0,0x929d71df2d60dfd6,0xb998f990090b98c,0x1bf020b24b29009,0xdf020b24b2b71df2,0x8c000bc71df20070,0xb170df0e0b2bf0b,0xb070df8c00070df,0x85f75f06fb6f0a6f,0xecdd0f00070df00,0x811882281e13c13c,0xb3b102e134421112,0x122e121212aa1e13,0x21111c11c3e12d3f,0x3c222c6f32212111,0x22827b1e17bdc1df,0x7f2111811c1c8182,0x2711171b7fb7f23b,0x1212a1a22e14cd3f,0xb17b17b2e17b17b2,0x232e211c1c117b17,0x7f1ac1c11cac1b7f,0xb7facacb7f1c11cb,0xf12881ac2ac32b4f,0x516b88141f10212d,0x5b5b882286b6b755,0x3b17111344211178,0xb3f111ba1df1e13b,0x1711711131317aa1,0x1171317111f4f121,0x56b6b771777faf37,0x51b9612df1b6b551,0x1113663111755b5b,0x7aa171113b3b1219,0x711917174e173131,0x177783f3711711c1,0xb959f1b6b1715517,0x7113663111751151,0xb3b11912171774e1,0x131aa71aa1a71113,0x5f37117131711913,0x188228ac121e1770,0xdf11134421113c81,0x13b3b101e17113b1,0xe1231313caa1ac11,0x5f33c113c11c13c1,0xc2204f1b1b23c3c1,0xc828c832f202880a,0xbf2174b4423c23c3,0x3b3b100204f1727c,0x3caa1ac12aaa3c11,0xc3c2073f0220f232,0x220f20f3c3c20f23,0xf23c3ca3f20f1e3c,0x243f20f7f20dd259,0xe2ff0df290f2823c,0xdd1717c0f2760df2,0xf1e200b1df02002,0xac12aaa2113b3b1c,0xfc0f22c0f2321aa2,0x6b722e6fc0f2e2c0,0x2f162df86b55156b,0xd4f5515510bf108a,0x111785b5b8862df1,0x17171777e1713443,0x113b3b111f8f1d2f,0xaa71871df111f6f1,0xf371171317113131,0x3b3b120201e177e4,0x2e13030aaa6baaa1,0x7f4e13b3bde13b3b,0xb13b13b132321118,0xaaa1c3b13b113b13,0x6b755516b1e132e1,0x1755b5b51b021b6b,0x6b6ba551a5a6b6b7,0x101e171171366011,0x3b13bd8f117b117b,0x71117171131713b1,0xf3717b17b1aa1a7b,0xf2087b117b773a1d,0x81c1c87c800dd2d,0x11a0a4c00a0a8800,0x71707900911ed440,0xf11d3f1201293f01,0x13bc2f016c007f0d,0xf0100eded003b03b,0x1df000ed0ed01087,0x5a1dfed00aa0a4a,0x7006a1dfed00cd30,0x2dfe6f53f748f05f,0x3bc9fa3f36fc1f36,0xbbd0fd0faaac9f3b,0x7faf7e4f77bfbbcd,0xf773a1df778b3b3b,0x9fd81df78a1df783,0x6a1df15fc9f3b3bc,0xfa4fb4fc6f54f68f,0xc9f3bc9fd6f21f8b,0xbc9f3bf91dfc9f3b,0xffa1dfdcf7bfc9f3,0x91b01b90d0f65f44,0x80873f200b1df280,0xa00a08087f0df06c,0xd0eded04c87f0a4c,0x9f4f29f8fd2f2ede,0x9700778f79fc6c6c,0x2ed9ed94c004c94f,0x2d3fac27f0df26c,0x96f7f0dfed2ed220,0xc004c6c7f0df6c00,0xed6ced6ceded4c6,0xa1dfed0a4c0a0ecf,0x68fed4c4c0eded0d,0xeb51b2e54c04c4c0,0xa555155eb50c50c5,0xbb5bb555772df5a5,0x2e57b551be51b565,0xe51e61e1b3e15e56,0xc1df65e162e51c6,0xb3b81e71b6b771e6,0xf71b1f1df1b21b83,0x7551b7fb441b2f1d,0x5f3c1df151b1b52e,0x2e71bfb66fb71b1f,0xe5772c1dffb78b1b,0x55eb50c50c5eb572,0xb5bb555755155515,0xe61e71e106fe565b,0x23e75e162e576e51,0x3b84c2271b1b74c2,0x1dffe1df223c283b,0x1c1227b117b244e0,0xdf22112227f2211c,0x1dfe01df4e232e01,0x1228c1dfe01df2e0,0xeb14c116b151516b,0x11ac2e1eb10c10c1,0x2e20afe131bb1bb1,0x5e11c2e11c6e1323,0xaa1aa21212332ac3,0xb3b82271b1b74c22,0xfe1df22aaa228883,0x227b117b244801df,0x226d1df22181c1c8,0x1b1b244801df8811,0x1df228828282828,0xf22801df22801df8,0x6b11122cc1df801d,0x16b2e16b1816b16b,0x1118182e18de11b1,0x1b132e1fc1df2e18,0xe1b5e17b2e17b8e1,0x37cf31c2e11c2e15,0x1e126e1a2122e11e,0x22121128283e1212,0x2111ac1218818118,0x121e11c11c111344,0x1515b1220d1df322,0xb13b1eb82d115b15,0xac1a1a111888eb83,0x188118312c12c111,0x828188113e8be181,0x81c1118818848482,0xc332e1ac2e131811,0x1aa4e14c5e12344a,0x180ffe1a1a11181a,0x811813232e211811,0xe1ac111c2e11c3e1,0x81181e12332ac332,0xb7b4e1214121011e,0x220027c181186e17,0x11c1c18111888323,0xf33e21218881c11c,0xdf27322234244d1d,0xce3f2720c1df3152,0xab29c23b33b29c34,0xf31d2df27c1df33c,0xaaac2ac2e52df2b5,0x2f52dfac0d1df2a2,0xf327d1df22e329b3,0xcb23229b39b39b7c,0x251fab2e3f2ab232,0x2ac22bc1df25d1df,0xdf22cd0df3cc1df2,0xfcb3cb2d1df33cd0,0xcf3acac22ac3cd0d,0x2ac2ac2b71df2328,0x6b11333b4facc6f2,0x1b01fe11b116b1e1,0x815e1b1811803fe1,0x1a1f4e18111d1df1,0xf31e17b2e17b132e,0x16b2dce123327d1d,0x2e11c05fe17b01fe,0x3f2e17c111c2e11c,0x308d1df31e032e1d,0x1516b10330e3f303,0xeb8a8112d1a86b15,0xa111888eb80c10c1,0x831bb1bb111ac1a1,0x8813e8be18118811,0x8188188484828281,0x2e11c181181c1811,0xb1b2344ac332e1ac,0xc1beb1e56b1b1e56,0x1b6b1b11eb50c1b0,0x1ba1ba1b7b1b816b,0x550e1bbb6bb67b0e,0x651b51b51513e51b,0x1b7b1b151b1b5565,0x515151b662e1b11b,0x6561b5a1f1b51b1b,0xf9b7b1617b17b19b,0x29b663c]) (by decide +kernel)
def n38_d8_1 := decStates xRoots6 wBank 10 48 [0x7074062fc0004c9f,0x7e3480c5f9960317,0x2fc12018bf040062,0x4478040317e1000c,0x74322f8f61fc0001,0x644f842191760,0x4be8487f008322f4,0x69762383a5f9120e,0x1d27c02074bf0841,0x3a5f0040e96e000,0x60307f0080c2fc20,0x164f8183f0040617,0x224be008892fc001,0x6aa0fe010225f020,0x7cc71fcac1fc471f,0x5d9963f8da3f9603,0xbd0003e27c210f8,0x704f8d23f8041f,0x781fc0d1fc621fc0,0xc25f8a43f8783f9,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_1 : LevelN true n38_T 8 n38_d8_1 := n38_g8 (decHints n38_P 4110 [0x2df9e1dfed1df70b,0xdf7d4cf0b6e2df45,0xb9a0df9af4b77dd1,0xb9c0b3b0b3b0b9c0,0xda2df3e1df7c1df0,0xb952dffd1df12f0b,0xc7f0e1dfc7fabab0,0xab7d1e1dfab7c0df,0xf7d37f7d0b8c8c0b,0xf3f7d0b7d0cf0beb,0xfab0bab4b0b7df3f,0xbab0bbc1dfab5e1d,0xf3fabf1fabab9af4,0xc0b8c0b4d4dabc7f,0xb8c0df0e0b09f0b8,0xf0bc7f8c0b8cc7f0,0xff3fc7f0b03f7e1d,0xb0e4dd6fc7ff3fc7,0x5c1df832df1b2551,0x5551b6b551bfbf1b,0x99155b5b5776b6b7,0x1b871bfb66fb71b1,0xb7aa77783b3b881b,0xe71b71b71b7fb441,0xffb78b1b2e71e1b2,0x776b777551b2e7aa,0x6fb71b122151b1b5,0x71b771b771b1b726,0x1b21b283b3b88aa8,0xb2e71b1b44fb8aa7,0x17b77de1dffb78b1,0x1c1c13c3c3d227b1,0xdf3c2a5f2221121,0x88aa81b71b7232cc,0xf4423caa82283b3b,0xcc0df2e3c222cc0d,0xdfcc0df0e3ccc0df,0xb75551b6b3c3cee1,0x557a5a6b6b7776b6,0x72df185b5b86b6ba,0x787fb44fb881a2f0,0xbcaf771b1e71b2e8,0xf1df83b3b878781,0xa7a2f1df71b1b21b,0xb78b1b771b44fb7a,0x23c1df297729ff,0x227f222ad2d01df,0xf210f22123c246f,0x2a8a8221b71b721,0x10f10f223b83b802,0x10f224410f8aa2e2,0x5b5776b556b221cf,0x551b7b1b2100155b,0x66fb71b7b1b2551b,0x1b80e1b71b1e71b2,0x3b86f1b87771b1b8,0x7778b1b773b1b3b8,0x739ffb71b44fb7aa,0x181c1c8007b117b7,0x2852df1209d2df02,0xdf88a2a4c02a0a11,0x271b1b2caf244901,0x222828daf21b71b7,0x3b83b8af28880808,0x8901df901df223b2,0xbf1df222901df228,0xcf1df901df22aa2a,0x249f901df224d424,0xaaa72c1dfde1df72,0xf8c1dfd9f3b3bd9f,0x1df36f82fea2df1c,0xf7abbb4dbb4d4dee,0x39f78b3b3b7ab729,0x9fbaf7ff1df7aaf7,0xfab49fabd9f3b3bd,0x302df002dfabcc1d,0xbd9f3bd9f4d34fab,0x3bd9f3b7f1dfd9f3,0xdf7af102df5cfd9f,0x86b7b51516b7bc71,0xc1ceb888a3ca3c8,0x1a3ca3c11eb80c1c,0xb4e30dfe30df8881,0x881b18e30df2bb4b,0x417b13c13c1e1811,0x83c887c187c22e81,0xe3c8181848483c8,0xdf8621df3c1c3c8,0x113c11e30df484e3,0xfe30df3c3c21413c,0xe530f1e50e3c44bb,0x6e515553e5b0e6b1,0xe51b55562e5c12df,0x1e5b5e50e6b1e5b1,0xb771b1e184f11b11,0x5b52e5b52e5b1e61,0x85b766777f65e11e,0xeb83b83b8eb81e5b,0x78a8a88818881888,0xb80e5b482c82c888,0xbce815e85e5b59e5,0x7ab4e75e142e80e5,0xb48b43b43b48b41e,0x52df2ab4fa2df2a,0xfabab42d2dfabab4,0xf7ab7a7aa1e7252d,0x777f9e7ab777352d,0xf02df22e44e735f7,0x4ab2e7ab4ab42ab4,0xe78b8b48bdbf4342,0x11747faf2e723233,0x8187b1e188113e81,0x184f5e1811818181,0x1887e16b116b5c6b,0xc181185c18118188,0x4f2e18885c181185,0x44e02df31e232e1f,0x81e52344f02df323,0xc50c5eb585551b5,0xb5bb555755155eb5,0x71111b1108fe565b,0x5e162e576e51e61e,0x51b1e5a5aa5553e7,0xa5a5550e6b1e5b55,0xb1e515553e5b78e5,0x11b111e5b72e50e6,0xe5b52e5b1e61e711,0x75553e75e11e5b52,0x7555712e51b51b5a,0x556b56b76b6561e5,0x1e1b571e5713e575,0xe6556b116b55b5b5,0x12df6711657511b1,0x5551b5855b55b775,0xe5beb53b53b5eb58,0xc52c55575a5a5550,0xe5b52e5b52e5b652,0x112e52e5b55e5b50,0x5b3e51e61e71111b,0x81113e75e162e50e,0xf9111811881111b1,0xe11b31419101411d,0x156b56b7b6b111b6,0x156e11b1e17b17b5,0x1c11c15b1c5b55b5,0x99779313191911b1,0x6f73936636812df3,0xc1df6462df9ab676,0x8b63b63b68b6ab90,0x3f63d2df92cf6777,0xf7a7aa1e7a42df93,0x77f2e7c42df7512d,0xdf5e766f7778b2e7,0x7f9368b8b63e7412,0xebffb6cffb7cf394,0x712df63636aaf2e7,0xe793933e78b8b68b,0xb8111b1b176783f2,0x1b1b81118181b111,0x2df1b11b1b1742df,0x1b1bfb1b11b1b1d4,0x111b184f1b111b11,0x6b1b16b5c6b1b1b1,0xc1b1b11b15c1b1b1,0xb1e11b1b11b11b15,0x1b15c1b11b1b15e1,0xc1b11b1b15c1b11b,0x9fb33a12dffb1e95,0x551b559fb3347ffb,0x1e5b5e54e6b1e5b5,0x71b1e51b51111b11,0xd12df53e5b1e61b7,0x6b1e5b52e5b53e5b,0x61e562e57b55e10e,0x111b18111766766f,0x1188111b11811881,0x111b314191016b7b,0x5c11b1111b7e11b1,0x5c1015c5c015155c,0x515152e11b1115c1,0x911b15c15c15c5c1,0x6222df3999d9d931,0x551b56b1e5393663,0x5eb50c50c5eb56b5,0x5a5a5556b585156b,0x565bb5bb555642df,0x5155518e51b5551b,0x55565555c5555c55,0xe51e61e1b1e13e56,0x322df65e162e55c6,0x1b2e11b111b111e6,0x191016b0e5c11b11,0xb1b11b111b1b1313,0xb1b31b21b01b2e11,0x522df5111b111b1f,0xdf5c5c515c0622df,0x10722df1021df021,0x5c15c30f1021df5c,0x10922df10e1b30f,0xdf030f01030f194f,0xfdb02f09d09d0a22,0xf360c22df30fb22d,0x2df30f30f030f630,0xe51b51b5030f30d2,0x565422df59d51512,0x1b11b30f151b1b56,0x515fb661bdaf1b9d,0x21df5c55c822df51,0xf19d130f65630f50,0x66e22df30f316193,0xbab67232df79d30f,0xb6ab2b4cf6562df2,0xf32cf68b63b63b68,0xe7932df3b2f60b2d,0xdf77d50df7d50df1,0xdf777412df9e7132,0x2df368b8b64e7232,0x2e70b2b2b0b34b03,0xb0bf22df63636baf,0xb32b33e70e8b0b68,0xb811767d81df2e70,0x1b1111b118118811,0x7b17915157015151,0x6b1b2e11b1113141,0x1101115156b56b5c,0xb5c5b55b5152e11b,0xc314c11b15c14c15,0x6636332df394caa4,0x5a58582e5854c4c3,0x6b5551553e5ba5a5,0xe11e5b0e6b72e50e,0x4e5151e5b1e61e73,0x2e5b52e5b2e5a55a,0xc5c7b3e75e11e5b5,0x7b7b5c3e7b5c27b5,0xc7b07b30f30f0e5c,0x7b25c7b5c7b5c7b5,0xb121df07b121df7b,0x7b20f29b220022e7,0x32df0e7b5c7b7b5c,0xb5c7b7b5b0c32dfb,0xc7b0d32df7b5b5c5,0x5c7b5c221df7b5c5,0xf7b121df411df05c,0x1df7b78f07b0e32d,0x32df0221df07b022,0x42dfdbe7f07070f,0xf9b9b0142df221df,0x21df0d50df9b221d,0xdf9b0242df221df2,0x88551e8552e80221,0x562e5411df5511e5,0x5eb8886b56b5881e,0x515556b5eb80c50c,0x6555a5a5842df56b,0x181b12e855bb5bb5,0x8585848481b81b81,0x1658558611df5855,0x56b76644942df65e,0x15712e5757556b75,0xf81b575755755757,0x81bfbf9872dfb42d,0xb1eb50c1c0c1ceb5,0x90df95556b1a7a76,0x90dfa90dfbb6bb6a,0x1bd42df9151b1b5a,0x5fb661b1e7fc1df1,0x6a90df5775775151,0x7731617117118b65,0x1e52e7c42dfa90df,0x82e572e57551de57,0xc50c5eb5851b555,0x6b5aa55a56b55eb5,0x5bb565556b56b575,0x61e71111b113e5bb,0x3e75e162e576e51e,0x588158556b1556b1,0x5151515155155185,0x86b6b18112d116b8,0x11888eb80c10c1eb,0xbb1bb11167f1a1a1,0x828281188113e831,0x1c18118188188484,0x2e1b3f2e11c18118,0x1b4e52344052df33,0xb51b5556bae513e5,0x515eb50c50c5eb56,0x55a5a57b5856b56b,0x1b3e13e5bb5bb565,0x162e5a1f6e51e61e,0x556b71e6152df65e,0x85588777c58556b7,0x557557c12df51571,0xb86b8a7a76b85757,0xdf211eb80c8b0c2e,0x21df8881141f25b2,0x1df2bb4bb4d21dfd,0x487887881822e8d2,0x1df8778778181848,0x7214171718b484d2,0xe52e7352dfd21df7,0x5575e572e513e574,0x50c5eb56b5a5a56b,0x57555155515eb50c,0x5bb5bb565856b56b,0x576e51e61e71e13e,0xf8585b83e75e162e,0x9e17e85b85b87e2d,0x88eb83b83b8eb1e8,0x82c8883c8a8a8881,0x83c00fe813e8482c,0xdf372e43c45e142e,0x47ab738e2dfab962,0xb3223433449b34ab,0xb43dab41e3c39b39,0x4acab29c43b43b4a,0xdfabab44d2dfabab,0xab3ca4aa0e3c4902,0x752dfab21e4bbf3c,0xc3c4ab4ab4ab2ab4,0x552df43424ab3c43,0x43c3c48e0dfcb4cb,0x415f2e3c23233c3c,0x81811fe2df111844,0xe11e89e17b4e1811,0x81818802df702df2,0x181c181181818181,0x18881c181181c181,0x30344652df31e05e,0xb1516b10344752df,0x181a1a1803fe1516,0x181e1eb10c10c1eb,0x31bb1bb1113c1a1a,0x21e3c111852df3e1,0x2e11c2e13c6e1323,0x2dfab743e3c1e13c,0xc44abab4ab47abe6,0xffb0bfb2297f48c8,0xfb0df22fb0df0b97,0xc43b43b4ab4abab4,0xdf2ab43c2df2ab49,0x4d4dab24dab0bad1,0x4c52dfabab2422e4,0x24ab24ab24ab0bab,0xdf0b40ba52df48c4,0xdf8c42fb0df4ad0,0x56f24f2b52df0bfb,0x444a4f22fb0df222,0x6b7b516b7b17b17b,0x7b17b17b17b5e151,0x1c1c14c2a2ac2a21,0xfe1df22ac2212211,0xc1c0c1ceb145f232,0x5f22e1a2a281eb10,0x2e145f45fbb2bb34,0x11c45f1ac1c11cac,0xc212121121145f1c,0x2ac32f52df45faca,0xdf6b22dd162df2ac,0xd90fdd526bdd5262,0xc612df22dde50dfd,0xfdd760dfddac22a,0xf0df290f243f4c2c,0xac22eaf2dd2df22f,0xf2760dfc0f2ac222,0xc20c90feb2c0fc0,0x212a2a282ebff0df,0x60dfc0f212a2a2ac,0xf0dfc0fc0fbb2bb7,0xacac22acac90f22f,0xf760df90fc0fc0f,0x760df2c0f1e2c0f9,0xac2362dfc0facac2,0xb551b551b1bac2ac,0xb556b1b551b6b1b1,0x1b511b5551b530f1,0xc61b51b55c1b55c1,0x1151b1b1e51b5655,0xb51b662e1b111b1b,0xb6b1eb50c1b0c1be,0x1ba0e1b6b181b2d1,0xbb6bb61b1bfbf1ba,0x1b51b1b51515fb1b,0x6191915c6561b55c,0xb19fb66462dffb31,0x6b17c1556b115157,0x5111551155515851,0x115157b115157b15,0x1156b11816b16b18,0x4f1b2e1762df115,0x1eb53661b0f1df1b,0x1a111555eb50c10c,0x1bb1bb1114c1df1a,0x51151c1511515153,0x2df31e1f6f2e11c1,0x4e81b55588336666,0x7b555155515881e5,0x855455565556d555,0x11b12e86b5886b58,0xb848481b81b81118,0x56b515eb80c50c5e,0x56555a5a57b5556b,0x58558585855bb5bb,0x2df65e1658558a1f,0x56b76b5575664496,0x8571e5712e58586b,0x8a571b711576b86b,0xe56446551e185b5b,0x5565655571e51511,0x77657]) (by decide +kernel)
def n38_d8_2 := decStates xRoots6 wBank 10 39 [0x1040bb84c7f1847f,0x813e010205f84,0x2ec271ec2009cbb0,0x19360c8f601032,0x8212ec20084bb00,0x198085f8000f13e0,0x402010b7008042fc,0x792c3f8243f92a3f,0x2080bf8507f3347,0x40d17e000404f8,0x72b47f0cc7f0687f,0x45f8142f8040513,0x3387f0000227cce0,0x6048004f8760013e,0x7402080b707c0027,0x817c290fc010205,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_2 : LevelN true n38_T 8 n38_d8_2 := n38_g8 (decHints n38_P 3608 [0xe5856b7556b75757,0x7575755755751511,0x151b1b56b7a76b7a,0x2f1df2e711bc62df,0xc8b0c8beb5fb661b,0xdc2dfd62df11eb50,0xdf555110bf671df,0xdfbb6bb6fc0dffc,0x757751515fc0dffc,0x71718b656fc0df57,0x554e855883e73161,0x1e572e575511e588,0x1812e86b5a86b5a8,0xc50c5eb848487878,0xb57555155515eb80,0x55bb5bb565556b56,0x6585587585585858,0x85b5b83e5b3e75e1,0xb55e5b55b5b82e5b,0x188585880e5b52e5,0x5eb8484878781181,0x55155515eb83b53b,0x2c52c56555a5a575,0x6585580e5b585855,0xe818115c813e75e1,0x6b56b5c6b111b111,0x182e11b15c15c515,0xcaf1b91b1111b181,0x62df11811831b31b,0x156b5c6b117f1117,0x1c62df5156b7b6b5,0x5b85b51888141310,0xd2f1885c15c15b5c,0x72dfa2f77172df31,0x72df36434372df32,0x8b2e7ab77ab3e734,0x7132df5e7be2df77,0xdf472df368b8b66e,0x572dfab388fabfd2,0x8b629f2e71e1dfab,0x6662df38b63b63b6,0xc1df6971df3fc2df,0xd2df6b62dfa62df0,0x7a7774cf623f62f5,0x68bf62df6363677a,0xdf3672df33e78b8b,0x5b5b767e4f2e7d71,0xd12df55b5b5ae5b5,0x851111b111e55e5b,0x4e5b1e62e1b58555,0x5b62e5eb1df2e50c,0x5557b5557b55e10e,0x1e6972df65545556,0x2df9e5b9e2df5b5b,0xa72df81eeb5e5bd1,0x88b81d1df18c72df,0xf2eeb1e5b484886f,0x8f18b19c2eebfb1d,0x9c44b72df9c3141d,0xb118118181b1188b,0xdfb32df7b7b1b111,0x522df517b7b51c32,0x1417b17b17b622df,0x84828082e18813e8,0xdf80c0e2d1881884,0x8cb1dfbb1df80e72,0xccf1888e9f484e9f,0xe9f014e9f196f010,0xf0d7f0d7f0482df0,0x82dfe9f582dfdb3a,0x9fe9f09c4e9f4446,0x1b580e9f44782dfe,0x657b57b51511eeb8,0xd7f8182d81eeb545,0xb1df6eeb48488af8,0x1c2f1d7f19c2eebd,0x8b9c9c4479f9c314,0x82df8bdbf8bf62df,0x12df8b19f8b9c8bb,0xbf22df8b192df8b7,0xdfc82df9c8b3b3b8,0xff82df552df9c8b1,0xdfa52df2d1dff61d,0x3bd90df09f01f292,0xf1dfd90df3bd90df,0xb9b1df9c092df9c7,0x92dfd82df1e2c0e3,0xdf3bd90df2bf18f3,0xcf91dfd90df3bd90,0xb5b5ae5b55b5b0e2,0x1111b111e55e5b55,0x51e61e71b5855585,0x3b5eb53b5eb5eb4e,0x10e5b62e50e5b3b5,0x52c56555a5a5755e,0x18181b1183e7552c,0xdf5b7b1b111b1181,0x2df515b7b515bd32,0x17b17b17b822df72,0x828082e18813e814,0x72dfeb8188188484,0x1df3b6ceb83b0ebe,0x4841d82d2d6c3bab,0x1d14c0104c18881d,0xd4c0a0a04c01d014,0x2c4592df1d492df1,0x444c1d1d02c2c1d4,0x2df373e39b39b01d,0xdf73de2dfce2df2b,0x9b30b1e32cf37961,0xab33cbcb339b39b3,0xe2df0e2df0c2df4b,0xc1df3e8fb8fab4b1,0xf34b1a2dfe92df37,0x13f4b4bb52df0b8c,0xf60f4b60f60f4b0b,0xe33b39c33b39c35c,0x490df0b30bd82df2,0xb1f360fcb3cb60f3,0x60fd0fa6f0b770df,0xf92dfd0f60f5b1df,0xbb1f32a2df0a2df,0xbf60f360f60f3a6f,0x2e101e10ce13337,0x13b1c3b13b4e1230,0x10101801111c11c,0xaa011011a1a4c01a,0x100033003a2df300,0x101118082e177b8e,0xb1c3b13b5e18182e,0x1013d01111c11c13,0x10187f0110101014,0x33004a2df300aa00,0x111b5e17b117b000,0x177b17e32df77b1b,0x7b17b17b17b922df,0x21e18008111c1c11,0x81181470df232200,0x1001df1c11cccf11,0xc470df14c1c11c4c,0x71df3d0470df1c11,0x10470df14c87f05,0x470df0a0a00470df,0x4c4c0470df30a8f,0x1b1b881b1b804c4c,0x6b051b6b91b01b98,0xe81b4491b01b951b,0xa288a0887c287c02,0x8ad8084848288088,0x3d80cadeb80c0eb,0xdf484711df83d3d8,0xd004c0a03d0a0711,0x88044711dfc8f003,0xb4bb4711df711df8,0x711df3d3d711df0b,0x2df23d03d44ca2df,0x9900925f9ad92907,0xf99009596b0506b,0x2d01df2ad210f91,0xa0826d1df209d2df,0x10f210f22002a280,0xebd01dfad00d01df,0x3d3d0cadeb00c0,0xd10fad10f10f3d3d,0x3d046f4c010fa,0xa03d0010f010f3d,0xb10fbb010f10f80a,0xa2df10f3d3d10f0b,0x85c11583d03d3d0e,0x16b1155155118558,0x1515130f1556b155,0x2d16b818813e8515,0x18848482808116b8,0x80c1eb80c1eb8188,0x8885c181185c1811,0xa11132e1ba1df2e1,0x31bb1bb11141f1a1,0xe2df570344fa2df3,0x77b57157712e577a,0x7557557556b7556b,0xd2df7b151b1b5575,0xcc2df7b81b7b11ba,0x9b661b1e77b7b81b,0x50c7beb7beb51515,0x7757750c7b0c7beb,0x7a16b7a18b6567b5,0x557b1617b717716b,0x79b7bbb6bb67b7b5,0xe576e514e571e53e,0x55851111b112e575,0xeb2e51e61e71b585,0x50c50c5eb50c5eb5,0xa56b5a5a562e572e,0x56b56b5755e156b5,0x113e755bb5bb5655,0xb111b1115c1111b1,0x1b1115156b56b7b6,0xe17b11b817b18111,0x152d1181a72df183,0x115c1015b05b55b5,0xb7b6b010101011b1,0x17b8856b7b6b5156,0xbf3007701417b17b,0x7be2df7700066066,0xe2df7766f7766fae,0xcd2df02628b64e7e,0xfc2df6ab27d1df20,0x7f24b2df23cf2ab6,0xdf8b6360639f2e73,0xb68b63b6b72df972,0x8b8b68b19f63b8b3,0xb3a1df2e703036e7,0x8f9b6d2df61b2df9,0x76777a7a777b2f63,0x32df0917b17b9029,0x80002a22df0900f,0xdf080e11df200218,0xe11df2d01c81ce72,0xe11df06c00482df0,0x8104c0171f71f00,0xa00071fecf3e08,0xc0001d404bcf71f0,0xdb2df71f092f0004,0x72df200071f40f00,0xb99009fc6c6c9291,0xf94c004c596b0506,0x2e11df26c271f940,0x4c0212a04c0a2200,0xf71f240f2bf1df20,0xfebe11df6c00e11d,0xc6ceb00c0ebd72d,0xc6c004c6c0ce11df,0x1f6c40f6c71f1af4,0x4c0080a04c0a07,0x2f0040f071f4a1df,0xb2df71f69f71f4c9,0xf0bbbb71f40fbb0c,0x117b04c4c04c4c71,0x16b7b516b7b7e17b,0x1c117b17b17b17b5,0x2004c22e1001111c,0xfeb2e1a9f323324c,0xc1ceb10c1cebf72d,0x1c11c4c10c301df0,0xa1a9f1c11ca9f14c,0x101010180a12d0,0xb2dfa9f4c0a0a04c,0xa9f3bb0fb2dfa9fe,0xc4c04c4ca9f0bbbb,0xb981b1b881b1b804,0xa32df6b91b1b01b1,0xf12df51b6b051b6b,0xb4491b01b4c022df,0x2a82d0a828803e81,0x6c88088484828081,0xeb80c0eb082dfeb8,0x804c80cf01df0c6c,0x1df484011df84c6c,0xfdb4c0004c0888f0,0x4c0011df044011d,0x1df1c2dfdb4c0a0a,0x11df4bb42c2df01,0x444c4c011df0bbbb,0x29ed2df272df204c,0xdf0922f9ec9e02df,0xdf9db9a12df90bd2,0x142df042dffd9c11,0xf222df9fd05c2df0,0xec29009c22dfb22d,0x2f0652dff2f270f2,0xf220f2db28d1df2f,0x70f20028d1df4d1d,0x2df70fec70f0070f,0x2df0e70fecdbec18,0xec70f0ec0682df58,0xec00492df0e70fec,0xf2f01d0b0fdb70f,0x1df000a8f0f2ff2f,0xbcf7b2dfbb0e1dda,0xbc0db2df058fdb00,0xfd372dffdc5f0bc0,0xbffd22fececfdf2f,0xd4c2dffd812dffd6,0xf332dfbcbcfdacff,0xfb0ff2f70fececf2,0xf1db0fb0f4d1dff2,0xcf1dfbcbcf2fac1d,0x2df70fec70fec70f,0xf70f70fec70fec28,0xb0f70fecbcec592d,0xcbc4a2dff2f1db0f,0xcb2df8b2df5a1dfb,0x5c02e16af26fbcbc,0x1111b1130f115151,0x5c0151515117b11b,0x1012d1181a82df18,0x7b010117f111b15c,0x66065c2df32e06b1,0xd4117c2df3110100,0x9fd2df472df20011,0xf09fc6c6c9f02df2,0x242df7947f90cd2d,0xf322df970fc2df07,0x98c2df9e22dfd22d,0xf26c24c004c032df,0x3f2ab0752dfab2f9,0x2df9c2df2e3fac2e,0x4c025e1df42f22e,0xcf9f00f9ff9f49f2,0xb079f782df9cf9f6,0xf9f3bf9f3b6c9c03,0xcf9f6cf9f6cf82df,0xdfab3d04c6c004c6,0x1bf014f01a2dfe92,0xf4c6a1df004c04c0,0xfbb2dfbcf9b2df68,0x64f95f7d2df0cb2d,0x4c04c012f063f4af,0xe1d36f4c72f0a0aa,0x1b51e19e530fce50,0xeb5eb2e51e61e1b5,0xc2e50c50c5eb50c5,0xc2df55e151562e55,0xb5ec2df61e5a5a5b,0x6fc2df655bbbb55b,0xf778b2e735f2e71e,0xf5e7232df6e7ee2d,0x8c2df368b8b6232d,0xf2e70cf2b2bfb3fb,0xb65d2df6abfbff1d,0x2df63636502dffba,0xb63e71e8b68b8b19,0xb63b6892df992df8,0x798f32b33b8b3b68,0xd2df607f38a1df2e,0x2e7676b1df333f66,0x572dfaba7bb7a7bb,0xdf2b4b8d8d2bab2b,0x5d5d2e2b6cf2b4b2,0xb72b5d2df2b72b2b,0xab4bab8dab432df2,0xf4bfab2e2df9c2df,0xbabc52dfabab5d1d,0xaf5d0afab9af4ba,0x2df0af002df0afab,0xd4b8d4b9af4d4b30,0xdf8d2b8d292df4b8,0xdf8d5d5d0af4b9a0,0x92dfb92df9c4b9a0,0xdf3b8d9c2b3b8da,0xd0af4b2b2b4b3b9a,0xbf4b8bf0af5d0af5,0xf4bb5f2b7d2df2b5,0xbb2b0eab0e8d7b1d,0xbbb8dbb8da0afa5d,0xf950f929672df2aa,0x92b92b99009980d,0x6d2df07342df7990,0x2df732df532df970,0xb22002fcf250f263,0x20a80df027e1df22,0xb07d2df0ab2102df,0xf50f00fcf602df2a,0xf50f2b50f392dffc,0xf50f00a80df57ffc,0x92dfd92df9cfcffc,0xbfcf3b50f9c03b0c,0x2a2df0a2dff92df3,0xa80df0b6f0e0f2b,0x1dfa80dfdcf00e2f,0x2b0ee2fb6fd0f0fa,0xe2fa0bb0e0f770df,0xb111ba0bbe2fbb0a,0xe1b4e11b1b0f2df1,0x11b1b16b1b15c6b0,0xb11b1b111b11b11b,0x1b1111b1b8111b81,0xb1811c72df1b815e,0x1b1b15c1b11b1b11,0xb5c1b11b1b15c1b1,0x1b816b1b16b5c6b1,0x1fb1b1b11b1ad2df,0xbd2dffb1e01b11b,0xfb30cd2dffb0fb3,0x15c6b2e10f2dfae1,0xee15c2e15c1116b1,0xc03fe16b116b5c6b,0x11b115c2e15c2e15,0x2df31e932e1f8f2e,0x8581e3fd2df2e3ed,0xc8fe2df7c7c2e81b,0x5848487c86d87c17,0x545656d57b515185,0xf1c81c7e2df81818,0x1df484821df8721d,0xf31413b1df16d172,0x821df448e2df821d,0xf11b111e5b0e6b6d,0xb558555851e10f2d,0x51551e5b1e61b771,0xf53e5b7e58557c5e,0x5b52e5b53e5b9e2d,0x5ae2df55e10e6b1e,0x7667be2df61e562e]) (by decide +kernel)
def n38_d8 : List (List Nat) := (n38_d8_0 ++ (n38_d8_1 ++ n38_d8_2))
theorem n38_l8 : LevelN true n38_T 8 n38_d8 := (LevelN_append n38_l8_0 (LevelN_append n38_l8_1 n38_l8_2))
def n38_x8 := toC16 n38_d8
set_option maxHeartbeats 0 in
theorem n38_len8 : 135 = n38_d8.length := by decide +kernel
def n38_d9_0 := decStates xRoots6 wBank 10 15 [0x70147f0047f0d87f,0x7e0e8fe190fe030f,0x1fd081fc3e1fc891,0x3f8083f8423d820,0x5f0087f08]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l9_0 : LevelN true n38_T 9 n38_d9_0 := levelStep_fast (nl := 135) (nx := n38_x8) (decHints n38_P 1332 [0xb1b7c8d71df1b6b8,0x80c80c8eb87c7c86,0xa8a3d7c82d7c7ceb,0xbb8bb47c8f91df7c,0xc81b85f1b8311df4,0xdf1b411df81b1b87,0x1b3d1b411df1b411,0x23f2e7c2e81b44fb,0x2b0df848487c83d8,0xdf83de1f82b0df8,0x484311df8511df2b,0xf62f3d3d06f311df,0x311df311df44311d,0xf6b73d311df4475f,0x2f6b713f01fa6f28,0xf34f11f83fb1f7c4,0xb0c3beb0f0df7ce5,0xe0f1eaeb0f0df0c3,0xfbbcdbbcdd0fd0fa,0x3b756f714f7d0fd0,0xead5f7738f778b3b,0xb3b0f0dfd0f7cd71,0xf4af95f18f0f0df3,0xcdd0f1ea24f7af62,0xf0df3b0f0dfd0fcd,0xbcd3bd0fcd3ea3b0,0xcdd0f2eae0fad0f3,0x2ea64fd0faad0fcd,0x2f6b163f198f16b1,0x10c10c1eb12d92fa,0xa1aac82f17c7c1eb,0x1bb355f1f4f651df,0x8f4e17b17b55f3bb,0xb17b17b17be7f110,0x2fa2f7c111c1c117,0x2facac7c23f7c7c9,0x11211df155f337c0,0xf1c11c32f11211df,0x55f1c11c55f1211d,0x5f124f7af1aca5f1,0xf333af55f55f3135,0x12fb6f46f6b7ac55,0xeb701dfaaa6b7c1f,0xfeb701df0c3b0c3b,0x4f21f7bf26f82ff5,0xb0e4da7cad6f43f3,0x7c716f74d4dbb4db,0xa36f758f78b3b3b7,0xdf3b3b7c4d74d71e,0x7ca02f7c6af7c701,0xdf3b701df1e4d2ea,0x4d3b4d4d3ea3b701,0xf4daa1e4d1ea4d3b,0xe5b1e6b7c6b2eab2,0xf17c85b5b0c5b0c0,0xa77c8081df17c887,0xbb8bb47c81bf7ca8,0x9e6b7c0e6bc21df4,0x7c81e5b5e6b961df,0x48487c87817c8f7f,0xc21df2e5b41f2e5b,0xdf314156f1711e5b,0x6b7c21df4753fc21,0x3f593f1b7c56be8f,0xb0c5b0c0e5b7c1b6,0xfa5a754f50e6b5b5,0xbb6a21df52bff61d,0x1df2e6ba21df6bb5,0xbe8f0e6b5b2e6b96,0xba21df2e6b51f5e6,0xe7f11bb8f88f11e5,0xe5bfb661b36f771b,0xe5ba21df2e5beaf2,0xa21df3161d5f1711,0x6ba6b7a21df674bf,0xc0e5b77c1f5777c5,0x57154f55b5b0c5b0,0x7921df50e6b7113f,0xb71df6b6b77bb5bb,0x4e6ba0e6b51f9e6b,0x1b1ea11b17f11e5b,0x1df5b3ea1e5bfb66,0x3ea31611ea1e5b92,0xb1cbf7cd81df16b8,0x11881b187c86b7c6,0x81417b13c17b1e18,0xeb80c80c8eb87c7c,0x7ca8a3c7c855f7c1,0x1df4bb8bb47c848f,0x17c8d3f7c7c1e842,0x181848487c83c87c,0xf8521df1c83cc6f8,0x13c1421df484421d,0x4b4f421df314118f,0xb3f1b6b83c421df4,0x3b3b8871b87c86b7,0xa1b7471ea1b71b78,0xeb80c3b0c3beb8aa,0xc5f7c7c88bf7c7c8,0xbb8bb47c0df8a7ca,0x87c883b3b87c0df4,0xb83b848487c3ea7c,0xf3b83b7c0df83ea3,0xdf447c0df1ea7c0d,0x6b6b7c3e6b3ea7c0,0xb1df6b6b5b2e6b7c,0xdf2e6bb71df5e6b5,0xfa3f11e5b0e6be21,0x6f771b185f1b3b1d,0xc5b0c0e5bfb661b1,0x5f168f594f15b5b0,0x5a7a505f78f63f56,0x5bb6bb5e21df6c1f,0x2e5b15f2e5be21df,0x114f1711e5be21df,0x1df6773fe21df316,0xb5b41f5b15f5b7e2,0xaeaf5bd2f5beb5b3,0xbeb501df5b2c5b1e,0x2fe1fd8fc6feb3b3,0x1df2c2c501df1ea3,0xeb0e0c3beb3beb50,0x501df3beb3b501df,0x1df2c2c501df1ea,0xb113b3b117173ea5,0x7154f16b13a1df16,0x3b3b117171ea1711,0xc44f8a1dfc2f7c11,0x6fe91df96f182f17,0xf33d60df1eaa5f10,0x3beb10c3beb1d60d,0x60df13ea3b13b10c,0xf1ead60df3b13bd,0xf3bb1bb3d60df1ae,0xea3131e0f3ead60d,0x8fae6b5b1df6b6b3,0x1e5b5e6be8f6b6be,0xb08f11babf4a1df1,0xb72f1b7c568f57c1,0x3e5bfb661b58f771,0xc0e5b0c5be6fa4f,0x1df2e5bd2f5b0c5b,0x38f1710e6b1e5bb2,0x3f5a7a5c8f7b3161,0xdf5bb6bb5b21df61,0xf675a1dfb21dfb21,0xc3b1dfa3f5c7b21d,0xa1df5c1e2df7f7c5,0x6b5cb8f88f5cabf4,0xb5c68fecf6bc71df,0xdf0bf671df571df6,0x1d5c17f4c4c5c871,0xd3f7c7c1e2db0f1d,0x55fa2f92fa2f7c7c,0x1d7c6af4c4c7c92f,0x4ff6feb4e2db0f1d,0xc2d0c2deb2d0c2dd,0xe2db0f2e2dd8f2d0,0xc4ce91df96f0e7c1,0xd1db0fb0f4af95f4,0xc9bf6a1dfb0fb0f1,0xcfb0f34ff1fa4ca4,0xf1dbb1dba1dfb0fd,0xda1df0eb0fbbbbb0,0x3f773f74cb0f1d1d,0xf75a1df78b3b3b75,0xea971df7fa1df74b,0xf700df3b3b700df1,0xfaf3af75fda1dfb4,0x2eaf51dfb5f0b1df,0xb700df3b700dfb2f,0x700df3be4f700df3,0xfb91df3ea700df3b,0xba64f2ea03f33ff8,0xab]) n38_cfg n38_l8 n38_len8 rfl (by decide +kernel)
def n38_d9 : List (List Nat) := n38_d9_0
theorem n38_l9 : LevelN true n38_T 9 n38_d9 := n38_l9_0
def n38_x9 := toC16 n38_d9
set_option maxHeartbeats 0 in
theorem n38_len9 : 15 = n38_d9.length := by decide +kernel
def n38_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l10_0 : LevelN true n38_T 10 n38_d10_0 := levelStep_fast (nl := 15) (nx := n38_x9) (decHints n38_P 51 [0x6b0c6bf1f6b62f6b,0xba6b34f6b06f6b0c,0x1e0cbb6bbb6b01f6,0xa42f11fb5f75f13f,0xc23f2e0c1ebb21fa,0x3faae1f1e0cbb2e0,0xabbbba85f2ebb3]) n38_cfg n38_l9 n38_len9 rfl (by decide +kernel)
def n38_d10 : List (List Nat) := n38_d10_0
theorem n38_l10 : LevelN true n38_T 10 n38_d10 := n38_l10_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 11 := lowSearch n38_B n38_l10 (by decide +kernel)

def raw : Nat := 17344469153884401356
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n38_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 25) (p3 := 57)
    (by decide +kernel) (by decide +kernel) n38_B n38_L h hlt

end PEqualNP.Outside.V_meta_130103__k13

theorem PEqualNP.Outside.V_meta_130103__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17344469153884401356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17344469153884401356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130103__k13.upper, PEqualNP.Outside.V_meta_130103__k13.lower⟩
