import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129071__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o oR dR o0 kz uz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  let d := bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM oR dR o0 o : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  if !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k rlen then some hs else
  let o0 := Nat.lor oR kz
  if Nat.blt k (Nat.add rlen 1) then
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs
  else
    let oA := Nat.lor o0 kaM
    match (if Nat.blt k (Nat.add rlen 2) then some hs
      else chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
def lazyD (oR dR o0 kz kaM kbM : Nat) (ja jb : Bool) : Nat :=
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o oR dR o0 a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o (lazyD oR dR o0 kz kaM kbM ja jb)) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oR dR o0 oM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM oR dR o0 oM ja jb hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1)
  · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
      (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
    intro ex; rw [List.map_append, hfstR]
  have hblt0 : Nat.blt k (s.length - 2) = false := by
    rw [rlen_eq]; cases h0 : Nat.blt k (prefWs ++ bsWs).length
    · rfl
    · rw [Nat.blt_eq] at h0; omega
  unfold chkOpKill at hchk
  simp only [hblt0, Bool.false_eq_true, ↓reduceIte] at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  have doFF : ∀ {hs0 hs1 : List Nat}, ja = false → jb = false →
      chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs0 = some hs1 →
      Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
    intro hs0 hs1 hja hjb hbr; subst hja hjb
    cases hu : u
    · subst hu
      exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) hbr
    · subst hu
      obtain ⟨vz, hvz⟩ := hwz rfl
      let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
      exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq
        (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => exCov_snoc hexR hvz)
        (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
        (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
        (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hbr
  cases hblt1 : Nat.blt k (Nat.add (s.length - 2) 1)
  · simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
    set oA := Nat.lor o0 kaM
    cases h1 : (if Nat.blt k (Nat.add (s.length - 2) 2) = true then some hs
        else chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact doFF rfl rfl hchk
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h3
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h2
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
          · have hblt2 : Nat.blt k (Nat.add (s.length - 2) 2) = false := by
              rw [rlen_eq]; simp only [bl, Bool.cond_true] at hfit
              cases h2b : Nat.blt k (Nat.add (prefWs ++ bsWs).length 2)
              · rfl
              · rw [Nat.blt_eq] at h2b; change k < (prefWs ++ bsWs).length + 2 at h2b; omega
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte] at h1
            cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h1
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
                (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
                (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
  · simp only [hblt1, ↓reduceIte] at hchk
    rw [Nat.blt_eq, rlen_eq] at hblt1
    change k < (prefWs ++ bsWs).length + 1 at hblt1
    cases ja <;> cases jb
    · exact doFF rfl rfl hchk
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_true] at hfit; omega
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xf0f0f0f000000000,0xcccc0000cccc,0xcc00cc00cc00cc,0xcccc0000cccc0000,0xffff00000000,0x3333000033330000,0xffff000000000000,0xffccffccffccffcc,0xffffff00ffffff00,0xcccccccc00000000,0xffffffffff00ff00,0xaa00aa00aa00aa,0xffffccccffffcccc,0xcccccccccc00cc00,0xcccccccc,0xf0f00000f0f00000],[0xffffffffffff0000,0x3333333300000000,0xaa88aa88aa88aa88,0x8888888888888888,0xf0f0f0f00000000,0xf0f00000f0f0,0xffff00ccffff00cc,0xaaaa0000aaaa,0x3030303030303030,0x2222222222222222,0xc0c0c0c0c0c0c0c0,0xffffffffcccccccc,0x5544554455445544,0xcccc0000cccccccc,0xffffcccc00000000,0xf000f000f000f0],[0xffccffccff00ff00,0xffff0000ff00,0xffffcccccccccccc,0xff00ffffff00ff00,0xf0f0c0c0f0f0c0c0,0xffff0000cccc0000,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xff00ff00ffccffcc,0x3333ffff00000000,0xffffccccffff0000,0xaaaa0000aaaa0000,0xeeeeeeeeeeeeeeee,0xff00ff00000000,0xffff0000,0xffffaaaaffffaaaa],[0xf0f0000000000000,0x3030f0f03030f0f0,0xf0f0f0f0c0c0c0c0,0xa0a0a0a0a0a0a0a,0xcccccc00cccccc00,0x4444444444444444,0xee00ee00ee00ee,0xcc000000cc,0xfff0fff0ff00ff00,0x2222aaaa2222aaaa,0xf0f0f0f0,0xa0a0a0a0a0a0a0a0,0xffff0000cccc,0xffff00cc00cc00cc,0xf0f000000000,0xcc00cc00cc00cc00],[0x5555000055550000,0xf0f0f0f00000f0f0,0xff000000ff00,0xcccccccccccc0000,0xffff0f0f00000000,0xccccffffcccccccc,0xcc00cc00000000,0xcc00cc,0xffc0ffc0ff00ff00,0xfcfcccccfcfccccc,0x5555555555005500,0xffcc0000ffcc,0xffff00cc00000000,0xf0f0f0f030303030,0xf0f0f0f0f0f00000,0xffffffffaaaaaaaa],[0xccccffff00000000,0xf000f000f000f000,0xff00cc00ff00cc,0xfcfc0000cccc0000,0xffffcccc,0xcccc0000ffff0000,0x3030303000000000,0xeeeeaaaaeeeeaaaa,0xccccffffcc00ff00,0xf0f0c0c000000000,0xf0f0f0f0f0f0,0xf0f0c0c0c0c0c0c0,0xffccffcc00000000,0xcccc0c0ccccc0c0c,0xfcfcfcfccccccccc,0xf000f000f000f00],[0xaaa0aaa0aaa0aaa0,0xff000000ff0000,0xff00ffccff00ffcc,0xf0fffff00000000,0xffc0ffc0ffc0ffc0,0xffffffffcccc0000,0xddddccccddddcccc,0xff33ff3300000000,0xffff0000ffffcccc,0xffff333300000000,0xc0c0c0c000000000,0xf0f0000ffff0000,0xeeee0000eeee,0x8888cccc8888cccc,0xffff00cc,0x5550555055005500],[0xf0f000c0f0f000c0,0xccccfcfcccccfcfc,0xcccc00000000,0xc0c0c0ccccccccc,0xfffff0f0ffff0000,0xffcc0000ffcc0000,0xb0b0b0b0b0b0b0b0,0xccccffffcccc0000,0x5500555555005500,0x3333000000000000,0xcccc0000cccc00cc,0xffffc0c0ffffc0c0,0xffffffff00cc00cc,0x3030f0f000000000,0xff00000000,0xff000000ff000000],[0xffccff00ffccff00,0xeeee0000eeee0000,0x3300330033003300,0xf0f0a0a0f0f0a0a0,0xccc0ccc0cc00cc00,0xffffccccffffcc00,0xaaa0aaa0aa00aa00,0xcfcf0000cfcf0000,0x3f3f3f3f00000000,0xff33ff33ff00ff00,0xccccccccffffcccc,0xffff8888ffff8888,0xffff4444ffff4444,0xcccc8888cccc8888,0xcccc4444cccc4444,0xf0c0f0c0f0c0f0c0],[0xf0f000c000000000,0xf0f0f0f000c000c0,0xf0fffff0f00ff00,0xfcfccccccccccccc,0xffff0000cccccccc,0xcccccccccccc,0x33330000ffff0000,0xf0f0f0f0a0a0a0a0,0xff00fff0ff00fff0,0x3333330033333300,0xf0f0f0f0f000f000,0x5050505050505050,0xaaaaaaaa00000000,0xaa22aa22aa22aa22,0xaaa0aaa0aaa0aaa,0xff0aff0aff0aff0a],[0xff33ff00ff33ff00,0xffffcccc0000cccc,0xffff2222ffff2222,0xdddddddd00000000,0xcfcfcfcf00000000,0xffccffcc,0xffffffccff00ff00,0xff00ffccff00ff00,0xcccc0000cc00,0xfcfc0000cccc,0x33003300000000,0xa0a0a0aaaaaaaaa,0xffffff0000000000,0xff00ff00ff00ff0,0xaa00aa00aa00aa00,0xcc00cccccc00cccc],[0xcc88cc88cc88cc88,0x33ff000033ff0000,0x33cc33cc33cc33cc,0xf0f03030f0f03030,0xffff0000ffff00cc,0x33ff00cc33ff00cc,0x3333000033ff0000,0xf0f0f0f0cccccccc,0xf0f0f0fffff0000,0xdddd0000dddd0000,0xf0f0f0c0f0f0f0c0,0xffffffcc00000000,0xffff00ccffff0000,0xffffffff33330000,0xfcfcf0f0cccc0000,0xfff00000ff00],[0xcfcf0f0fcccc0000,0xaa88aa88aa00aa00,0x5544554455005500,0xaa00aaaaaa00aa00,0x303030f0303030f0,0xfafafafaaaaaaaaa,0xff30ff30ff30ff30,0xffffffccffffffcc,0xcccc,0xc0c0c0c0f0f0f0f0,0xffff3333ffff0000,0xcc00cc00cccccccc,0xffff00ffffff0000,0xff00ff00ff0000,0x2a2a2a2a2a2a2a2a,0xff330000ff330000],[0xaaaaaa00aaaaaa00,0xff88ff88ff88ff88,0xffaa0000ffaa,0xff00ffaaff00ffaa,0x8888aaaa8888aaaa,0x888800008888,0x22aa22aa22aa22aa,0x30f030f030f030f0,0xf0f0f000f0f0f000,0xf0f0c0c00000c0c0,0xf0f000c000c000c0,0xf0fffffff00ff00,0xffffcccccc00cc00,0xf0f08080f0f08080,0xf4f4f4f444444444,0xf0f0a0affffaaaa],[0xffffffcc,0xff00ff00cc00cc,0xaa00aa88aa00aa88,0xccccfcfccccccccc,0xf0f0c0cffffcccc,0xfcfccccc,0xf0f0c0c0f0f00000,0xff00ff00ff00ffcc,0xfcfccccc00000000,0xffffff00ff00,0xccccffffccccffcc,0x3030f0f00000f0f0,0xa0aaaaaaaaaaaaa,0xccccc0c0cccc0000,0xffffffffcccccc00,0xff00cc00cc00cc],[0x7777777700000000,0xcccccccc0000cccc,0xbbbb0000bbbb0000,0x4c4c4c4c4c4c4c4c,0xffffa0a0ffffa0a0,0xeeeecccceeeecccc,0x5555ffff00000000,0x3333222233332222,0xffff555500000000,0xffff0000aaaa,0xcccccccc88888888,0x3333333322222222,0x3f3f00003f3f0000,0xffff3030ffff3030,0xffffffffffccffcc,0x30003000300030],[0x3333333333330000,0xffff00000f0f0000,0xffff0000fffff0f0,0xf0f00000f0f0f0f0,0x3333333333003300,0xc0c00000c0c0,0xffffffff0000cccc,0xc0c0f0f0c0c0f0f0,0xffffff00ff00ff00,0x33333333cccccccc,0xccccccccffff0000,0xc0ccccc0c0ccccc,0xffffffffffffff00,0x333333ff00000000,0x2a222a222a222a22,0x3f003f003f003f00],[0xa000a000a000a00,0xf0faf0faf0faf0fa,0xa0aaa0aaa0aaa0aa,0xcc000000cc0000,0x3330fff03330fff0,0xffa0ffa0ffa0ffa0,0xffaaff00ffaaff00,0xff55ff00ff55ff00,0xeeaaeeaaeeaaeeaa,0xfff0ff00fff0ff00,0xf0f0c0c0c000c000,0xf0f000cffff00cc,0xffff000000cc00cc,0x3333000033ff00cc,0xf0f0c0c0f0f0c000,0xccccfcfccc00fc00],[0x6666666666666666,0x22222222eeeeeeee,0xeeee0000eeeeeeee,0xffffddddffff0000,0xdddddddddddd0000,0x2222ffff22222222,0x80808080cccccccc,0xffff5f5fffff0000,0x88880000cccccccc,0x5555aaaa5555aaaa,0xeeeeccccaaaa0000,0xaaaa0000eeeecccc,0x5555ffff55550000,0xddddcccc55550000,0xaa80aa80aa00aa00,0x5540554055005500],[0xff3fff3fff00ff00,0xffff3f3fffff0000,0x3f3f3f3f3f003f00,0x3f3f3f3f3f3f0000,0x30303030cccccccc,0xcfcfcfcfffff0000,0xffcfffcfff00ff00,0xffffcfcfffff0000,0xcfcfcfcfcf00cf00,0xcfcfcfcfcfcf0000,0xf0f0f0f0f0c0f0c0,0xffff0000ffcc,0xf0f0f0f000300030,0xffffffccffff0000,0xffccffccffcc0000,0xffcc0000ffccffcc],[0xffff00cc000000cc,0xf0f0f0f00000f030,0xccffff00000000,0xf0fc00ccf0fc00cc,0xf0fc00cc00cc00cc,0xcc00cc00cc0000,0xcc000000cc00cc,0xff33ffffff00ff00,0x3333ffff0000cccc,0xffff3333cccc0000,0x3333ffff3300ff00,0x3333ffff33330000,0x33330000ffffcccc,0xffffcccc33330000,0xffffccccff00cc00,0xf0f0c0c0ffffcccc],[0xf0f0f0f00000c0c0,0xcccccc00cc00cc00,0xffccffffff00ff00,0xffffffccffffff00,0xffcc0000ff00,0xf0f0c0cffff0000,0xff00cc00ff0000,0xcfcfccccffff0000,0xf0f00000cccccccc,0xffffff00ffccff00,0xffffff00ffffffcc,0xff000000ff00cc,0xf0f00000fcfccccc,0xf0f0ccccfcfc,0xc0c00000cccccccc,0xffffcfcfcccccccc],[0xc0c0cccccccc,0xffffff0fff00ff00,0xffff0f0fff000f00,0xfcfc0000cccccccc,0xffccffc0ffccff00,0xc0c0cccc0000cccc,0xcccccc00cccccccc,0xffffcc00ffffcccc,0xcccc00cccccc0000,0xffccffccffccff00,0xfcfcf0f0cccccccc,0xffccff00ffccffcc,0xcc00cccccc00cc00,0xf0f0c0c0c0c0c0c,0x7777000077770000,0x5f5f5f5f00000000],[0x4444cccc4444cccc,0xcccceeeecccceeee,0x3030b0b03030b0b0,0xffff0000aaaa0000,0x5540554055405540,0xffffc0c0ffff0000,0x3030000030300000,0xff30ff30ff00ff00,0xfff0ffc0fff0ffc0,0xaaaaeeeeaaaaeeee,0x444400004444,0xaaaa2222aaaa2222,0x5500554455005544,0xeeeeeeeeaaaaaaaa,0x22222222aaaaaaaa,0xff000000cc],[0xff00ffffff00ffcc,0x5500555055005550,0xcccc0c0ccccccccc,0xff00fff0ff00ff00,0xffff0c0cffffcccc,0x3330333033003300,0xcfcfccccffffcccc,0xaaaaffffaaaaaaaa,0xaaaa0000aaaaaaaa,0xffffff00,0xffffffff0000,0x3030f0f030303030,0xc000c000c000c0,0xf030f030f030f030,0xf0000000f0,0xf000f000000000],[0xaa00aa00aa00aa0,0xccc0ccc0ccc0ccc,0xccc0ccc0ccc0ccc0,0xf300f300f300f300,0xfaf0faf0faf0faf0,0xfcccfcccfcccfccc,0x3330333033303330,0xfcfcfcfcfcfcfcfc,0xaaaaaa00aaaaaa,0xcccccc00cccccc,0xfff0f0f0fff0f0f0,0xf500c400f500c4,0xf5f500c4f5f500c4,0xfff5ffc4fff5ffc4,0xcece0a0acece0a0a,0xf5f5c4c4f5f5c4c4],[0xcc88ffaacc88ffaa,0x2020a0a02020a0a,0xfffcfff0fffcfff0,0xfff0ccc0fff0ccc0,0x88008800880088,0xff22ff22ff22ff22,0xaa000000aa,0xaaaa8888aaaa8888,0xaa0aaa0aaa0aaa0a,0xaa00aaaaaa00aaaa,0x30f0000030f00000,0xf0c00000f0c00000,0xee00ee00ee00ee00,0xff44ff44ff44ff44,0xbb00bb00bb00bb00,0x3322332233223322],[0xf0a0f0a0f0a0f0a0,0xddccddccddccddcc,0x88cc88cc88cc88cc,0x5500550055005500,0xf00ff000f00ff00,0x5555550055555500,0xf0f000c000cc00cc,0xccc0ffffcc00cc00,0xccccfcfccc00cc00,0xfcfc4c4cfcfc4c4c,0xcfcf8080cfcf8080,0xffccff80ffccff80,0xcfcf0f0f8a8a0a0a,0xf0f3f3f0a0a2a2a,0xcfcfc0c0ffffc0c0,0xcfcfc0c0cfcf0000],[0x5577557755445544,0x330033ffccffcc,0xf0f0fff300000000,0xf0f000c0ffff00cc,0xff33ff3300cc00cc,0xff33ff33cccccccc,0xcc00ccffff0000,0xffffcccc00cc00cc,0xffff00cccccc00cc,0xffff0fcf00cc00cc,0xffff00cc0fcf00cc,0xf0f000c000c000c,0xaa20aaa0aa20aaa0,0x5510555055105550,0xcfcf0f0fcf000f00,0xaa22aaaaaa00aa00],[0x5511555555005500,0xdddd5555ddcc5500,0xaaa0aa80aaa0aa80,0x5550554055505540,0xf0f3f3f0f003f00,0xaaaaaa88aa00aa00,0x5555554455005500,0xaaaa6666aaaa6666,0xffff33330000cccc,0xffff3333cccccccc,0xccccffff0000,0xffff00000000cccc,0xf0f0cccc00000000,0x33330000cccccccc,0xccc0fff0cc00ff00,0xf0f0f3f300000000],[0xf0f0c0c0ffff0000,0xffffff00cccccccc,0xaa00aaaaaa00aa88,0xf0f00000cccc,0xf0f0cccccccc,0xcfcf0f0fffff0000,0xcccc00ccffff0000,0xfcfc0c0cfcfccccc,0xfcfc0c0ccccc0c0c,0x3c3c3c3ccccccccc,0xcfcfc0c0ffff0000,0x3f3f3f3fff00ff00,0x3f3f3f3fffff0000,0xfcfc0c0ccccccccc,0x202aaaa2222aaaa,0xfffcff00ffccff00],[0x303ffff00000000,0xfcfc00000000,0xcfcfcfcfff00ff00,0xf0ff0f0ffff0000,0xf0fffffffff0000,0xffff0f0fff00ff00,0xc0c0c0c00000cccc,0xcfcfcf0fcccccc00,0xf0f0c0c0cccccccc,0xcfcf0f0fcccccccc,0xffffff0000,0xffffffff00,0xffffcc00cccccccc,0xfcfcf0f000000000,0xffff7777ffff0000,0x7777444477774444],[0xbbbb8888bbbb8888,0x7777777744444444,0xffff888888888888,0x7777777777770000,0x88888888ffff8888,0x8888ffff88888888,0x2222eeee2222eeee,0xeeee2222eeee2222,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xeeeeeeeeeeee,0xffff222222222222,0x22222222ffff2222,0xf4f44444f4f44444,0x4444f4f44444f4f4,0x4f4f4f4f44444444],[0xffff444444444444,0x4444ffff44444444,0xffff4c4cffff4c4c,0xcccc8080cccc8080,0xdfdfccccdfdfcccc,0xdfdfdfdfcccccccc,0xddddffffcccccccc,0x5555cccc5555cccc,0xaaaaccccaaaacccc,0x5555ffff4444cccc,0xbbbb3333aaaa0000,0x3f3f2a2a3f3f2a2a,0xcfcf8a8acfcf8a8a,0x3333aaaa3333aaaa,0xccccaaaaccccaaaa,0x33332222ffffaaaa],[0xcccc8888ffffaaaa,0xf0f0a0a0ffffaaaa,0xaaaaffffaaaa,0xffffddddcccccccc,0x8888cccccccc,0xcccceeee0000aaaa,0xffff5555cccc4444,0xaaaacccceeee,0x3333bbbb0000aaaa,0xd5d5c0c0d5d5c0c0,0x7575303075753030,0x7777333355550000,0xb0b0b0b030303030,0xffff4444ffffcccc,0xcccc8888cccc0000,0xf0f0a0a0f0f00000],[0xddddccccffffcccc,0x3f3f3f3f2a2a2a2a,0xcfcfcfcf8a8a8a8a,0x3333ffff2222aaaa,0xffffccccaaaa8888,0xcccc00008888,0xffff3333aaaa2222,0xccccffff8888aaaa,0xffffccccffff8888,0xf0fffff0a0aaaaa,0xffff0f0faaaa0a0a,0xffffcccceeeecccc,0xcccc0000cccc4444,0xffffffc0ffffffc0,0xffc00000ffc0,0xffff00c0ffff00c0],[0xff00c000ff00c0,0xff00ffc0ff00ffc0,0x3f3f3f003f3f3f00,0xc0c0c0c0ffffc0c0,0xffffff30ffffff30,0xff300000ff30,0xff003000ff0030,0xffffffffcfcf0000,0x3030ffff00000000,0xcfcfcf00cfcfcf00,0x30303030ffff3030,0xfffff0c0fffff0c0,0xf0cffcc0f0cffcc,0xffccfffcffccfffc,0xffcc0f0cffcc0f0c,0xffccffccffcc],[0x33003300330000,0xffccffcc0000ffcc,0xffccffffffccffcc,0xfffff030fffff030,0xf0f000c0f0f000c,0xff33000000000000,0xffff000000cc0000,0xf0f0f0f0f030f030,0xffffff33ffff0000,0xccf0fc00ccf0fc,0xcc000c00cc000c,0xcc00cc00cc,0xff33ff33ff330000,0xcc00ccffff00cc,0xccffff00cc00cc,0xbabafafababafafa],[0x8a8a0a0a8a8a0a0a,0xff30fff0ff30fff0,0xcfcf0f0f00000000,0xbbbbffffaaaaaaaa,0x88880000aaaaaaaa,0x3030f0f00000000,0xfafaeaeafafaeaea,0xa0a2a2a0a0a2a2a,0xf0f3f3f00000000,0xccccffffcccc,0xffffeeeeaaaaaaaa,0x2222aaaaaaaa,0xf0f0c0c00000000,0xaa00ee00aa00ee,0xf0f0b0b0f0f0b0b0,0xfff0ff30fff0ff30],[0xf0f0f0f0f0f03030,0xffffff33ff00ff00,0xf0f0ccccf0f0cccc,0xffff3333ff003300,0xb0b0a0a0b0b0a0a0,0xf0f0f0f030300000,0xf0f0c0c0f0f0000,0x33333300ffffff00,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c,0xffffff00cccccc00,0xaaaa2222aaaa,0xf0f03030f0f0,0xaaaa00008888,0xaaaa0000aaaa2222,0xf0f00000c0c0],[0xf0f00000f0f03030,0xffffff0033333300,0xffffff33ffffff00,0xff330000ff00,0xff003300ff0000,0xcccccc00ffffff00,0xccccccccff00ff00,0xcccccc0ccccccc0c,0xcfcfffffcccccccc,0xcc00fc00cc00fc,0xffccff0cffccff0c,0xcc00ccc0cc00ccc0,0x3300333033003330,0xc8c8c8c888888888,0x3232323222222222,0xfafa0000aaaa0000],[0xfafa0000aaaa,0xcecececeeeeeeeee,0xc4c4c4c444444444,0xffff0a0affffaaaa,0xf5f5000055550000,0x3f3f0000ffff0000,0xf3f3000033330000,0xffff3030ffff0000,0xcfcf0000ffff0000,0xc0ccccccccccccc,0x3333303033330000,0xcc00cc00fc00fc,0xffccffccff0cff0c,0xffffccccffff0c0c,0xcccc0000ccccc0c0,0xff000000ff00f0],[0xffffcccccfcfcccc,0xfcfcfcf0fcfcfcf0,0xfcfcfcccfcfcfccc,0xc0c0ccc0c0c0ccc,0xffffffcccccccccc,0xcccccccccc,0xf0f0f0f0f0f0f000,0xf0f0f0f0000000f0,0x30f030f030303030,0xf0f000f0f0f00000,0xff33ff33ff33ff00,0xcc00ff00cc00cc,0xfcfcf0f0fcfcfcfc,0x3300333333003300,0xe0e0e0e0e0e0e0e0,0xecececececececec],[0x5f5f00005f5f0000,0xa0a0f0f0a0a0f0f0,0xeeeeeeeecccccccc,0x44444444cccccccc,0xffffaaaaffff0000,0x55550000ffff0000,0xeaeaeaeaeaeaeaea,0xbabababababababa,0xbbbbaaaabbbbaaaa,0x30303030f0f0f0f0,0xffff000033330000,0xbbbbbbbbaaaaaaaa,0x88888888aaaaaaaa,0xfafaaaaafafaaaaa,0xaaaafafaaaaafafa,0xa0a0a0a000000000],[0xccccccccfcfcfcfc,0xcccccccc0c0c0c0c,0xff00ff00fff0fff0,0xccffccffcccccccc,0xf000f000f0f0f0f0,0xffffaaaaaaaaaaaa,0xaaaaaaaaaaaa]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 10 1 [3]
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
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d4_0 := Packed.states n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 3) rfl rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[(n3_T,[])],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,0x20]
def n3_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := Packed.states n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[(n4_T,[])],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,0x20]
def n4_QM : List Nat := [1,2,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := Packed.states n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n6_T : Nat := 0x3e3e3e3e3e3e3e3e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[(n6_T,[])],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x10,0x20]
def n6_QM : List Nat := [1,0x40,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := Packed.states n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n9_T : Nat := 0x9898989898989898
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[(n9_T,[])],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x10,0x80]
def n9_QM : List Nat := [1,2,4,0x20,0x40]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n9_d3_0 := Packed.states n9_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n11_T : Nat := 0xbcbcbcbcbcbcbcbc
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[(n11_T,[])],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,0x10,0x20,0x80]
def n11_QM : List Nat := [1,2,0x40]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n11_d3_0 := Packed.states n11_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0xbebebebebebebebe
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[(n12_T,[])],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n12_QM : List Nat := [1,0x40]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 1 3 6 2 4 (mkRep 2 6) (2^(6*2)-1) n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n12_d3_0 := Packed.states n12_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n15_T : Nat := 0x188018801880188
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x80,0x100]
def n15_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 2 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d5_0 := Packed.states n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x3e0]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n22_T : Nat := 0x380038003800380
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n22_B n1_B n1_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[(n22_T,[])],[[],[1]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [0x80,0x100,0x200]
def n22_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 2 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d5_0 := Packed.states n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x3e0]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 := lowSearch n22_B n22_l5 (by decide +kernel)

def n23_T : Nat := 0x388038803880388
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[(n23_T,[])],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x80,0x100,0x200]
def n23_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 1 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := Packed.states n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n26_T : Nat := 0x898089808980898
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n26_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n12_B n12_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[(n26_T,[])],[[],[0]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x10,0x80,0x800]
def n26_QM : List Nat := [1,2,4,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 2 3 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0,1]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d5_0 := Packed.states n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 2 [0x10]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 := lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0x8a008a008a008a0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[(n27_T,[])],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [0x20,0x80,0x800]
def n27_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 1 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d4_0 := Packed.states n27_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 := lowSearch n27_B n27_l4 (by decide +kernel)

def n29_T : Nat := 0x8b008b008b008b0
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n29_B n3_B n3_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[(n29_T,[])],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [0x10,0x20,0x80,0x800]
def n29_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 2 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d5_0 := Packed.states n29_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 := lowSearch n29_B n29_l5 (by decide +kernel)

def n30_T : Nat := 0x8b808b808b808b8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[(n30_T,[])],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n30_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 1 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n30_d4_0 := Packed.states n30_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 := lowSearch n30_B n30_l4 (by decide +kernel)

def n31_T : Nat := 0x8e008e008e008e0
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0x8888888888888888,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 3) n31_B n0_B n0_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[(n31_T,[])],[[],[0]],[5,6,7,11],[0,1,2,3,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x20,0x40,0x80,0x800]
def n31_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 2 4095 4 12 4096 (mkRep 12 4) (2^(4*12)-1) n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0,5,12,10,4,22,24,7,11,13,31,17,6,9,14,32],[2,3,23,8,26,27,33,37,18,20,25,30,15,16,19,40],[34,35,36,41,39,45,52,56,21,57,58,50,54,28,29,67],[42,47,65,66,43,48,51,55,38,44,75]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d2_0 := Packed.states n31_I wBank 10 2 [0x4381f226401f22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxHeartbeats 0 in
theorem n31_len2 : 2 = n31_d2.length := by decide +kernel
def n31_d3_0 := Packed.states n31_I wBank 10 20 [0x233381f2a098ce2a,0x3a4c8803e468783e,0x107c8c9d07c98512,0x13c0f953224f1622,0x2617c1f230989e2a,0x58568d95a2e288c0,0x7c8c6007c9992180,0x40f9195a2f9195a0,0x10e1e44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 2) (nx := n31_x2) (decHints n31_P 4 [0x6b145b]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 20 = n31_d3.length := by decide +kernel
def n31_d4_0 := Packed.states n31_I wBank 10 37 [0x2b83b2e43c7cce1e,0x3e1d83e561307656,0x2c3302cb9931f440,0x20f8660f9584c199,0xae07c9c512b89d9,0xa20593a223e4e8f,0x2e654512d07c0b27,0x220f9593c3c2893c,0x7c7c5117c9c1f1f1,0x4130a256130a24e2,0x1962d1807826180b,0x130be561303e4e13,0x5f07c9c261f1447c,0x78be0f918be0f958,0x1121]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 20) (nx := n31_x3) (decHints n31_P 47 [0xb71b11167b546b5b,0x20c33832b8bab9b8,0x90b2c1ca83bbb91e,0x3cdb1c3b22cb0b0b,0xeb8c4cfbeb1]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 37 = n31_d4.length := by decide +kernel
def n31_d5_0 := Packed.states n31_I wBank 10 8 [0x47cae1f0cc7c3b1f,0x3e3e130f8a23e05,0x5f1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 37) (nx := n31_x4) (decHints n31_P 92 [0x832bac71b144c9c0,0xb0b2b2cbc03b9472,0xec03c0b9dceb0ccd,0xab9bfb67b51d0dfc,0xd6d5d04d3d2d3165,0xbfb4baab9b00c8d7,0xb3b81b5cabb5a7b4,0xb7c6ca5cdbdad9dd,0x6bb65c4bfdeddd7c,0xcb7c6c4b]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 8 = n31_d5.length := by decide +kernel
def n31_d6_0 := Packed.states n31_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 8) (nx := n31_x5) (decHints n31_P 22 [0x803010406b05b1e0,0x2b8b71b09020]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n36_T : Nat := 0xab80ab80ab80ab8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n36_B n4_B n4_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[(n36_T,[])],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,0x10,0x20,0x80,0x200,0x800]
def n36_QM : List Nat := [1,2,4,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 2 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[2,0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n36_d4_0 := Packed.states n36_I wBank 10 1 [0x71d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 0 []) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
def n36_d5_0 := Packed.states n36_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := levelStep_fast (nl := 1) (nx := n36_x4) (decHints n36_P 2 [0x10]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 := lowSearch n36_B n36_l5 (by decide +kernel)

def n39_T : Nat := 0xad00ad00ad00ad0
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n39_B n1_B n1_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[(n39_T,[])],[[]],[4,6,7,9,11],[0,1,2,3,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x10,0x40,0x80,0x200,0x800]
def n39_QM : List Nat := [1,2,4,8,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 2 2047 5 11 2048 (mkRep 11 5) (2^(5*11)-1) n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[0]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n39_d5_0 := Packed.states n39_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 2 [0x3e0]) n39_cfg (LevelN_nil true n39_T 4) rfl rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 := lowSearch n39_B n39_l5 (by decide +kernel)

def n44_T : Nat := 0xaf80af80af80af8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[(n44_T,[])],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t := mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x200,0x800]
def n44_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 1 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_P : List (List Nat) := [[0]]
def n44_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n44_d4_0 := Packed.states n44_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n44_P 0 []) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 := lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0xbe00be00be00be0
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n45_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n45_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n45_B n0_B n0_L (by decide +kernel)
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[(n45_T,[])],[[]],[5,6,7,8,9,11],[0,1,2,3,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t := mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [0x20,0x40,0x80,0x100,0x200,0x800]
def n45_QM : List Nat := [1,2,4,8,0x10,0x400,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 4 5 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_P : List (List Nat) := [[0,2,1,5,3,6,7,8]]
def n45_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n45_d4_0 := Packed.states n45_I wBank 10 1 [0x17c1f23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n45_P 0 []) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
def n45_d5_0 := Packed.states n45_I wBank 10 4 [0x47c1f1f0987c511f,0x2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 := levelStep_fast (nl := 1) (nx := n45_x4) (decHints n45_P 10 [0x3312402104]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxHeartbeats 0 in
theorem n45_len5 : 4 = n45_d5.length := by decide +kernel
def n45_d6_0 := Packed.states n45_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 := levelStep_fast (nl := 4) (nx := n45_x5) (decHints n45_P 14 [0x765312121212be0]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 := lowSearch n45_B n45_l6 (by decide +kernel)

def n47_T : Nat := 0xbf00bf00bf00bf0
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n47_B n4_B n4_L (by decide +kernel)
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[(n47_T,[])],[[]],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t := mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x800]
def n47_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 1 2 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_P : List (List Nat) := [[0]]
def n47_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n47_d4_0 := Packed.states n47_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n47_P 1 [0]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 := lowSearch n47_B n47_l4 (by decide +kernel)

def n49_T : Nat := 0xeea0eea0eea0eea
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[(n49_T,[])],[[],[2]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t := mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800]
def n49_QM : List Nat := [1,4,0x10,0x100,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_P : List (List Nat) := [[0]]
def n49_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n49_d4_0 := Packed.states n49_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n49_P 0 []) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 := lowSearch n49_B n49_l4 (by decide +kernel)

def n50_T : Nat := 0xefa0efa0efa0efa
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[(n50_T,[])],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t := mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n50_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 1 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_P : List (List Nat) := [[0]]
def n50_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n50_d4_0 := Packed.states n50_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n50_P 0 []) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 := lowSearch n50_B n50_l4 (by decide +kernel)

def n64_T : Nat := 0xa8eca8eca8eca8ec
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[(n64_T,[])],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t := mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n64_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_P : List (List Nat) := [[0]]
def n64_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n64_d3_0 := Packed.states n64_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n64_P 0 []) n64_cfg (LevelN_nil true n64_T 2) rfl rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 := lowSearch n64_B n64_l3 (by decide +kernel)

def n68_T : Nat := 0xabecabecabecabec
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n68_B n11_B n11_L (by decide +kernel)
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[(n68_T,[])],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t := mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n68_QM : List Nat := [1,2,0x10,0x400,0x1000,0x4000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 1 2 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_P : List (List Nat) := [[2,0]]
def n68_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n68_d4_0 := Packed.states n68_I wBank 10 1 [0x1971b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n68_P 0 []) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
def n68_d5_0 := Packed.states n68_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l5_0 : LevelN true n68_T 5 n68_d5_0 := levelStep_fast (nl := 1) (nx := n68_x4) (decHints n68_P 2 [0x10]) n68_cfg n68_l4 n68_len4 rfl (by decide +kernel)
def n68_d5 : List (List Nat) := n68_d5_0
theorem n68_l5 : LevelN true n68_T 5 n68_d5 := n68_l5_0
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 6 := lowSearch n68_B n68_l5 (by decide +kernel)

def n74_T : Nat := 0x88b3000088b300
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,0,8),(4,3,19)]
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
def n74_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,4,3],false),(0xa0a0a0a0a0a0a0a,5,[4,1,3],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n74_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 0) n74_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n74_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 2) n74_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 1) n74_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 6) n74_B n3_B n3_L (by decide +kernel)
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[(n74_T,[])],[[]],[8,9,12,13,15,19,23],[0,1,2,3,4,5,6,7,10,11,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t := mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [0x100,0x200,0x1000,0x2000,0x8000,0x80000,0x800000]
def n74_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 6 7 33554431 7 25 33554432 (mkRep 25 7) (2^(7*25)-1) n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_P : List (List Nat) := [[0,1,2,3,7,14,8,9,10,11,13,15,12,16,4,5],[18,19,20,22,23,24,25,30,17,21,26,27,28,29,31]]
def n74_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n74_d3_0 := Packed.states n74_I wBank 10 1 [0x15e0988464]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l3_0 : LevelN true n74_T 3 n74_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n74_P 0 []) n74_cfg (LevelN_nil true n74_T 2) rfl rfl (by decide +kernel)
def n74_d3 : List (List Nat) := n74_d3_0
theorem n74_l3 : LevelN true n74_T 3 n74_d3 := n74_l3_0
def n74_x3 := toC16 n74_d3
set_option maxHeartbeats 0 in
theorem n74_len3 : 1 = n74_d3.length := by decide +kernel
def n74_d4_0 := Packed.states n74_I wBank 10 10 [0x4c423a0101f82674,0x1b07f04c013607e0,0x18c2211981310801,0xfc423295e099701,0x10026544c4223806,0x57884470084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 := levelStep_fast (nl := 1) (nx := n74_x3) (decHints n74_P 3 [0x444]) n74_cfg n74_l3 n74_len3 rfl (by decide +kernel)
def n74_d4 : List (List Nat) := n74_d4_0
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := n74_l4_0
def n74_x4 := toC16 n74_d4
set_option maxHeartbeats 0 in
theorem n74_len4 : 10 = n74_d4.length := by decide +kernel
def n74_d5_0 := Packed.states n74_I wBank 10 25 [0x7813004b81f8265c,0xbc040265e1fc132,0x7e5d04c612f02621,0x4422b8101f95c030,0x12e99e3f44c7e1f,0x42115c08008ae010,0x4f1fc03279003f00,0x1278fe0093c03108,0x1f3323d6607c2100,0x78c22111c341e9a0,0x15e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_0 : LevelN true n74_T 5 n74_d5_0 := levelStep_fast (nl := 10) (nx := n74_x4) (decHints n74_P 29 [0xa64a91b986478764,0x92b50b87a50b50b5,0x2b1b]) n74_cfg n74_l4 n74_len4 rfl (by decide +kernel)
def n74_d5 : List (List Nat) := n74_d5_0
theorem n74_l5 : LevelN true n74_T 5 n74_d5 := n74_l5_0
def n74_x5 := toC16 n74_d5
set_option maxHeartbeats 0 in
theorem n74_len5 : 25 = n74_d5.length := by decide +kernel
def n74_d6_0 := Packed.states n74_I wBank 10 9 [0x7e010fc3f1f8263e,0x1f8fe3f0047e018,0x308fc421f81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_0 : LevelN true n74_T 6 n74_d6_0 := levelStep_fast (nl := 25) (nx := n74_x5) (decHints n74_P 76 [0x4b3b6334334b3b00,0xb5a2141b9873b4b,0xeb127b6b5bdb2b12,0xbbab5b6219b8ba2b,0x1c812ab8b0c3fb07,0x7b0b9212132c6b50,0xcb1b123c2bcbbb9b]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6 : List (List Nat) := n74_d6_0
theorem n74_l6 : LevelN true n74_T 6 n74_d6 := n74_l6_0
def n74_x6 := toC16 n74_d6
set_option maxHeartbeats 0 in
theorem n74_len6 : 9 = n74_d6.length := by decide +kernel
def n74_d7_0 := Packed.states n74_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_0 : LevelN true n74_T 7 n74_d7_0 := levelStep_fast (nl := 9) (nx := n74_x6) (decHints n74_P 29 [0x3736121e100fe040,0x1b11121122e13938,0xb5a]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7 : List (List Nat) := n74_d7_0
theorem n74_l7 : LevelN true n74_T 7 n74_d7 := n74_l7_0
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 8 := lowSearch n74_B n74_l7 (by decide +kernel)

def n75_T : Nat := 0xa8eca000a8eca0
def n75_R : List Nat := [0,1,2,3,4]
def n75_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
def n75_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[1,0,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n75_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 1) n75_B n49_B n49_L (by decide +kernel)
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[(n75_T,[])],[[]],[5,7,10,11,13,14,15,19,21,23],[0,1,2,3,4,6,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t := mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n75_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 2 3 4194303 10 22 4194304 (mkRep 22 10) (2^(10*22)-1) n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_P : List (List Nat) := [[3,0,1,4,5,6]]
def n75_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n75_d4_0 := Packed.states n75_I wBank 10 1 [0x683d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n75_P 0 []) n75_cfg (LevelN_nil true n75_T 3) rfl rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxHeartbeats 0 in
theorem n75_len4 : 1 = n75_d4.length := by decide +kernel
def n75_d5_0 := Packed.states n75_I wBank 10 4 [0x7e210fc081f8fe3f,0x308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l5_0 : LevelN true n75_T 5 n75_d5_0 := levelStep_fast (nl := 1) (nx := n75_x4) (decHints n75_P 1 [0]) n75_cfg n75_l4 n75_len4 rfl (by decide +kernel)
def n75_d5 : List (List Nat) := n75_d5_0
theorem n75_l5 : LevelN true n75_T 5 n75_d5 := n75_l5_0
def n75_x5 := toC16 n75_d5
set_option maxHeartbeats 0 in
theorem n75_len5 : 4 = n75_d5.length := by decide +kernel
def n75_d6_0 := Packed.states n75_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l6_0 : LevelN true n75_T 6 n75_d6_0 := levelStep_fast (nl := 4) (nx := n75_x5) (decHints n75_P 6 [0x543021]) n75_cfg n75_l5 n75_len5 rfl (by decide +kernel)
def n75_d6 : List (List Nat) := n75_d6_0
theorem n75_l6 : LevelN true n75_T 6 n75_d6 := n75_l6_0
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 7 := lowSearch n75_B n75_l6 (by decide +kernel)

def n77_T : Nat := 0xabeca000abeca0
def n77_R : List Nat := [0,1,2,3,4]
def n77_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
def n77_Z : List SliceD := [(0x5555555555555555,6,[3,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false),(0x3333333333333333,5,[0,2,4,3],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,4,3],false)]
set_option maxHeartbeats 0 in
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n77_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n77_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 0) n77_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 2) n77_B n44_B n44_L (by decide +kernel)
  · exact mkSlice (w := 1) n77_B n50_B n50_L (by decide +kernel)
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[(n77_T,[])],[[]],[5,7,10,11,13,14,15,16,17,19,21,23],[0,1,2,3,4,6,8,9,12,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t := mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000]
def n77_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 5 6 1048575 12 20 1048576 (mkRep 20 12) (2^(12*20)-1) n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_P : List (List Nat) := [[0,1,3,2,6,4,7,8,9]]
def n77_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n77_d5_0 := Packed.states n77_I wBank 10 1 [0x3343b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5_0 : LevelN true n77_T 5 n77_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n77_P 0 []) n77_cfg (LevelN_nil true n77_T 4) rfl rfl (by decide +kernel)
def n77_d5 : List (List Nat) := n77_d5_0
theorem n77_l5 : LevelN true n77_T 5 n77_d5 := n77_l5_0
def n77_x5 := toC16 n77_d5
set_option maxHeartbeats 0 in
theorem n77_len5 : 1 = n77_d5.length := by decide +kernel
def n77_d6_0 := Packed.states n77_I wBank 10 4 [0x7e210fc081f8fe3f,0x308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l6_0 : LevelN true n77_T 6 n77_d6_0 := levelStep_fast (nl := 1) (nx := n77_x5) (decHints n77_P 8 [0x23143205]) n77_cfg n77_l5 n77_len5 rfl (by decide +kernel)
def n77_d6 : List (List Nat) := n77_d6_0
theorem n77_l6 : LevelN true n77_T 6 n77_d6 := n77_l6_0
def n77_x6 := toC16 n77_d6
set_option maxHeartbeats 0 in
theorem n77_len6 : 4 = n77_d6.length := by decide +kernel
def n77_d7_0 := Packed.states n77_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l7_0 : LevelN true n77_T 7 n77_d7_0 := levelStep_fast (nl := 4) (nx := n77_x6) (decHints n77_P 18 [0xe1232323231e1de0,0x87645]) n77_cfg n77_l6 n77_len6 rfl (by decide +kernel)
def n77_d7 : List (List Nat) := n77_d7_0
theorem n77_l7 : LevelN true n77_T 7 n77_d7 := n77_l7_0
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 8 := lowSearch n77_B n77_l7 (by decide +kernel)

def n78_T : Nat := 0xeaefaa00eaefaa
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,6,22)]
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
def n78_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n78_B n29_B n29_L (by decide +kernel)
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[(n78_T,[])],[[]],[1,3,5,7,8,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,6,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t := mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def n78_QM : List Nat := [1,4,0x10,0x40,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 1 2 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_P : List (List Nat) := [[0]]
def n78_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n78_d6_0 := Packed.states n78_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l6_0 : LevelN true n78_T 6 n78_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n78_P 2 [0x3e0]) n78_cfg (LevelN_nil true n78_T 5) rfl rfl (by decide +kernel)
def n78_d6 : List (List Nat) := n78_d6_0
theorem n78_l6 : LevelN true n78_T 6 n78_d6 := n78_l6_0
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 7 := lowSearch n78_B n78_l6 (by decide +kernel)

def n83_T : Nat := 0x2220aac42220aac4
def n83_R : List Nat := [0,1,2,3,4]
def n83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,2,18)]
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
def n83_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[3,0,1,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,3,1,4],false),(0xff00ff00ff00ff,6,[2,0,1,4],false),(0xf0f00000f0f,4,[3,0,1],false),(0xaaaaaaaaaaaaaaaa,5,[3,2,1,4],false),(0xc0c0c0c0c0c0c0c,4,[4,0,3],true),(0xc0c00000c0c,3,[0,3],true),(0xaa00aa00aa00aa,4,[2,1,4],false)]
set_option maxHeartbeats 0 in
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n83_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 4) n83_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 0) n83_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n83_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n83_B n49_B n49_L (by decide +kernel)
  · exact mkSlice (w := 2) n83_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n83_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n83_B n3_B n3_L (by decide +kernel)
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(1,1,3)]),(7,[])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[(n83_T,[])],[[]],[2,6,7,9,11,13,15,21,25,29],[0,1,3,4,5,8,10,12,14,16,17,18,19,20,22,23,24,26,27,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t := mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [4,0x40,0x80,0x200,0x800,0x2000,0x8000,0x200000,0x2000000,0x20000000]
def n83_QM : List Nat := [1,2,8,0x10,0x20,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 9 10 4194303 10 22 4194304 (mkRep 22 10) (2^(10*22)-1) n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_P : List (List Nat) := [[4,2,0,1,5,3,8,6,11,13,14,15,16,10,22,30],[7,12,17,18,19,20,21,23,26,27,29,38,39,42,45,48],[53,57,59,25,28,31,33,34,35,37,40,41,43,44,46,49],[50,54,60,24,32,47,51,52,55,56,58,61,80,36,62,63],[67,68,69,70,71,72,73,81,82,88,89,91,93,94,97,99],[64,65,66,74,75,76,77,78,79,83,84,85,86,87,90,92],[95,96,98,100,101,102,103]]
def n83_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n83_d4_0 := Packed.states n83_I wBank 10 7 [0x383b66c76688c052,0x8180173133a3b6,0x108a10c080983931,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n83_P 0 []) n83_cfg (LevelN_nil true n83_T 3) rfl rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxHeartbeats 0 in
theorem n83_len4 : 7 = n83_d4.length := by decide +kernel
def n83_d5_0 := Packed.states n83_I wBank 10 52 [0x741604cba131a253,0x10098026d04c522,0x6c08454a6300265a,0x4b60613e5b27c032,0x665a27c052d93e00,0x4023c82c1996c9d0,0x6c050cc023c80619,0x3329872199699e1,0x3e3b020030ccd640,0x33004d6198a45b6,0x1858174d00ccb404,0x4033489e580025d0,0xb2bb403f3480127,0x67500c0202cea0b0,0x2629016570140202,0x4080982b3184c8b1,0x5a698024f34c0327,0x8005c8e018040b9,0x101302e63180172d,0xd4008ba1c8045c0,0x1c130725a0e5a12d,0x5309880298101c9,0x2600cc68a0eda220,0x130026368c76040,0x8180a6131405302,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l5_0 : LevelN true n83_T 5 n83_d5_0 := levelStep_fast (nl := 7) (nx := n83_x4) (decHints n83_P 16 [0xb70baa8896b82b2b,0xa1b0b1b0]) n83_cfg n83_l4 n83_len4 rfl (by decide +kernel)
def n83_d5 : List (List Nat) := n83_d5_0
theorem n83_l5 : LevelN true n83_T 5 n83_d5 := n83_l5_0
def n83_x5 := toC16 n83_d5
set_option maxHeartbeats 0 in
theorem n83_len5 : 52 = n83_d5.length := by decide +kernel
def n83_d6_0 := Packed.states n83_I wBank 10 94 [0x7e458fda41f9a23f,0x61996c3b04cb66a8,0x13008ba038265d04,0x6098025d030132e8,0x5f04c1f2d84c0996,0x72045e1b0dc0804c,0x16da51f8263f1b05,0x64b60c8045d06433,0x4b68a8ec8c1f84c0,0x765b0ec022d8760b,0x42b0ccb64f8ec080,0x36038665b0cc172d,0x65b00c332d866011,0x332d8660096c0c0c,0x63096c080ccb6028,0x5f09c032f9603f0c,0x52f84e0097c0c09c,0x2bb4c3f3487e1380,0x597c0302cbe01016,0x2cbe058025f0300,0x782e3f0200b2b80a,0x564f0982b2da2c3,0x263f2387e468fc08,0x40305c9e0102e5f3,0x361302e5b0041727,0x64f020172783e0b9,0x371b47a330f46105,0x30fc9d1f8243f45c,0x17403008ba1b8fc1,0x78391f8ae3e01402,0x65b2006e400fc391,0x271f8100193c2600,0x12d8a43f030262db,0x6a0fc080049e1300,0xec26014b6500fc,0xfda81d8101314c6,0x6a47e1a0fcd0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l6_0 : LevelN true n83_T 6 n83_d6_0 := levelStep_fast (nl := 52) (nx := n83_x5) (decHints n83_P 241 [0x49a12b906b81322b,0x66461e0460052e06,0xb22660b60b224433,0x3bbbab0339b8b7b1,0xb3b6db8c01b38dcb,0xcb9b4b8bfb9c37be,0xdccbc9d4beb0ac5b,0xec00dccc20fdcbc9,0xd0d05b1cfc0c1c0c,0x3c2d1d23502c2c10,0x14cad72d03c3d01d,0x1e0661e04650004c,0x4d1321ecbb8ab466,0x61e01ccb5d3c0c3b,0xcd554d7bd58c5326,0xd3d5db52356d55c5,0xb5c6ced316dcd65d,0xfb6b323fd326c71e,0xd7d5d7c44b917cfc,0x600fad1e6a223317,0xb5b7c6c4c2c5b00f,0xc656644332211225,0x5523a]) n83_cfg n83_l5 n83_len5 rfl (by decide +kernel)
def n83_d6 : List (List Nat) := n83_d6_0
theorem n83_l6 : LevelN true n83_T 6 n83_d6 := n83_l6_0
def n83_x6 := toC16 n83_d6
set_option maxHeartbeats 0 in
theorem n83_len6 : 94 = n83_d6.length := by decide +kernel
def n83_d7_0 := Packed.states n83_I wBank 10 22 [0x7e0c8fc2c1f8263f,0x71f8663b0ec761a8,0xbc7e158fc0b1f84,0x7c071f8803f05c7e,0x23f0307e018fc021,0xf8ec261d80a3f00,0x1847e040fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l7_0 : LevelN true n83_T 7 n83_d7_0 := levelStep_fast (nl := 94) (nx := n83_x6) (decHints n83_P 692 [0x6b5182b123320044,0xb8b7b1b0ba044059,0x474e0403bbbab9,0x1cb6001102330322,0xdb44608c7008d50,0x4547414eb123320,0x44b74fb4779c440,0x106122033302db00,0x3226600400050ac0,0x606040a4e29d3e2,0xc647454cc460bc05,0xb4e320f3e322256d,0x600c0ec060609c00,0x3c62d1d2c0d6fc1c,0x400ad111011003d6,0x32320211bd5d4d4c,0x66448110cd050130,0x6665c65102336322,0x1fd6ceddd6d11101,0x1233274457d517c1,0x750550ec5001500f,0xe0500070540f530f,0x3232026640051f1,0x61f4495507d61013,0xc770015c71f12332,0x70f60f50f50050cb,0x41e0b0fa0f90f80f,0x203330291f70081f,0x2e0501100a1f6012,0x1040b1f1c441b665,0x7413232114711141,0x33211c1f00847451,0xcfb7b510fd1f5142,0xc0f114150f6d1fcc,0xf5f1fe1f50511d0f,0x7560f5dd4c0d5002,0x22f12f5122533352,0xf4554c0f7441155,0x4d2c448b5f0f445e,0x1f1e45404032fed,0x742f141343232424,0x10f7123325570094,0xf76c5d1d779b441,0x4721f44711f54457,0x462f123324452f00,0x44d0f4fdbd2d4541,0x31e164b6ab431f54,0xe1680f630f1e372f,0x31f11f01fe0f1e31,0xe21e311141f11222,0x644bb1e233e282f2,0x47451e1690f651e1,0xf40f7c13cdc3b1e1,0x1ff0f1705c092fa0,0x141f15b410f4a2f2,0x51151511132321,0x5111523327445b2f,0x11511175b0f53d]) n83_cfg n83_l6 n83_len6 rfl (by decide +kernel)
def n83_d7 : List (List Nat) := n83_d7_0
theorem n83_l7 : LevelN true n83_T 7 n83_d7 := n83_l7_0
def n83_x7 := toC16 n83_d7
set_option maxHeartbeats 0 in
theorem n83_len7 : 22 = n83_d7.length := by decide +kernel
def n83_d8_0 := Packed.states n83_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l8_0 : LevelN true n83_T 8 n83_d8_0 := levelStep_fast (nl := 22) (nx := n83_x7) (decHints n83_P 44 [0x1b120b33a296b82b,0x12332bbab9b8b17b,0xc32ebdb8c8d1cb3b,0xac14b132323fb29]) n83_cfg n83_l7 n83_len7 rfl (by decide +kernel)
def n83_d8 : List (List Nat) := n83_d8_0
theorem n83_l8 : LevelN true n83_T 8 n83_d8 := n83_l8_0
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 9 := lowSearch n83_B n83_l8 (by decide +kernel)

def n94_T : Nat := 0x328022cc328022cc
def n94_R : List Nat := [0,1,2,3,4]
def n94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,19,23),(3,1,9),(4,2,18)]
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
def n94_Z : List SliceD := [(0x5555555555555555,6,[2,4,3,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,4,3,1],false),(0xffff0000ffff0000,7,[0,2,3,1],false),(0xaaaaaaaaaaaaaaaa,5,[2,4,3,1],false),(0xf0f0f0f0f0f0f0f,5,[0,3,4,1],false),(0xf0f00000f0f,4,[0,1,3],false),(0xa0a00000a0a0,3,[1,3],false),(0xa0a00000a0a,3,[1,3],false),(0xaaaa0000aaaa0000,4,[2,3,1],false),(0x5050505050505050,5,[3,4,1],false)]
set_option maxHeartbeats 0 in
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n94_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 4) n94_B n45_B n45_L (by decide +kernel)
  · exact mkSlice (w := 16) n94_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 1) n94_B n47_B n47_L (by decide +kernel)
  · exact mkSlice (w := 0) n94_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n94_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 5) n94_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n94_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 17) n94_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n94_B n1_B n1_L (by decide +kernel)
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,2,3)]),(4,[]),(2,[(0,2,3)]),(2,[(2,2,3)]),(5,[]),(2,[(2,2,3),(0,2,3)]),(1,[(2,2,3)]),(2,[(2,2,3),(3,2,3)]),(1,[(3,2,3),(2,2,3)]),(2,[(2,2,3),(1,2,3)]),(2,[(3,2,3)]),(2,[(3,2,3),(0,2,3)]),(1,[(3,2,3)]),(2,[(3,2,3),(1,2,3)]),(1,[(1,2,3)]),(6,[]),(2,[(1,2,3),(3,1,4)]),(7,[]),(2,[(1,2,3),(0,1,4)]),(8,[]),(2,[(1,2,3),(3,0,4)]),(9,[]),(2,[(1,2,3),(0,0,4)]),(1,[(0,2,3)]),(2,[(0,2,3),(1,1,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(1,0,4)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[(n94_T,[])],[[]],[2,3,6,7,9,13,23,25,28,29],[0,1,4,5,8,10,11,12,14,15,16,17,18,19,20,21,22,24,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t := mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [4,8,0x40,0x80,0x200,0x2000,0x800000,0x2000000,0x10000000,0x20000000]
def n94_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x4000000,0x8000000,0x40000000,0x80000000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 32 33 4194303 10 22 4194304 (mkRep 22 10) (2^(10*22)-1) n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_P : List (List Nat) := [[0,3,1,2,8,11,6,4,5,23,19,15,9,14,7,12],[25,16,10,21,33,34,36,37,38,39,46,49,57,58,35,40],[30,29,26,22,41,42,52,53,63,64,65,28,20,31,24,17],[13,43,44,45,27,47,48,50,51,54,55,56,59,60,18,61],[62]]
def n94_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n94_d5_0 := Packed.states n94_I wBank 10 10 [0x2cb13589c6b9ac5a,0x7a590dc3f2c5aa3,0x6a091388f048b459,0x22a80e3ab566b1,0xb2208aa59]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n94_P 2 [0x1d0d]) n94_cfg (LevelN_nil true n94_T 4) rfl rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxHeartbeats 0 in
theorem n94_len5 : 10 = n94_d5.length := by decide +kernel
def n94_d6_0 := Packed.states n94_I wBank 10 33 [0x7e3b0ec361fb583f,0x71f9603f6b87ed68,0x6c87ed88fdb01db5,0x58bc8c0f9180fcbc,0x1ae5b0fc022e87e6,0x3c3f208ae6b8ec3f,0x43f2b9622f0fcb12,0xe09178070fcba03,0x4570707c038385e0,0xf2d80e411740700,0x6038ea4f23c76039,0x117482008ae3a8b,0x4100455208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_0 : LevelN true n94_T 6 n94_d6_0 := levelStep_fast (nl := 10) (nx := n94_x5) (decHints n94_P 114 [0x1114815b5b143821,0x8ba0342814815b5b,0xcab5c9b5b1992da9,0x46c9b8b6c20b4b05,0x4aaba3c361b4b048,0xceb7c5bdb1cbbb44,0x4d4b0999a3da8b07,0x88c48c28bdb4b5d0,0xe5bb4437a44caeb4,0x54b7e5ac9c2e5cb2,0x4b4b]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6 : List (List Nat) := n94_d6_0
theorem n94_l6 : LevelN true n94_T 6 n94_d6 := n94_l6_0
def n94_x6 := toC16 n94_d6
set_option maxHeartbeats 0 in
theorem n94_len6 : 33 = n94_d6.length := by decide +kernel
def n94_d7_0 := Packed.states n94_I wBank 10 8 [0x7e138fc351f8583f,0x21f80e3f0fc7ed98,0x821f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_0 : LevelN true n94_T 7 n94_d7_0 := levelStep_fast (nl := 33) (nx := n94_x6) (decHints n94_P 267 [0x2800100110101000,0x19913341ab19b12,0xb1bb13c812221100,0xe01991000104331c,0x124c18eb11db1011,0x9c10113340099212,0x104331008221ac1,0x7d6d10991000101,0x2229d86bfb66108d,0x63336647b0cbd8ad,0x9e60cfbccbcdd4cd,0xbc7700ffd1010ed0,0xf81e72c7b2c1ccc,0x6b1e7230f28220f1,0x377350f440f2e71c,0x71c82286fb011043,0x2b0b42b30b30b42b,0xb0b2bfcecdc1cfb,0xb0b2b6b6b2b6b2b,0x60c822872c01102b,0x3b1b43b31b31b43b,0x1b1b3bfcecdc2c0c,0x1b1b3b7b7b3b7b3b,0x3b]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7 : List (List Nat) := n94_d7_0
theorem n94_l7 : LevelN true n94_T 7 n94_d7 := n94_l7_0
def n94_x7 := toC16 n94_d7
set_option maxHeartbeats 0 in
theorem n94_len7 : 8 = n94_d7.length := by decide +kernel
def n94_d8_0 := Packed.states n94_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_0 : LevelN true n94_T 8 n94_d8_0 := levelStep_fast (nl := 8) (nx := n94_x7) (decHints n94_P 31 [0xbb03c02020ab09b0,0x34cebdbcb1e23030,0x1e31e232e21e]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8 : List (List Nat) := n94_d8_0
theorem n94_l8 : LevelN true n94_T 8 n94_d8 := n94_l8_0
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 9 := lowSearch n94_B n94_l8 (by decide +kernel)

def n103_T : Nat := 0xa888b8b8a888b8b8
def n103_R : List Nat := [0,1,2,3,4]
def n103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,21,29),(4,4,20)]
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
def n103_Z : List SliceD := []
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by simp [n103_Z]
def n103_C : List (Nat × List (Nat × Nat × Nat)) := []
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[(n103_T,[])],[[]],[3,4,5,7,11,12,13,15,19,23,27,29,31],[0,1,2,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t := mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x20000000,0x80000000]
def n103_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 0 1 524287 13 19 524288 (mkRep 19 13) (2^(13*19)-1) n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_P : List (List Nat) := [[1,2]]
def n103_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n103_d4_0 := Packed.states n103_I wBank 10 2 [0xc178303b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n103_P 0 []) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxHeartbeats 0 in
theorem n103_len4 : 2 = n103_d4.length := by decide +kernel
def n103_d5_0 := Packed.states n103_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_0 : LevelN true n103_T 5 n103_d5_0 := levelStep_fast (nl := 2) (nx := n103_x4) (decHints n103_P 2 [0x10]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5 : List (List Nat) := n103_d5_0
theorem n103_l5 : LevelN true n103_T 5 n103_d5 := n103_l5_0
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 6 := lowSearch n103_B n103_l5 (by decide +kernel)

def n107_T : Nat := 0xbab0aaccbab0aacc
def n107_R : List Nat := [0,1,2,3,4]
def n107_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,2,18)]
theorem n107_B : baseOK n107_T n107_R n107_E = true := by decide +kernel
def n107_Z : List SliceD := [(0x5555555555555555,5,[2,4,3,1],false),(0xf0f0f0f0f0f0f0f0,6,[0,4,3,1],false),(0x55005500550055,4,[2,1,4],false),(0xffff0000ffff0000,4,[0,2,3,1],false)]
set_option maxHeartbeats 0 in
theorem n107_Z_ok : ∀ s ∈ n107_Z, SliceProp true n107_R n107_T s := by
  simp only [n107_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n107_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 4) n107_B n68_B n68_L (by decide +kernel)
  · exact mkSlice (w := 0) n107_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n107_B n64_B n64_L (by decide +kernel)
def n107_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n107_t : Tabs := (n107_C.map (mkCut true n107_Z),[(n107_T,[])],[[]],[2,3,6,7,9,11,13,15,20,21,23,25,27,28,29,31],[0,1,4,5,8,10,12,14,16,17,18,19,22,24,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_tp : TabsP true n107_R n107_T n107_t := mkTabsP (cutsGood n107_Z_ok (by decide +kernel)) (by decide +kernel)
def n107_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000,0x8000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x80000000]
def n107_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x4000000,0x40000000]
def n107_C16 := toC16 n107_t.cuts
def n107_K16 := toC16 (n107_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_cfg : DagCfg true n107_R n107_T n107_E n107_t 4 5 65535 16 16 65536 (mkRep 16 16) (2^(16*16)-1) n107_PM n107_QM n107_C16 n107_K16 := mkDagCfg n107_B n107_tp (by decide +kernel)
def n107_P : List (List Nat) := [[1,0,3,2,5,6,7,10,11,12,13,17,8,9,14,15],[16,18,21,22,19,20,23,24,25]]
def n107_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n107_d4_0 := Packed.states n107_I wBank 10 3 [0x80f2581e0180469,0xf0d0963]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l4_0 : LevelN true n107_T 4 n107_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n107_P 0 []) n107_cfg (LevelN_nil true n107_T 3) rfl rfl (by decide +kernel)
def n107_d4 : List (List Nat) := n107_d4_0
theorem n107_l4 : LevelN true n107_T 4 n107_d4 := n107_l4_0
def n107_x4 := toC16 n107_d4
set_option maxHeartbeats 0 in
theorem n107_len4 : 3 = n107_d4.length := by decide +kernel
def n107_d5_0 := Packed.states n107_I wBank 10 21 [0x6e418ec761d86c37,0x2018045d0707c8b8,0x4b03c022d80a0117,0x72cc76120ec0f00c,0x149e078024b1887,0x7b68534640f29810,0x3c61258100792c0,0xd81d8683f6d47c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_0 : LevelN true n107_T 5 n107_d5_0 := levelStep_fast (nl := 3) (nx := n107_x4) (decHints n107_P 10 [0x6262554424]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5 : List (List Nat) := n107_d5_0
theorem n107_l5 : LevelN true n107_T 5 n107_d5 := n107_l5_0
def n107_x5 := toC16 n107_d5
set_option maxHeartbeats 0 in
theorem n107_len5 : 21 = n107_d5.length := by decide +kernel
def n107_d6_0 := Packed.states n107_I wBank 10 13 [0x7e178fc351f8583f,0x31f8043f01c7e200,0x147e008fc0c1f80,0x611f8103f03c76]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_0 : LevelN true n107_T 6 n107_d6_0 := levelStep_fast (nl := 21) (nx := n107_x5) (decHints n107_P 46 [0x87222b131b065043,0x80b25b4b0203ba79,0x8b7b00ab9b0ba96b,0x8b0db7b2cb6b2bb1]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6 : List (List Nat) := n107_d6_0
theorem n107_l6 : LevelN true n107_T 6 n107_d6 := n107_l6_0
def n107_x6 := toC16 n107_d6
set_option maxHeartbeats 0 in
theorem n107_len6 : 13 = n107_d6.length := by decide +kernel
def n107_d7_0 := Packed.states n107_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_0 : LevelN true n107_T 7 n107_d7_0 := levelStep_fast (nl := 13) (nx := n107_x6) (decHints n107_P 35 [0xb161313101015141,0xe03ba98372b31e01,0xb35b31e04b2]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7 : List (List Nat) := n107_d7_0
theorem n107_l7 : LevelN true n107_T 7 n107_d7 := n107_l7_0
set_option maxHeartbeats 0 in
theorem n107_L : LowN true n107_R n107_T 8 := lowSearch n107_B n107_l7 (by decide +kernel)

def n108_T : Nat := 0x3230aa802200aacc
def n108_R : List Nat := [0,1,2,3,4,5]
def n108_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,35,39),(3,1,9),(4,2,18),(5,2,34)]
theorem n108_B : baseOK n108_T n108_R n108_E = true := by decide +kernel
def n108_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,8,[0,5,3,4,1],false),(0xff00ff00ff00ff,8,[2,5,0,1,4],false),(0xaaaaaaaa55555555,9,[0,1,2,3,4],false),(0xff0000ffff0000ff,9,[0,1,2,3,5],false),(0xf0f0f0f,5,[0,3,1,4],false),(0x50005000500050,5,[4,5,1],false),(0x3333cccc3333cccc,8,[0,1,2,3,5],false),(0xffffffff00000000,7,[0,2,3,4,1],false),(0xf0f0f0f0,5,[0,3,1,4],false),(0xffff0000ffff,6,[0,3,1,2,5],false),(0xaaaaaaaa00000000,5,[3,2,1,4],false),(0xf000f000f000f0,6,[5,0,1,4],false),(0xf0f0f0f000000000,5,[0,3,4,1],false),(0xff00ff00000000,5,[2,0,4,1],false),(0xaaaaaaaaaaaaaaaa,7,[3,2,5,1,4],false),(0xaa00aa00000000,4,[2,1,4],false),(0xa0a0a0a000000000,4,[3,1,4],false),(0xf000f000000000,4,[0,4,1],false),(0xaa00aa00aa00aa,6,[2,5,1,4],false)]
set_option maxHeartbeats 0 in
theorem n108_Z_ok : ∀ s ∈ n108_Z, SliceProp true n108_R n108_T s := by
  simp only [n108_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n108_B n77_B n77_L (by decide +kernel)
  · exact mkSlice (w := 0) n108_B n74_B n74_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,4] 5 0 false) n83_B n83_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,5] 4 3 false) n94_B n94_L (by decide +kernel)
  · exact mkSlice (w := 0) n108_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 4) n108_B n1_B n1_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,5] 4 1 true) n107_B n107_L (by decide +kernel)
  · exact mkSlice (w := 32) n108_B n75_B n75_L (by decide +kernel)
  · exact mkSlice (w := 4) n108_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n108_B n103_B n103_L (by decide +kernel)
  · exact mkSlice (w := 33) n108_B n49_B n49_L (by decide +kernel)
  · exact mkSlice (w := 4) n108_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 36) n108_B n44_B n44_L (by decide +kernel)
  · exact mkSlice (w := 32) n108_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 1) n108_B n78_B n78_L (by decide +kernel)
  · exact mkSlice (w := 33) n108_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 37) n108_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 36) n108_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n108_B n29_B n29_L (by decide +kernel)
def n108_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(2,1,4)]),(7,[]),(8,[]),(3,[(3,3,4)]),(6,[(0,2,4)]),(9,[]),(9,[(3,1,2)]),(9,[(1,1,4)]),(3,[(1,3,4)]),(3,[(0,2,4),(1,3,4)]),(6,[(2,1,3),(0,2,4),(0,1,4)]),(7,[(2,3,4)]),(6,[(0,1,4),(2,1,3)]),(10,[]),(11,[]),(6,[(0,2,4),(0,1,4)]),(1,[(2,1,4),(0,0,1)]),(3,[(3,3,4),(0,2,4)]),(12,[]),(1,[(2,3,4),(2,1,4),(0,0,1)]),(7,[(3,3,4)]),(6,[(0,2,4),(2,1,4)]),(1,[(2,1,4),(0,3,4),(0,0,1)]),(7,[(0,3,4)]),(2,[(0,0,2)]),(13,[]),(1,[(0,0,1)]),(3,[(0,2,4)]),(1,[(2,1,4),(2,1,3)]),(1,[(2,3,4),(2,1,4),(2,1,3)]),(6,[(0,1,4)]),(3,[(3,3,4),(2,1,3)]),(1,[(2,3,4),(2,1,4)]),(6,[(2,1,4)]),(1,[(2,1,4),(0,3,4)]),(1,[(0,1,4)]),(14,[]),(15,[]),(7,[(1,3,4)]),(0,[(2,3,4)]),(16,[]),(17,[]),(0,[(3,3,4)]),(0,[(1,3,4)]),(3,[(2,1,3)]),(3,[(1,1,3)]),(3,[(1,1,3),(0,0,5)]),(3,[(1,3,4),(0,2,5)]),(0,[(0,3,4)]),(1,[(0,3,4),(0,1,4)]),(1,[(0,1,4),(0,1,3)]),(1,[(1,3,4),(0,1,5)]),(1,[(2,3,4),(0,1,3),(0,1,4)]),(1,[(2,3,4),(0,1,4)]),(6,[(1,3,4),(1,1,4)]),(1,[(0,1,4),(1,3,5)]),(7,[(1,3,4),(0,1,5)]),(3,[(3,2,4)]),(6,[(1,1,4)]),(1,[(0,1,4),(3,3,5),(2,3,4)]),(1,[(0,1,4),(3,3,5)]),(3,[(0,3,4),(1,1,5)]),(6,[(3,1,4)]),(6,[(1,1,4),(0,2,5)]),(3,[(2,0,3)]),(18,[]),(1,[(3,3,4),(0,0,1)]),(1,[(0,3,4),(0,0,1)]),(1,[(0,1,3),(0,0,1)]),(1,[(3,3,4)]),(1,[(0,3,4)]),(1,[(2,1,3)]),(1,[(0,1,3)]),(6,[(1,3,4),(0,1,5),(0,2,4)]),(1,[(0,3,4),(2,1,5)]),(6,[(1,3,4),(0,1,5)]),(1,[(2,3,4),(0,1,3),(0,0,1)]),(1,[(0,1,3),(0,0,1),(1,3,4)]),(6,[(0,2,4),(1,3,4)]),(1,[(3,3,4),(2,1,5),(0,0,1)]),(1,[(2,3,4),(0,0,1)]),(1,[(0,0,1),(1,3,4)]),(1,[(2,3,4),(0,1,3)]),(1,[(0,1,3),(1,3,4)]),(6,[(1,3,4)]),(2,[(3,1,4)]),(1,[(3,3,4),(2,1,5)]),(1,[(2,3,4)]),(2,[(2,1,4)]),(1,[(1,3,4)]),(2,[(1,1,4)]),(2,[(1,1,4),(0,0,5)]),(2,[(1,1,4),(0,2,5)]),(2,[(0,1,4)]),(2,[(0,1,4),(2,0,5)]),(2,[(0,1,4),(2,2,5)]),(3,[(1,3,4),(3,0,5)]),(6,[(3,2,4)]),(6,[(2,1,3),(0,2,4)]),(3,[(1,2,3)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(3,[(0,1,3)]),(3,[(0,1,3),(2,4,5)]),(3,[(0,1,3),(1,4,5)]),(3,[(0,1,3),(2,2,5)]),(3,[(0,1,3),(1,2,5)]),(3,[(1,1,3),(3,0,5)]),(2,[(2,0,2)]),(3,[(2,2,4)]),(3,[(2,1,4),(0,2,4)]),(3,[(0,1,4),(0,2,4)]),(1,[(2,3,4),(3,3,4),(0,0,1)]),(3,[(2,2,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(0,4,5)]),(3,[(3,1,4)]),(1,[(2,1,3),(1,3,4)]),(1,[(2,3,4),(2,1,3)]),(1,[(2,1,3),(2,4,5)]),(3,[(2,1,4)]),(3,[(2,1,4),(2,2,5)]),(3,[(1,1,4)]),(3,[(1,1,4),(3,3,5)]),(3,[(1,1,4),(0,2,5)]),(3,[(0,1,4)]),(6,[(2,1,4),(2,2,5)]),(1,[(2,3,4),(3,3,4)]),(1,[(3,3,4),(2,1,5),(2,3,4)]),(6,[(1,1,3)]),(3,[(1,0,1),(3,3,5)]),(3,[(1,1,3),(3,4,5)]),(3,[(1,1,3),(0,4,5)]),(6,[(1,0,1)]),(6,[(2,0,1)]),(1,[(1,3,4),(0,0,5)]),(3,[(1,1,3),(0,2,5)]),(6,[(3,0,1)]),(6,[(0,0,1)]),(3,[(3,1,2)]),(3,[(0,1,2)]),(1,[(0,3,4),(2,0,5)]),(3,[(1,0,4)]),(3,[(1,0,4),(3,3,5)]),(3,[(1,0,4),(0,2,5)]),(3,[(0,0,4)]),(3,[(1,0,3)]),(3,[(1,0,3),(0,2,5)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(3,0,1)]),(3,[(3,0,1),(2,2,5)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(3,[(0,0,1)]),(6,[(0,1,3),(2,4,5)]),(6,[(0,1,3),(2,2,5)]),(6,[(3,0,1),(2,2,5)])]
def n108_t : Tabs := (n108_C.map (mkCut true n108_Z),[(n108_T,[])],[[]],[2,3,6,7,9,11,13,15,25,29,39,41,43,45,47,52,53,57,60,61],[0,1,4,5,8,10,12,14,16,17,18,19,20,21,22,23,24,26,27,28,30,31,32,33,34,35,36,37,38,40,42,44,46,48,49,50,51,54,55,56,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_tp : TabsP true n108_R n108_T n108_t := mkTabsP (cutsGood n108_Z_ok (by decide +kernel)) (by decide +kernel)
def n108_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000,0x8000,0x2000000,0x20000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x10000000000000,0x20000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def n108_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n108_C16 := toC16 n108_t.cuts
def n108_K16 := toC16 (n108_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_cfg : DagCfg true n108_R n108_T n108_E n108_t 167 168 17592186044415 20 44 17592186044416 (mkRep 44 20) (2^(20*44)-1) n108_PM n108_QM n108_C16 n108_K16 := mkDagCfg n108_B n108_tp (by decide +kernel)
def n108_P : List (List Nat) := [[4,8,5,0,20,1,25,21,33,47,32,11,12,2,44,6],[9,3,43,31,72,27,45,49,48,30,55,46,18,13,50,104],[34,77,94,14,76,91,52,85,22,96,17,75,19,37,82,23],[80,73,79,7,42,74,78,28,51,108,16,63,88,105,178,64],[62,201,169,202,203,208,58,56,138,121,168,177,200,469,477,658],[176,183,184,185,196,206,209,551,172,173,175,179,181,182,186,187],[190,195,197,24,199,207,210,211,212,213,215,81,144,657,170,171],[180,188,189,191,193,198,205,214,217,218,219,220,221,227,231,53],[263,107,356,41,564,613,660,661,703,927,15,174,192,29,204,224],[226,228,232,233,257,258,330,332,355,363,366,392,420,459,479,532],[566,568,578,579,590,592,659,679,739,194,216,26,222,225,229,230],[234,237,238,150,259,260,266,274,290,87,60,319,325,333,335,338],[343,350,358,367,374,375,376,386,387,390,391,397,398,399,401,404],[405,406,407,408,411,413,418,438,447,462,472,473,474,496,498,517],[526,550,556,557,560,565,571,576,577,587,595,598,599,608,609,615],[628,645,647,665,666,668,674,678,689,734,751,780,792,793,10,223],[236,249,261,262,264,267,271,272,273,275,281]]
def n108_d4_0 := Packed.states xRoots6 wBank 10 2 [0x5004c93640d004c9,0x8d01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l4_0 : LevelN true n108_T 4 n108_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n108_P 0 []) n108_cfg (LevelN_nil true n108_T 3) rfl rfl (by decide +kernel)
def n108_d4 : List (List Nat) := n108_d4_0
theorem n108_l4 : LevelN true n108_T 4 n108_d4 := n108_l4_0
def n108_x4 := toC16 n108_d4
set_option maxHeartbeats 0 in
theorem n108_len4 : 2 = n108_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n108_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 2) (nx := n108_x4) hs n108_cfg n108_l4 n108_len4 rfl
def n108_d5_0 := Packed.states xRoots6 wBank 10 32 [0x3000030080b01141,0x16888000181610a0,0x2c014440c0000d0,0x584200a060001a,0x4c060340b0050500,0xe8246c0002c0166,0x49b05828000d3000,0x5936480dc4d92023,0x90580010cd91311,0x46692201804022,0x30091147003,0x2203050018048285,0xa0970a000014024,0x25a000018048487a,0x684726c004740236,0x6c800018c6012126,0x4020110900077008,0x58002816a6c8003b,0x1232c3d10c9d6d87,0x63780885000019,0x44280000cdb32c00,0x63c00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_0 : LevelN true n108_T 5 n108_d5_0 := n108_g5 (decHints n108_P 0 []) (by decide +kernel)
def n108_d5_1 := Packed.states xRoots6 wBank 10 32 [0x11640d26c281649b,0x2668001a00800a1,0x1403f00509034790,0x2848002c00265800,0x6001364000340500,0x486006802668002,0x132c0003c0d005,0x4888068026680049,0x142800034150050,0x800a12000de020,0xc00d0050900084,0x2848006d8026580,0x3401424000343e0,0x696c00a1242800,0x28001e8210050900,0x9d2000f0020028,0x4a1034013351e034,0x5002669b80680266,0x4b028d9004cb0345,0x431a4050b6009,0x2dc930a05b26c20,0x920001a6c89]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_1 : LevelN true n108_T 5 n108_d5_1 := n108_g5 (decHints n108_P 5 [0xf0f70ff0f0e5d]) (by decide +kernel)
def n108_d5_2 := Packed.states xRoots6 wBank 10 7 [0x31205328c0047c9b,0x320036e4d8905c12,0x1b826c930000d3,0x23406936]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l5_2 : LevelN true n108_T 5 n108_d5_2 := n108_g5 (decHints n108_P 1 [0x70f]) (by decide +kernel)
def n108_d5 : List (List Nat) := (n108_d5_0 ++ (n108_d5_1 ++ n108_d5_2))
theorem n108_l5 : LevelN true n108_T 5 n108_d5 := (LevelN_append n108_l5_0 (LevelN_append n108_l5_1 n108_l5_2))
def n108_x5 := toC16 n108_d5
set_option maxHeartbeats 0 in
theorem n108_len5 : 71 = n108_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n108_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 71) (nx := n108_x5) hs n108_cfg n108_l5 n108_len5 rfl
def n108_d6_0 := Packed.states xRoots6 wBank 10 32 [0x1001202e8dd004ab,0x621b1660003a099b,0x90362cc290d8970,0x6002424d83c1b12e,0x580434c000243634,0x6580040808658001,0x4004889b000041b0,0x4808659440000865,0x26c2528c8f000b,0x24a4d80092136918,0x126c000741936400,0x723d9bc021366f01,0x4989b6ec776e87b6,0x602216938004d800,0x40050b09c0000,0x1882c000167984e0,0xb4940000c0202d,0x300601]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_0 : LevelN true n108_T 6 n108_d6_0 := n108_g6 (decHints n108_P 3 [0xf0f00]) (by decide +kernel)
def n108_d6_1 := Packed.states xRoots6 wBank 10 32 [0x34c4030080b01125,0x16022260000a0101,0x44c3d02cb7000020,0x6022160500001816,0x180302d070000302,0x980605842738140,0x40b3d40a0300002d,0x5000058028981806,0x750000b0100142c0,0x1600a0e06816009,0x302c21004e702806,0x165b8140000a05a2,0x34c200000b34c580,0x58426980006816,0x2cd708c0002cd300,0x5044059ae0301a0,0x4004a4ba0012826c,0x500015996002544d,0x4b09b0012b26c2,0x1be02136049be4d8,0xa80005ccb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_1 : LevelN true n108_T 6 n108_d6_1 := n108_g6 (decHints n108_P 20 [0xf70ff0f70ff0ff0f,0x1f43fd1f43f33f33,0x33f05f05fd1fe1fe,0xe1fd1f70f43f]) (by decide +kernel)
def n108_d6_2 := Packed.states xRoots6 wBank 10 32 [0x11b4d900066024d9,0x783d800969360001,0x34c7b21cab6f47b6,0x4320945b01432000,0x6c484bcb61212e2d,0x4f26200136980004,0x7b14c1a2ac4a220,0x2664d80099136df,0x2423d3517d3417c0,0x4da6c00136129,0x30013826dbf1ed37,0x6090047a0009c93,0x12cec04805008f40,0x400024011e40900a,0x48a53685c0001236,0x906e5b0000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_2 : LevelN true n108_T 6 n108_d6_2 := n108_g6 (decHints n108_P 2 [0x22]) (by decide +kernel)
def n108_d6_3 := Packed.states xRoots6 wBank 10 32 [0x2048ba0201212ce6,0x760913c090a45b17,0x2e9c01f8123809e2,0x6570247096c9d024,0x48b64f0122e8124e,0x913c090625d1120,0x122e8120a49e194,0x10a84f03c0913c12,0x122e800024123681,0x785704a0915c190,0x2038da134122e812,0x641c000091e40002,0x1236808000123,0x45b000090086d020,0x48ba138122e83404,0x9178228245e0820,0x74]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_3 : LevelN true n108_T 6 n108_d6_3 := n108_g6 (decHints n108_P 2 [0xf1ff1f]) (by decide +kernel)
def n108_d6_4 := Packed.states xRoots6 wBank 10 32 [0x70da0700512cec,0x384f1740e1742e00,0xa49e070312e8bb0,0x40e13c120385d038,0x10da00009070da07,0x602212000380,0x4b32c251708f01c,0x19b29e8004d80002,0x594f80026c070004,0x27e00136038000e9,0x636c16080b77045f,0x763e0e05d82c0008,0x2ec160a0b7058912,0x60b000239b63808e,0x4003008e91304727,0x1176260060119a3,0x9f13000008db240,0x7a26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_4 : LevelN true n108_T 6 n108_d6_4 := n108_g6 (decHints n108_P 8 [0x450df01f51ff1ffc,0xe01f51f]) (by decide +kernel)
def n108_d6_5 := Packed.states xRoots6 wBank 10 32 [0x4ab13090008db,0x24782c00002758e,0x36c16000053e44c0,0x60b0645d82c00012,0x58552bc160000e36,0x380dc5d82c481760,0x416708bb1c06e26c,0x2c001b60b2365d,0x36c160000436c1,0x2c000dc6d82c260,0x12ec1610cbd70c7b,0x183713ea00fe0b08,0x504bb0584c240db1,0x65b02ca08dc6d82c,0x6c00014373e4e20d,0x210046d8000206e6,0xdb08000008d3001,0x5e00001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_5 : LevelN true n108_T 6 n108_d6_5 := n108_g6 (decHints n108_P 15 [0x3f02f0e30f51f01f,0x2f30f53f30f02f5,0xfcfc30f30f]) (by decide +kernel)
def n108_d6_6 := Packed.states xRoots6 wBank 10 32 [0xc02119197105f,0x32030060108c8680,0x1189f00005008464,0x6e28be5e0004d87a,0x8f97185f0944623,0x18040221a488060,0xdb24405008f91f0,0x2a380113e4880402,0x5008f50a003008f,0x1ae14000011a6140,0x400c023b4060a002,0xe8c968000046d96,0x8474340000c021,0x68ca3a0117a03006,0x744727c000140211,0xc8ce018040221a1,0x4024340002403009,0x1006011f20301201,0xd000030080e4643,0x88680c01804072,0x304402]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_6 : LevelN true n108_T 6 n108_d6_6 := n108_g6 (decHints n108_P 28 [0x2f12f22f12f450df,0x51f81f71f61f22f1,0xf42f71f32f81f61f,0x3f22f71f42f61f42,0x61f73f32f81f63f6,0x71ffc]) (by decide +kernel)
def n108_d6_7 := Packed.states xRoots6 wBank 10 32 [0x32bc0000c020110b,0x52018c6011da1e80,0x8ed0000f00c024,0x18040aa5222006,0x240000c020110d00,0x1f25200060018049,0x30092900003008,0x18048c80c00,0x2900003008044641,0x88480001804022,0x20103a4340000c02,0xc01828012520180,0x3b40305002011290,0x6010b47687a01804,0x8043b477008bd00,0x11b62c8045d8ee0,0xdb71c1e27c1e000,0x100800a160f0b201,0x236c3d004af0000,0x12028048c800280,0x646432014023e400,0x205a97a0000a0101,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_7 : LevelN true n108_T 6 n108_d6_7 := n108_g6 (decHints n108_P 22 [0x5ffc83ffcfc0e52f,0xf3efcf0f25f2efc1,0xffcfc00f00f15f83,0x93f81f450d]) (by decide +kernel)
def n108_d6_8 := Packed.states xRoots6 wBank 10 32 [0x500919000b5014f9,0x20028048c97a0000,0x400001402464001,0x46d8000280402232,0x6c3d0249f0a80000,0x4a0044f864010086,0x8db720252bc,0x18005d87a0713e34,0x18c0236d441fd4,0x3923f800388047c8,0x38c023e544000bb,0xa29361e8005d80,0x8f900043008d90,0x8c800a31360008a,0x804464001140201,0x3a011b20003a0,0xbb0f4142edca1fc,0x51761e8084f9b401,0xf4d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_8 : LevelN true n108_T 6 n108_d6_8 := n108_g6 (decHints n108_P 14 [0xffcfc83ffc93f93f,0xfe6ffcfc53f52f32,0x73f73]) (by decide +kernel)
def n108_d6_9 := Packed.states xRoots6 wBank 10 32 [0x30403d27c3d72cbb,0xc218046e8b60117,0x10da00057024da0,0x4000121c9b4000ae,0x684d0e4ba0c8392e,0x726d0001c81c6,0x4ba00039010da040,0x5000020026589c1c,0x1b734312e9cc0c4b,0x136050fa4d8fa071,0x20c4ba7387b0407d,0x141493c0003a4d89,0x51c7d26c1d1f49b1,0x6e80524f39e1493c,0x333c200000336,0x211e5f0124d80c1,0xc803010cb520]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_9 : LevelN true n108_T 6 n108_d6_9 := n108_g6 (decHints n108_P 4 [0xcd62f00f62f]) (by decide +kernel)
def n108_d6_10 := Packed.states xRoots6 wBank 10 32 [0x336c9400c8f,0x84780c140066785,0x32c030442133d490,0x780685800018c6,0xccb00c922bc0a00,0x50880199e220000,0x4cf0280000c1542c,0x597c021360000610,0xc6f3e8be0108,0x17e7587018006758,0x30110b00003,0x1605000180068587,0x110b0280000c3e4,0x6002944d81000006,0xc2136c000340336,0x4d80001842658000,0x4db0007726c0052c,0xee021961180001,0x1b08c0000c0442c0,0x3180559803e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_10 : LevelN true n108_T 6 n108_d6_10 := n108_g6 (decHints n108_P 30 [0xf91f91f52f71f61f,0x5d1cabfca3f72f72,0xab5d70f25f0e5d1c,0xf25f5d82f5d5d65d,0x92f15feb83]) (by decide +kernel)
def n108_d6_11 := Packed.states xRoots6 wBank 10 32 [0x333dd11f8c0010ab,0x14018b46780c0680,0xdb00c78010ee0,0x4d800a613606040,0xdb0a0242ec0939,0x4d83c1413e060500,0x4dd1640e26d4d000,0x5048729360601a08,0x1b091d32e824748b,0x174080b24d8142c9,0x41ec24034bb0904a,0x5e7d0180001a6eba,0x3000210f9030001,0x290086d9c802136,0x34d903000034db00,0x6000109b6060000,0x2a0009b5380026c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_11 : LevelN true n108_T 6 n108_d6_11 := n108_g6 (decHints n108_P 23 [0xc00f1e11fbb92fab,0x5d1c60f3d00f60fc,0xe5d1c33f450df60f,0xab5dab60]) (by decide +kernel)
def n108_d6_12 := Packed.states xRoots6 wBank 10 32 [0x60009b03023000db,0x3c2513ca78b24d94,0x180d3741e0349f0,0x42c936530444f818,0x79d52782a1649b29,0x74bae3f03ceb13c0,0x34004f903c5d004,0x9da03068009da00,0x40043742c340100,0x26ca800095e000,0x30181d004cd0001d,0x4e0099e53800009b,0x4cb398012ac062,0x600136ec0be15000,0x7c251c88f7645f29,0x47aa00200265bb42,0x10c01365db004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_12 : LevelN true n108_T 6 n108_d6_12 := n108_g6 (decHints n108_P 9 [0xf00f60fccab60f3d,0xfc0e80]) (by decide +kernel)
def n108_d6_13 := Packed.states xRoots6 wBank 10 32 [0x4db01843004cd,0x16031ce0099e7380,0x340137468000013,0x2678d210802678d2,0x50004cb0287900,0x578140000a00a160,0x40d014013b458004,0x97a05000028028c,0x5b01421004ed1600,0x400099e10000009,0x123c320100132c06,0x1e14000009b64a00,0x4401374060a0013,0x247822108026781a,0x4cf3a00123ddc00,0xc600996050600,0x4ed0280003c0142c,0x59240095e0781a00,0x44004cf11000004c,0x140002a00a16050]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_13 : LevelN true n108_T 6 n108_d6_13 := n108_g6 (decHints n108_P 22 [0xb3f35f90fd30dfab,0xfa2fa1f90fb3fa1f,0xfb1fa0f90fababa2,0x2fc2fb2fb1fa0fb2,0xd]) (by decide +kernel)
def n108_d6_14 := Packed.states xRoots6 wBank 10 32 [0x5004dd03415004ed,0x74000420099e0001,0x210013e4001bc013,0x2758701800275800,0x40050b000bf00,0x500018002858700,0x50b028000f80142c,0x9506d8100000800,0x136c002a09b0000,0x68026c800068,0x1004cb00021004db,0x1211800009b60004,0x50900045010014,0x2002858000e808,0x4af1e8012f42300,0x6780c009506790a0,0x40d004ed0180d004,0x9ba0696c009da42,0x603401334060340,0x26780c10802678,0x2822004cf028a1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_14 : LevelN true n108_T 6 n108_d6_14 := n108_g6 (decHints n108_P 49 [0xfd2fb1fa0fd2fc2f,0x6ff2fc3fe2fc3fe2,0xbb5da1f5d80fd3ff,0x2ff3fe3f43f350df,0x7f04feb5d5dd3ff,0x3f17f90f14fabd1f,0xbb4cfbbf3f90f3de,0xf90f45fe1fb30df,0x24f55f4cf27fa]) (by decide +kernel)
def n108_d6_15 := Packed.states xRoots6 wBank 10 32 [0x1004cf0285a004cf,0x5a75042009da031d,0x8c0133c7a084013,0x6009566c8025580c,0x4ee01951004ed16,0x3c93eee8be3c0080,0x4db54800014db034,0x4000029b61000002,0x1609f1601127c2,0xde029f4003bc5d8,0x26c001600536c00,0x360001a029b6000b,0x536c00014213,0x46d000049826d046,0x304da0000930,0x1913610000611b41,0x34c250808f080,0x5810100006987010,0x1530009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_15 : LevelN true n108_T 6 n108_d6_15 := n108_g6 (decHints n108_P 22 [0xf14f24f55f04f27f,0x650df5d5d81f1c90,0xd5d650df650df05f,0x5feba1fbba2fb3f5,6]) (by decide +kernel)
def n108_d6_16 := Packed.states xRoots6 wBank 10 32 [0x30882027c005509b,0x36150aa478402093,0x23c2a0c89b025552,0x24d854ef9361504a,0x7b0015626c2a55,0x298124785420936f,0x4cb0013426d5717c,0x12549962980004,0x6f36800024863680,0xbe002ae4d800048,0x30c89b0c81d26d58,0xef08be128fc4784,0x941d23d590942d3,0x4128b65584a1191e,0x2028000d37883c2b,0x2b4001360]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_16 : LevelN true n108_T 6 n108_d6_16 := n108_g6 (decHints n108_P 3 [0x65f66]) (by decide +kernel)
def n108_d6_17 := Packed.states xRoots6 wBank 10 32 [0x31a05523c220a09f,0x367581c4d800ad93,0x26c005749b0015c2,0x64d96e1f1365b8d4,0x6c480000e34c0078,0x1d8071b4002b04,0x45b0389b001e426c,0x293ef28f6051d64d,0x49174b97985f0345,0x1a5e814248006d8,0x349f0289327c49,0x36f38f6002bc4d86,0x9226c0003c0d3,0x68f8fe05000389b6,0x6c005809b0295f27,0xb08004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_17 : LevelN true n108_T 6 n108_d6_17 := n108_g6 (decHints n108_P 14 [0xf00f37f47f47f37f,0x1fb1f34fa0f34f34,0x75f75fb2f9]) (by decide +kernel)
def n108_d6_18 := Packed.states xRoots6 wBank 10 32 [0x31100d27c441289e,0x2a6dac400136f40f,0x5907758c5f0000d0,0x971e405090001a6,0x4c480012f3c84800,0x6989035966240bc5,0xab7a47b04048000,0x3d64dbd43d8a635,0x6a2e09b001ec26c0,0x1962987c55bda3d8,0x3001ee3a85300004,0x6065bde29800718a,0x42a4cb14c007,0x60013600152f8996,0x1f226c86158ba58,0x1810c5d0009a9360,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_18 : LevelN true n108_T 6 n108_d6_18 := n108_g6 (decHints n108_P 14 [0x57f0085f22d2fc2f,0x966657f85f]) (by decide +kernel)
def n108_d6_19 := Packed.states xRoots6 wBank 10 32 [0x6010da02000218f2,0x76000de021b40010,0x84010db0c0842,0x1d86d07049976,0x4c7b02893000db04,0x6d93600060069b6f,0x2cc007d09b000,0x19b6001da02196b2,0x5b7d40026c0a000e,0x1701f1360001a1f1,0x4010db00165010cb,0x1a6d800b31360006,0x36c850009b214000,0x750426d8000696c,0x689b0007a084db00,0x34136b38004d8003,0x1f626d690009b001,0x11800229b600]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_19 : LevelN true n108_T 6 n108_d6_19 := n108_g6 (decHints n108_P 24 [0xfc3fbe0dfe2f72f6,0xf6f6fa3ff2f5cf5c,0xe3f80f1cd3f67f67,0x4febebf3fbb60fbb,0]) (by decide +kernel)
def n108_d6_20 := Packed.states xRoots6 wBank 10 32 [0x35a81d26d6a0109b,0x618086d2d60013,0x30cda00078010da0,0x6118003c1b411800,0x607b7dc7b0016c26,0x2f9dc62136fc8f6f,0x51e034bb7ec5f7e8,0x68440693e6e01a4f,0xd254dd08806034d,0x1d24f81a2d13e030,0x326c0a0885b36c22,0x3e05044b69b6050b,0x27c223709f088212,0x40e93afe0be030f4,0x6cef2ec2208c9f08,0x202d9362]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_20 : LevelN true n108_T 6 n108_d6_20 := n108_g6 (decHints n108_P 16 [0xf60f17f00f14f92f,0xf24f27fabab77f45,0xf000f24f00]) (by decide +kernel)
def n108_d6_21 := Packed.states xRoots6 wBank 10 5 [0x32281d2742210c9d,0x36118824d8820e93,0x7f41d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l6_21 : LevelN true n108_T 6 n108_d6_21 := n108_g6 (decHints n108_P 0 []) (by decide +kernel)
def n108_d6 : List (List Nat) := ((((n108_d6_0 ++ n108_d6_1) ++ (n108_d6_2 ++ (n108_d6_3 ++ n108_d6_4))) ++ ((n108_d6_5 ++ (n108_d6_6 ++ n108_d6_7)) ++ (n108_d6_8 ++ (n108_d6_9 ++ n108_d6_10)))) ++ (((n108_d6_11 ++ n108_d6_12) ++ (n108_d6_13 ++ (n108_d6_14 ++ n108_d6_15))) ++ ((n108_d6_16 ++ (n108_d6_17 ++ n108_d6_18)) ++ (n108_d6_19 ++ (n108_d6_20 ++ n108_d6_21)))))
theorem n108_l6 : LevelN true n108_T 6 n108_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n108_l6_0 n108_l6_1) (LevelN_append n108_l6_2 (LevelN_append n108_l6_3 n108_l6_4))) (LevelN_append (LevelN_append n108_l6_5 (LevelN_append n108_l6_6 n108_l6_7)) (LevelN_append n108_l6_8 (LevelN_append n108_l6_9 n108_l6_10)))) (LevelN_append (LevelN_append (LevelN_append n108_l6_11 n108_l6_12) (LevelN_append n108_l6_13 (LevelN_append n108_l6_14 n108_l6_15))) (LevelN_append (LevelN_append n108_l6_16 (LevelN_append n108_l6_17 n108_l6_18)) (LevelN_append n108_l6_19 (LevelN_append n108_l6_20 n108_l6_21)))))
def n108_x6 := toC16 n108_d6
set_option maxHeartbeats 0 in
theorem n108_len6 : 677 = n108_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n108_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 677) (nx := n108_x6) hs n108_cfg n108_l6 n108_len6 rfl
def n108_d7_0 := Packed.states xRoots6 wBank 10 32 [0x322c012bc8b0b0be,0x5d9ba3d9166e97,0x7f87f0016e2ec8b0,0x4081e04f9e00713e,0x6c000b0133e9201f,0x4f8ca0993e098625,0x132edff1fc130a4,0x18a84f83c0993e12,0x1fc13014013b41,0x4023f800048266dc,0x7094132bc3204cbb,0x3a268265d8261e15,0x4c0e36c130440e3,0x6d820000266d800,0xc7f8087f0001301,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_0 : LevelN true n108_T 7 n108_d7_0 := n108_g7 (decHints n108_P 25 [0xf0f6a0df223f0f32,0x270f270f22016000,0x3033f30]) (by decide +kernel)
def n108_d7_1 := Packed.states xRoots6 wBank 10 32 [0x32f6041fc4e04cbb,0x265d9e20997a4502,0x114132f6051fc410,0x41611c5f03a0997a,0x68362dc000b0173e,0x5dc0c3f8301b16e0,0xb70b02927c2c0c4,0x61760606c5b8061b,0x71fc1e0b09f0902,0xa1b16e1b0025bc,0x136c090d8b74847f,0x6e0886c5b8001601,0x2cc36054b703c362,0x45b8281b1660006c,0xd8042dc060d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_1 : LevelN true n108_T 7 n108_d7_1 := n108_g7 (decHints n108_P 48 [0xfb80df51e233f2b1,0xdf3bd1f03f43f87,0x9e1fd1f443f924b8,0xbf80dfe1f13f405f,0xf40bf80df05fb0f0,0x43b51f0df1f51ff1,0x1f4901f449451f]) (by decide +kernel)
def n108_d7_2 := Packed.states xRoots6 wBank 10 32 [0x3000812ec81054af,0x5e40808579020a17,0x2ec151b0af03c6c2,0x5782836176000d8,0x207f0106c2bc061b,0x58021b7048ff0,0x2ed221fe0a1fc,0x1008579440315e51,0x39010af000b92eca,0x136918fe0d9464f9,0x12f8a30b89f000a3,0x7c0006a0c9f44603,0xbc00064fa234192,0x6328324f8620c976,0x24064bb0a41927]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_2 : LevelN true n108_T 7 n108_d7_2 := n108_g7 (decHints n108_P 50 [0x2f10330f430f014,0x30f01f4d53f002f1,0x12f2b0112f53f02f,0x61f022f22f0185c2,0x71f023311071f30,0xe80df0b470f0]) (by decide +kernel)
def n108_d7_3 := Packed.states xRoots6 wBank 10 32 [0x50645427c1e0649f,0x120c9b602832009d,0x64af0c8192ec000,0x20c9760c8785784a,0x38db04419038dd13,0x80000c9b6000320,0x60b1fc000640436c,0x60fe270325da483f,0x71064bd228192f60,0x17a928fe208325d9,0x62ec1d064bd11419,0x25d8183b176018e,0x4af1d8052ec760,0xa176460005d918,0x48142ec003c8bb23,0x6a189767]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_3 : LevelN true n108_T 7 n108_d7_3 := n108_g7 (decHints n108_P 43 [0xf61f1018be80df0b,0x12f42f032f81f1f1,0x2f2b32f01181f22f,0x90043b0a0df09244,0x2401104340]) (by decide +kernel)
def n108_d7_4 := Packed.states xRoots6 wBank 10 32 [0x7090352ec350a49f,0x486a6d83c1a93,0x3787b8387f8347f0,0x7078f60006a021b6,0x6e121fe111fe101f,0x5d81e79976798305,0xf2ee131fcf4060,0x30ff0a8ff0a0fe7a,0x3b0016f26d271fd2,0x1e018767590e1d9,0x10ecbb03c3b004eb,0x4e1493e138625d89,0xcef09c0000cfb0,0x613806021de0304e,0x9c242e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_4 : LevelN true n108_T 7 n108_d7_4 := n108_g7 (decHints n108_P 69 [0xf33063f05b03c05b,0x73f73f63b633663,0xf52f210343b448b0,0xf0333201515f3483,0xf023393f00e6f393,0x33090099db000e6,0x62f62f]) (by decide +kernel)
def n108_d7_5 := Packed.states xRoots6 wBank 10 32 [0x609c9f03027000fb,0x27784e000027d83,0x9c04004ef018270,0x49b613800029f6,0x7c270000436c2700,0x5b82c0596e1104e5,0x4030080b3d40b0dc,0x10167980a010167a,0x770180202cf70000,0x620597601016021,0xc0b3ec2902c9f,0x1677814018167b80,0xc0b010ef018030,0x167d84805976,0x300b3dc5202cb703,0x9f60f0164f8140,0x40a02c013dc0002c,0x20027780c0580277,0x502cfb02c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_5 : LevelN true n108_T 7 n108_d7_5 := n108_g7 (decHints n108_P 47 [0x72f591f62f91f91f,0x460f11f92fa3f544,0x90f80f60fa3f472f,0xf35fa3f80f11f92f,0x1f92fa2fa1f35fb3,0xfb1f4a0fb3f11fa,0xe2fb2fd2fc2fb2fa,0xf2f60fc2fe2fc3f]) (by decide +kernel)
def n108_d7_6 := Packed.states xRoots6 wBank 10 32 [0x2cb70280502cf7,0x165b800048166d84,0x3cc0a0440b35c890,0x4000166981000016,0x2cb70000b010db02,0x59ae068165b8680,0x4bf02c212dc0a018,0x297c118165b84405,0x702ec003d4bb0bcf,0x13e940ff0b0fe002,0x11f8003d89b06cf6,0x2e3f85e000567d25,0x782b27c240acbb8,0x43fc303f8562a13e,0x242b36c2a0acaf4a,0x4323f8000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_6 : LevelN true n108_T 7 n108_d7_6 := n108_g7 (decHints n108_P 73 [0x2bd3fd3f2bf2ff6f,0xfa0f35f44408845c,0xff3f4774e3ff2fb2,0xb1f54c2fb3f80f04,0xfa1f17f14fe3fd2f,0xff3fc3fa2f514fe2,0xf0031101004f2b17,0xf1102334cf01b04c,0x27f55f27f45f245,0x155f]) (by decide +kernel)
def n108_d7_7 := Packed.states xRoots6 wBank 10 32 [0x70ac3c2bc320acbb,0x1c6d89a15976958f,0xacdb8687f0002b0,0x600056021b608000,0x6c7f1382b2ed2c1f,0x3f85e189770e0ff0,0x4032ec2f0a49f874,0x78485d8184197641,0xd004bd0782f27c2,0x1770f0fe418025d9,0x42ec00234bb20c05,0x285d8007b9764682,0x936e1f1fcf70,0x6d9be3dc403f85e,0xbc0001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_7 : LevelN true n108_T 7 n108_d7_7 := n108_g7 (decHints n108_P 53 [0x5f8b65f124f24f01,0x9245b0302fb0336,0x204090043bc90df,0x337f0401011e435b,0x47f047f63b6637f3]) (by decide +kernel)
def n108_d7_8 := Packed.states xRoots6 wBank 10 32 [0x5c4bb8887f8847b,0x7ab90f6472e45d80,0x1fc00238bb238012,0x67c01c4fc483fc46,0x686605cbe040f827,0x1882e5d8002002e7,0x42905c9f1941727c,0x783c0b93e1202e5d,0x5004173b4171509,0x15e1502e57c4a3f8,0x70000905cdb25817,0x2e578640b977130f,0x9c7f0f0172bc250,0xb81c6d89a0b977,0x8a07f00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_8 : LevelN true n108_T 7 n108_d7_8 := n108_g7 (decHints n108_P 33 [0x2200231008b4443b,0x2b245f2201300623,0x301134f34f]) (by decide +kernel)
def n108_d7_9 := Packed.states xRoots6 wBank 10 32 [0x5cdb3140005cfa,0x1e000080b9b60800,0x138172ec10018173,0x2330345e8820b976,0x7466024bd198182f,0x5d80033176330225,0xbd0686d2f466050,0x97a048da5e8da0c,0x142ec001b4bb1b41,0x177150ff148fe368,0x51fc1e1009f09040,0x563f800048806da5,0xb07b00040010db8,0x7178f7170ff168ff,0x13c8827e301f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_9 : LevelN true n108_T 7 n108_d7_9 := n108_g7 (decHints n108_P 39 [0x85f131075f175f3,0x80df13f190df85f1,0x5f75f057f57fb0fd,0x4d82f65f0d670df8,0x108b43b14108b43b,0]) (by decide +kernel)
def n108_d7_10 := Packed.states xRoots6 wBank 10 32 [0x70c4bb8c87f8c47f,0x77198fe278524f89,0x2f4033e4af25c032,0x5d8187d97a061f4,0x789f030972ec4f09,0x3fc6a3fc683f89e0,0x4012f4fa004bd8d8,0x18025792e009767d,0x3b8dc7f3e4012bd7,0x4723fc703f92e029,0x31fe3a1fc4f1109f,0x76438345dc783fc7,0x2f87b060bb190182,0xd2e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_10 : LevelN true n108_T 7 n108_d7_10 := n108_g7 (decHints n108_P 55 [0x403025b0be0df033,0x90df401a990df062,0x5b010605cf01e18,0x3201303030301103,0x367f2067f300]) (by decide +kernel)
def n108_d7_11 := Packed.states xRoots6 wBank 10 32 [0x3190022dc645d0be,0x6e320005d8c80797,0x1fc0a190b7020642,0x257c7e3fc7c3fc7a,0x10bb1ec0f2ec7b00,0x200fe3d8005d8f61,0x7f000fc2ee411fe,0xfeba8fe240ee24,0x1b2200e27d311fd3,0x13e051104f800441,0x22f81a070be04088,0x34758ca0d13e2b83,0x3ac1a1509f03c030,0x128345781e0d002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_11 : LevelN true n108_T 7 n108_d7_11 := n108_g7 (decHints n108_P 59 [0xdf26b2077f422232,0xb3035042077ffe0,0xf0f0df42014200cb,0xdf30005b005b1f0d,0xdf1e303f0df32f0,0x4f0df0003f0df02f,0xb3cd00]) (by decide +kernel)
def n108_d7_12 := Packed.states xRoots6 wBank 10 32 [0x680e36c1a0f0af,0x3c0d176248345d80,0x1a36c1a1acbb1,0x43f820000346d814,0x7d321fc1a128be90,0x398c5bc863fa663,0x47f9107f318002ec,0x68005daec0095f22,0x5f91c1827e461fcf,0x10e5d90e0f977240,0x71580e27d771fc00,0x3e080ac4f8142b13,0x4dc7f4d87f06ca42,0x5205c4f80052136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_12 : LevelN true n108_T 7 n108_d7_12 := n108_g7 (decHints n108_P 79 [0xdf35f0df5b030c13,0xdf17f0df77f136f0,0x34f0df1afe0df8f0,0x13238f0df37f0df,0x24010b70df01035,0x10001b05b5b05b00,0xdf06cfaf0df6cf00,0xdf30cf0df342bf0,0xf0cf0df3300110df,0xaf0df0df0d]) (by decide +kernel)
def n108_d7_13 := Packed.states xRoots6 wBank 10 32 [0x715c182f81c060be,0x60c02a758ca0c13,0x54013ac181509f0,0x1e15e1283057830,0x60bb00018038db06,0x399764c0305d8ba0,0x182ec38060bb060,0x41b6050000c1b63a,0x381fe491fc100001,0xfe9c8fe250305f2,0x23f007048023da4a,0xe0900a7e00e0182,0x8b601c00048fa0,0x45f010038247b024,0x2cbe31c122f87504,0x917c2e0245f0242,0x3f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_13 : LevelN true n108_T 7 n108_d7_13 := n108_g7 (decHints n108_P 65 [0xb2cb5bbf0df1fbcb,0xdf1ff0df1ef0df25,0xf13ff0df53010001,0x7fa5f295f223001d,0x44f228cf7cfa7f49,0x9cf2a7fa5f95f54f,0xf270df244f54f44f,0xc01dfacfb7f2901d,0xdf7cf9cf97f54f22,0xf44fbcf2e01dfd01,0xcc]) (by decide +kernel)
def n108_d7_14 := Packed.states xRoots6 wBank 10 32 [0x6048aa2f812294be,0x7c060245f0060917,0x2f812014be048012,0x45f0360917c04824,0x48ba048112f81203,0x917c040245b0000,0x2e2f810048be018,0x60047b0240217c09,0x7c01c03070fc01c1,0x11e0e17c03838029,0x70001c3e81c3fcbe,0x387b00e0e0287d00,0x2f875070be020070,0x5f0382597c63838,0x70be070aa2f85c07,0x97c060385f0060,0x70]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_14 : LevelN true n108_T 7 n108_d7_14 := n108_g7 (decHints n108_P 103 [0x229bc7f2b8cfdcf2,0x11df411df244fecf,0xdfb7f22611df95f5,0x244f54f2811df711,0xbcf22a11dffcfa5f,0xd11df2c11dfb11df,0xfcfa7f22c7fe11df,0x1df222f11dfe11df,0x1dfd7f121df22202,0x44f222021df54f32,0x1df22421df121df2,0x721df621df244f52,0x22821df3b3b24d7f,0xdf270df224921df,0xb21df9a21df44f27,0x1df921df821df3b4,0xb270dfc21df942d0,0x1df9e21dfd21df43,0x4f2]) (by decide +kernel)
def n108_d7_15 := Packed.states xRoots6 wBank 10 32 [0x60241c2f81c014be,0x7c078385f0380897,0x2e800070ba070152,0x5f00c0e17c0e028,0x8f501c372dc1c01,0x380a011ea038060,0x23cc07000023cc,0x393e038625d80e0a,0x33b4070a49f1940,0xe0182a7680e078,0x3050f901c0000cf9,0x5a0400e019ea0380,0xc043b40601c033,0x62916e038485d80e,0x1c5427c1e01c9f01,0x29f203940029ea0,0x407014143e407000,0x100380a7a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_15 : LevelN true n108_T 7 n108_d7_15 := n108_g7 (decHints n108_P 57 [0x3b4494031df031df,0xf6b131df49131df4,0xf23a7f3a5f95f554,0x1df4411dfc21dfec,0x31df0ead8d21df51,0x31dfc0fc0f2c9c72,0xdfe21df611df1d2,0x1df711dfb7f30b19,0x84811df0bd80dff2,0x6c4c70b0e6d]) (by decide +kernel)
def n108_d7_16 := Packed.states xRoots6 wBank 10 32 [0x512ced01c75014ed,0x7603800049b60380,0x27c07384b701c322,0x5784a0395e0d8b8,0x38db01c4d2ec070f,0x3f80e4496e038000,0x40f12caf9307f92c,0x780e2e97a038e25e,0x4b054af9387f9347,0xe001e61c00e5b8,0x32ec0801c003cc38,0x36038b8001b60009,0x1c00294db170002,0x21b60800e001b6,0x6c0801c143cc0700,0x7a80e1a16e0a0965,0x20070d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_16 : LevelN true n108_T 7 n108_d7_16 := n108_g7 (decHints n108_P 84 [0x1dffcf821df97f0b,0xbcf3104a11dfa03,0x331df4b11df331df,0xf0d4d11df4c11df1,0x3420b503c7f4e11d,0x21df00f11df020b3,0x431dfe7f0b1085c0,0xd3300111921df7cf,0x1df48cf00531df00,0xdf1731df631df412,0x31dfd7f931df0831,0x431df82f4d231df1,0x7c321df4c740f2]) (by decide +kernel)
def n108_d7_17 := Packed.states xRoots6 wBank 10 32 [0x712ce702007264f5,0xe4f80e5d1760400,0x12caf01ce027cbb0,0x42e13e020965780c,0x6c5c0b89f4f47f3f,0x5d80e9d95e03a745,0x47f2a8a527c074f0,0x3a005e80e2197b27,0x7f4f87f01c4e2ec0,0x4a23f80e20977280,0x701c1d2f407114bd,0x5f298fe9f8ff290f,0x2fc16118bf058372,0x65f82c2397e3e02c,0x1619]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_17 : LevelN true n108_T 7 n108_d7_17 := n108_g7 (decHints n108_P 63 [0xdfa21df901df9cf,0x80dfb21dfacf0b19,0xf0b1f7f4c01df0bd,0xd80dfa31df0431d,0x104e01df00531df3,0x1dfa31df4dcf4ccf,0x24731df4421df563,0xb5621df104521df,0x1df142831df721df,0x1dfc31dfb31df393,0xfa50df50fe31dfd3,0x41df141df041df08,2]) (by decide +kernel)
def n108_d7_18 := Packed.states xRoots6 wBank 10 32 [0x8bb05803008ed,0x45f82c000047d8e,0x1b89f1300227c4c0,0x40297a0b00257804,0x6c162fc16024bf05,0xb0225f82c0717e0,0xbb1c07b058702ec,0x1760b0005f82d2a,0x142ec160e8bf0580,0x2c5f82c0317e0b0,0x6010bf0582e2fc10,0x2c2613e0b0985f82,0x27c161b8bf1305f0,0x65e8c40116e0b0dc,0x5cbd188372dc340d,0xa1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_18 : LevelN true n108_T 7 n108_d7_18 := n108_g7 (decHints n108_P 110 [0xfd31df441df341df,0x31df18f341df041d,0x641df18f6d141dfc,0x641df18f241df50f,0xf441df241df741df,0x1dfb5f941df3841d,0xdf28fb31dfc5f5b4,0xdf38f08f440dfe41,0x48f0151df313f051,0x941df5a0df351df,0x2f10f65b7451df00,0x8fc5f810fc5fb5f7,0x6551df0151df38f2,0xdf58f651df10f10f,0xdf310f1951df0851,0xdfb51df10710fa51,0x58fd51dfc51df651,0xb0f68f851df151df,0xa0df168f5b0f51df,0x48f061df00b41df4,0x68f161df68f951df,0x61df33236351dfa0,0xd5f64f2]) (by decide +kernel)
def n108_d7_19 := Packed.states xRoots6 wBank 10 32 [0x7050372ec000dcbb,0x760206e5f80c1b97,0x154022fccf000023,0x6100045ba840117f,0x747c1189f2f0022f,0x108c7e8060108c7,0xdf00002118db014,0x313e5e0fe0300423,0x2e27c001189b06c4,0x1fa3e006011fa230,0x7244022ec7c01402,0x2c0117e3e004021b,0xa0022de57008bb9,0x23388e4f9680117e,0x8473f403008473f,0x6f8000108e6d80a0,0x403008fd0180211c,0x33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_19 : LevelN true n108_T 7 n108_d7_19 := n108_g7 (decHints n108_P 100 [0xdf74fd5f20f1010f,0xf6d10f74f1d2cd51,0xdf1d2c50f561df20,0x1df78f2b31df3561,0x1df961df0861df76,0xf78fa1e5fa50dfa6,0x5f961dfc31df761d,0x1df30a61dfc61dfe,0xd033a088f0f5f0d6,0x1df0071df0d61df0,0xdf371df2c271df17,0xf371df171df10e31,0xdf271df571df471d,0xf98f08f32c50f471,0xfa71df971dfb8fa8,0x71df98f861dfb71d,0xe71dfd71dfc71dfa,0xdfb8f0d0f71dfa8f,0x1dfc71df141dfb71,0x71df971df930dff7,0x1df2cd71df081df5,0x18]) (by decide +kernel)
def n108_d7_20 := Packed.states xRoots6 wBank 10 32 [0x2010df19c05008fd,0x303f8ce0713e3380,0xc4022ec1019c9f9,0x2148044f8ca0113e,0xc023f40900c023f,0x7e8060101c7e8360,0x3008fb00c11008,0x21de03006011de00,0xf00c023b4030080,0x47e8060102a768,0x500003008f900003,0x28011f2018041d1f,0x3f40600c023b4030,0x6010087e82001804,0x8bb00c02010ed00,0x5f818000047d8480,0x9f0780227c1e008,0x7800010027d8042a,0x1802004e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_20 : LevelN true n108_T 7 n108_d7_20 := n108_g7 (decHints n108_P 136 [0x1dff5f181dfe70df,0xf2c481dfd8fc8f07,0x8f2ce8f581df1d98,0x6f581dfc8f20febf,0xe8fd8f2ceb981df0,0xfa81df2c06ff8feb,0xdf2c09fc81dfb81d,0xe20f8ad19f09fb81,0xf20fc71df961df0,0x20fad0e20fa3fad2,0x91df29f20f20f6d,0x91df291df39fadad,0xd769f2cad59f49f3,0x991df2c2c89f79fa,0x2cd71dfa61df0e2c,0x91df6e2c92fc0f2c,0xd2cc0fc0f79f39fa,0xf1d99f1d2c291df1,0xc2c1dc91df2c391d,0xd181df271df1d1d2,0x19f3e1d11f84f1d1,0xf00f89f69f59f49f,0x91dfa9f6dbba9f00,0x1dfe91dfa9fbbbbe,0xabb5fad0a1dfbbf9,0xabb9f2c1a1df]) (by decide +kernel)
def n108_d7_21 := Packed.states xRoots6 wBank 10 32 [0x1008bf00804004ef,0xa011fa280045f8f,0x3f41b014023f4090,0x2028047e80a0101c,0x14bd00005008fb04,0x7e97a028047e96a0,0x5008fd14005008,0x51fa0000a011f200,0x5050023e4050083,0x87e820028047e8,0x236c2a008bf01402,0xc048046f8000480,0x80437c32008bb0,0x20115e128045f836,0x34022ec020f0af09,0x101c6d8d00117e2,0xbf01802038df000,0x7822010086f8aa01,0x50c7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_21 : LevelN true n108_T 7 n108_d7_21 := n108_g7 (decHints n108_P 96 [0x1d2c50f1a1dfab1d,0x1df16fa50df3a1df,0x70df6a1dfa8f2c5a,0x20f3a1df1c10f2ce,0xf7a1df2c6a1df16f,0x1d7a1df9a1df8a1d,0xc5f8a1df10faa1df,0xad20ff71dfe5fd5f,0xd60f6daa1df9a1df,0xd6dca1dfba1df6d6,0xca1df1dba1df99f6,0x1df78f28f10da1df,0xd8fea1df16fc8fda,0xa1df481df10e41df,0xfa1df0b1dffa1df5,0x8f1b1df2c2c440df,0xf012b1df1d2c2c18,0xf581df38f2b1dfb8,0xdf0b1df971df6a1d,0xf8f2c051dfe8f3b1,0x104b1df0]) (by decide +kernel)
def n108_d7_22 := Packed.states xRoots6 wBank 10 32 [0x318c022fc30008bf,0x7f2c8fe0001e011f,0x8bd1c4022f65a1,0x40a9f6220045f8ba,0x6c000080437c0000,0x107c7d800180047,0xdb01800008fb000,0x4021f60800001,0x22fc000080436c0,0x1f6010081d1be808,0x4008043ec0605002,0x7a0317e1e8045f82,0x2fc0696cbf0f47f0,0x6f8042d17e11004,0x4006008df0180201,0x117b2e0fea28fe0,0x100008bd10c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_22 : LevelN true n108_T 7 n108_d7_22 := n108_g7 (decHints n108_P 99 [0xfc9fa81df2c5b1df,0x6b24c9fb81df4b1d,0xc81df8b1df57b1df,0x9b1df19f09f7b1df,0x91dfab1dfc9f29f,0xf651df4d39fbb1df,0xfba1df291df1cb1d,0xf049feb1df4ddb1d,0xc1df1c1df0c1dfd9,0xf06f80f4d74f58f2,0xa1df1a1df59f391d,0x1df69f4d2c3c1dfc,0xfc61df89f4d79f4c,0x2c5c1df991df081d,0x981df90f50f6c1df,0xb1dfea1df2cb9f2c,0x1df38c1df07c1df3,0x1df50f50f4c1dfbb,0x1df0741df6c1df9c,0xdfac1dfbb2c50f08,0xc9c1df2c6c1dfa91,0x51df5cb1df6b26f2,0x26fdb1dfb]) (by decide +kernel)
def n108_d7_23 := Packed.states xRoots6 wBank 10 32 [0x22ee5d1fc4e008bb,0x7aa30ff2f0fe2080,0x114022f445008043,0x20117a0e804021fa,0x5c112f857024be07,0xae5d0ae0a97c2,0x57010be15c142e8,0x70361c97c048725f,0x3a044392f839038b,0x17c080725f0001c9,0x12bc00004bb0e404,0x625d8080095e0300,0xc4bb980312ee5f0,0x63e8f7308625d8ba,0x6c312ee621e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_23 : LevelN true n108_T 7 n108_d7_23 := n108_g7 (decHints n108_P 74 [0x242c2c10c51df2c1,0xdf0c1df1dd9f6b03,0x2c1df51c1df1deb1,0x3b4494cc1dfcc1df,0xdfdc1df49dc1df4,0xb1b2fc1dfe9f0b82,0xfe9f1d1df0d1df20,0xd1df2d1df1e21d1d,0xdf1b24d1df2d1df3,0x21f1ab21fab103d1,0xf9f0007d1df6d1df,0xb1bfb1e01af00af]) (by decide +kernel)
def n108_d7_24 := Packed.states xRoots6 wBank 10 32 [0x3020312ec31038bb,0x76080625d8141897,0x27c650549f000052,0x61493e0e8fe32810,0x2926c290389f06,0x50524f8520a1360,0x6630a49f0402927c,0x583a1493f320524f,0x1f0a66526c291f49,0x17e040524fa8e149,0x70000900cdb08003,0x76a40fe030120199,0x6c03010cf0c8032,0x6140065f89a01976,0xc0e33c0000c0e36,0x2923f80c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_24 : LevelN true n108_T 7 n108_d7_24 := n108_g7 (decHints n108_P 132 [0xfbd1df00aff9f05b,0x1fb01afcd1df660d,0x1b5b031f0031c6d0,0x303031f0f9f05b0b,0x560df0af5e0110fd,0xb05b01af5b0ed1df,0xf36f1e05b36f05b5,0xe1df4e01af00e1d,0x1df5b02e1df1e1df,0x1e9fcc1df4e1df3e,0xdf0d670df05e1df0,0xcd4e1df1c8fcd3e1,0x1df46e1df0130d8f,0x81df01a580df06fc,0x1df8e1df7e1dfeb4,0xf060d1df47e1df6e,0xf9e1df98f01a280d,0xceb9e1df131fae1d,0x570dff9f61d1df4d,0x1dfebae1df581dfa,0x1be1df1e8f18e]) (by decide +kernel)
def n108_d7_25 := Packed.states xRoots6 wBank 10 32 [0x1010cf02803044df,0x5e078060f9d60182,0xf00ceb00c632,0x61f15e0501e019de,0xc153ac4400caf00,0x6f8140182a778000,0x3010cf0280000c,0x4000019f65f0f600,0x3e3ac000c0033ac3,0x10000067d800018,0x30b4db0280000cdb,0x3603000019d60000,0xc0436c10000033,0x658000180875800,0x3d0200caf0000301,0x759803d806020746,0x414010eb01803050,0x517c04006021de01,0x5287f00c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_25 : LevelN true n108_T 7 n108_d7_25 := n108_g7 (decHints n108_P 204 [0x3f8fbe1dfce1df8c,0xb81df3de1dfa81df,0xe1df8cee1dfde1df,0xdf2afc81dfee1dff,0x1df3af09f62af1f1,0xf3afee1df8c3af1f,0x6665e1df19f63f1d,0xf64f1df66db63663,0xdf7f1df6f1df5f1d,0xdf29f69f1dfeb8f1,0x2afaf1df7f1dfde1,0xdf20fbf1df091df6,0x35fad2cc4ccebcf1,0xafcc6ccabccebeb,0xcc1eb1ccc8ccfdcc,0x1dfccccadaddf1df,0xebbf1dfaf1dfebef,0xa002dfebff1dfeb,0xadad882f0db23beb,0x62d1df4dceb39f16,0x291df102dfafd1af,0xdf302df202dfdceb,0x2f04f1df3d1dfdc1,0xfcf1dfdc391df4d8,0x402dfebeb49f1625,0xf25fdcdc25f4afdc,0x6dc21fdc25fb3f62,0x1df25f2edc65f1df,0x25f9f1df59f06f23,0x602df4c069fdc10,0x1702df802df702df,0x89f1dc802dfeb79f,0xdf64902dfcf1df1d,0xbed1df1a760dfcd1,0xdf1dfac0530421ee,0x8c]) (by decide +kernel)
def n108_d7_26 := Packed.states xRoots6 wBank 10 32 [0x7268032ec0d00cbf,0x61097e0500c0199,0xc2d33c03084af0,0x6a58fe018b45780c,0xcbf1dc7f138032e,0x195e3b808578460,0xbf08c03010ef40c,0x126da983f81810,0x322ec1b090bb0300,0x443f8360f13e060,0x7030282fc0c134bb,0x1c6d84807176a68f,0x37c1e0389f030000,0x6078a84f81406022,0x10bb5e07f0545427,0x4cc1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_26 : LevelN true n108_T 7 n108_d7_26 := n108_g7 (decHints n108_P 157 [0x624a02dfef1dfab,0xfc0f8c8c018630df,0xf0e8cab8cebeba1,0xc0fc0f8ceb8c1ebc,0xeba02df0e8cd30df,0xceb8cebebb02df8c,0xeb3d1c8cff1df3d1,0xab3da2f84f3d3d8c,0xf3d1eb84f82f0e3d,0xeb3f1dfce1dfeb84,0xc0fc0f10eeb002df,0x2df030b02dfa91df,0xa630df064d1df410,0x302df202df199f01,0xc402df1c91df8ceb,0xd02dfbb4afc02df8,0x50df5afd02df5af1,0xdf00f5b0f02df04,0xdf5b010bb600b54,0xdf106001bb300b54,0xf30212df112df012,0xf012df03c0312d,0xf312dfbb112df46f,0x46fbb212df05b646,0x42512dfd30df]) (by decide +kernel)
def n108_d7_27 := Packed.states xRoots6 wBank 10 32 [0x3124242ec2499cbb,0x503d8b23daf01217,0x28242ec08090bb9,0x61205c5d82012176,0x60003ec0a0300037,0x60007d9c83d8181,0x36c00148bb020,0x58180005a6d81406,0x10db0400c000d,0x29e3d83c00136060,0x70781426c14148bb,0x7e040a84f8100f13,0x2f852010bf018522,0x25e8180697e06094,0x68bb031042f40c03,0x140600c6f8184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_27 : LevelN true n108_T 7 n108_d7_27 := n108_g7 (decHints n108_P 163 [0xf712df612df00b3c,0x46f00bcda9f812d,0xa12df0912df1e,0xacb12df360df4c4c,0x912df00fc12df00f,0x3c5b0a12dfd12df0,0x22dff12dfe12df0,0x6db66f02df3636bb,0xdf0b1010fbb122df,0xcccbbbba0f10f222,0x22dfbb322dfcc1cc,0xb6cc912dfccbbbb4,0xb6afcc522dfbbcca,0xa12dfdcdb0a0bb1b,0x10822dfcd1c1fbb6,0xdf21f222df122df0,0x2df0330110bcde91,0xa22df1e4c0c1f092,0xdf4c4c1e000f04c0,0x2dfbbbb6b12df222,0x12df512df3d1c1b2,0x1fa50df7af322dfc,0x3d3d512dfbb3d1cb,0xbbbb422dfbbe12df,0x6b1bb3dbb8af3dab,0xab8af1060]) (by decide +kernel)
def n108_d7_28 := Packed.states xRoots6 wBank 10 32 [0x70281e27c0c084bf,0x1827177348fea70f,0x2ec2a1fc100789f0,0x41713e508fe06082,0x7ca61fc0c08cbf07,0x4f83d3593f3503c4,0x9b0785926c22078,0x713e5303c4f83d36,0x12dd79354be0a81,0x2f45f4dc00977368,0x1414eb174012f57b,0x7e5982a009d60780,0x4be388012fa6f1,0x4be17c311c45f2f8,0x62014bd18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_28 : LevelN true n108_T 7 n108_d7_28 := n108_g7 (decHints n108_P 95 [0x22df260dfab522df,0x912dfbb7afbbacb,0xf1060106af30ac5b,0xb600c1f305b0a12d,0x822df05b0bb3010b,0x5b5b00922df3042,0xf0b540dfe22df5b0,0xf1e046f00bcd0a1d,0xf4c4c0009af0f22d,0xe22dfac232df132d,0x9af5b0f22dfbb7af,0xf3332df2332df5b0,0xdf4261df20b94f94,0xb2261]) (by decide +kernel)
def n108_d7_29 := Packed.states xRoots6 wBank 10 32 [0x5188142ec62000bb,0x86e7d8680097,0xdcef018010dcef0,0x25f83a0097a02002,0x489f0a8012bca700,0x67800008e46da0c3,0x9f29c7f018011c8,0x713e000e44d83639,0x133d50004bb1c82,0x176218025ea0c020,0x12bce7004bf9c001,0x106d8d26413e3400,0x1801320cf000013,0x99e050d2009be,0x447f1a40e27c6901,0x80d24f8143493f3,0x41c012bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_29 : LevelN true n108_T 7 n108_d7_29 := n108_g7 (decHints n108_P 85 [0x2df56faaf3421042,0x66f20fabb5faaf73,0x32df2cab932df56f,0xafa32df366f1dab7,0x32df3d32dfc32dfb,0x2df10caf0bf32dfe,0xfbaff32dfc32dfa3,0xf076fdaf420bd32d,0xc1f00daf3331f086,0xf542dfab100442df,0xf742df3542df642d,0xf3a42df942df842d,0x942df742df0cafea,0xba42df842dfeafab,0x2dfabc42df642dfa,0x442df76fd4]) (by decide +kernel)
def n108_d7_30 := Packed.states xRoots6 wBank 10 32 [0x3140012bc79004af,0x28009d60000a009d,0x3e40a014013bc050,0x20a0027c80002802,0x4bf02805004fd01,0x67800048026d8400,0x432004bb01809004,0x2802578360200267,0x28004bf134012ec2,0x1c678000081c6d8,0x702811004df01801,0x3e009d6088080099,0x2bc0f054013ac0f0,0x2578920095f39002,0x4eb18c012bc3000,0x501e009de0001e0,0x4013b471054013b4,0x95e1f002578ba0a,0x1100]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_30 : LevelN true n108_T 7 n108_d7_30 := n108_g7 (decHints n108_P 76 [0xdf96f240df140df,0xdff42dfcdf42df98,0x152df96f4ca6f770,0xdfd5fcda6f252df,0xffaf452df4cfaf77,0xbf101bf0bfab552d,0xb1bf350dff32df0,0xdf852dfab10b30df,0x86f852df952dfbe1,0xf01b52dfa52dfab1,0xabb52dfeafaba52d,0x2dfc52df96f952df,0xb94f420df6e1dfd5,0xbff52df0b3e52df0,0x62df262df3bf3bf2,0x4f262df462df2bf3,0x662dfa4f69]) (by decide +kernel)
def n108_d7_31 := Packed.states xRoots6 wBank 10 32 [0x5004ef00015004eb,0x1e05000009be0502,0x13ec00010013,0x2758001800275870,0x2000004fb0003e00,0x9b605000009b60,0x406000013ac000b4,0x20026d820000026d,0x4b00004004eb0000,0x2040095e00008009,0x40043a33d01004af,0x27580c0a0027580,0x2006004ef050040,0x25417e04008009de,0x4be9cc7f2a07f00,0x97a068025f8940,0x12ed04004bd034,0x99e0500c009be4d,0xa0180]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_31 : LevelN true n108_T 7 n108_d7_31 := n108_g7 (decHints n108_P 171 [0x62df662df4bfa4f3,0x62df2bf962df4bf8,0xdfb62dfa62df4bf2,0xfabe62dfd62dfc62,0x72dfd62df3bff62d,0x2dfaaf172dfa4f60,0x72dfbbccebccab27,0xbabb2fe7f1ab5bf3,0x572dffafa6fcccca,0x72dfabab672dfab,0xab772dfabab172df,0x1021fababa0872df,0xf74f1021fab742df,0x272dfdc972dfa32d,0x6dcdc11abab1107f,0x72dfa72df66f07f6,0xf91f07f07fc72dfb,0x2df1a1df07f07fc2,0x1f1ab21fab107ff6,0x272df732dfab56f2,0xf372dfe72dfd72df,0x72df1eab5bf5f72d,0x2dfc52df252df3de,0xfabbb3d6b082df57,0x82dfd2f950dfc42d,0x2dfc52dfab282df1,0xdfab962df862df36,0xdfab382dfabab672,0x382df8cbbabab482,0xbb682dfeb8c6bfab,0xbabe2ff7fabf72df,0xdfab082df96f7bfa,0xb882df2bfabab482,0xab982dfaba]) (by decide +kernel)
def n108_d7_32 := Packed.states xRoots6 wBank 10 32 [0x7084012bc21004bf,0xc0099e0305a0099,0x2bc060100133c100,0x2579420315e50802,0x4ef168012bc2200,0x5d89c009768400c0,0x4ed08c012fc41004,0x6808009da2280800,0x4004ef40c012bc1,0xa7dce802976118,0x127c790389f28000,0x765e800029b6050f,0x36d52014bf9d4052,0x60d8a04f8002800a,0x6c20014bf0005026,0x1900a5d8000480a6,0x28014bf134052ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_32 : LevelN true n108_T 7 n108_d7_32 := n108_g7 (decHints n108_P 92 [0x72df552df3dd72df,0xd42dfabeb3d16bf7,0xf6bfabb82dfa82df,0xdfd52dfabc3f720d,0xdf0eab872dfaba62,0x2dfc82dfbafab842,0x82df1bb0b682dfd8,0xf82df882df0b7bfe,0x2dfab972dfab10ab,0xfb72dfbafa72dfc8,0x6dc72df092dfc82d,0x41f96f8cbb23f1c,0xdf1b6f1c1c9a1df,0x23fb6faa1dfdc65,0xdc3a1df650df111b,0xfb4f110fd33f42df,0xa1df0116fb4f312d,0xc4fa8f1c5]) (by decide +kernel)
def n108_d7_33 := Packed.states xRoots6 wBank 10 32 [0x1014df00005038db,0x7605000029be0502,0x53ec38000053,0x26d8140000a6d810,0x4000014db000050b,0x297e0000a021b60,0x44a014be1607f160,0x7934029760680a5f,0x3f138052ec05084b,0xbe8126d846029,0x1304be000095f8db,0x400893e049845f01,0x304be08000024db0,0x61013e101845f040,0x2ec200009f06,0x100744f840001361,0x8080b7080142ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_33 : LevelN true n108_T 7 n108_d7_33 := n108_g7 (decHints n108_P 127 [0x2df6a1df1cc4f5af,0xbf892df792df8c69,0xebccbbcc1cd5f1c8,0xdb92df1c9bf11c1c,0xcccc6d6d1c1cf2f6,0x2df1c1cabffafa6f,0xf202df6d6d1c0ad9,0xe92df102df1cba1d,0x9bf8c3d3dca1dfdc,0xdfd50dff6fd50df,0x452df152df3d3dd5,0xc792df8c51c692df,0x1c1c8c1c1cb92df1,0xfebabf252df41fbb,0xdfe92dfd92df552d,0x2dff92df0a2dff92,0x2dfbbf21a2df400a,0xd8004235b4a2df3a,0x8f0dbbf1a2dfd3f0,0xbfd02df3e1df117,0xbf00770d5a2dfb4f,0x20d0d8a2dfc6f0dc,0x6bcbf24]) (by decide +kernel)
def n108_d7_34 := Packed.states xRoots6 wBank 10 32 [0x60809f5507f54c7f,0x540893e1005c4f80,0xa89f0a800024db0,0x6730f6151cc5d836,0x6c2a0009f0aa762e,0x4f85400136150005,0x7f0a8142ec2a0e8,0x505c4f8540313eab,0x162ec000249636c2,0xaa4f92c0a176001,0x34245f0250927c09,0x1e128124f8640493,0x27c5e0249f094092,0x662800049b6048d6,0x936c00024ab36,0xbc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_34 : LevelN true n108_T 7 n108_d7_34 := n108_g7 (decHints n108_P 94 [0x18a2df550c6f3042,0x2df1bf4e1df9a2df,0xfca2df001ba2dfaa,0x9af30bea2dfda2d,0x2df000e32df780df,0x34f55f1006035bfa,0xaf11f32dfcdda1df,0xdbfc6f0b2df669,0xf0c1f2b2df35bc1f,0xc1f03b2df442dfdb,0x3a2df11ba2df0101,0x6fea2df0b0da2df0,0x540df88f4a2df118,0xb2df4b2df16cf86f,0xdf7b2df66b2df615,0x8b2]) (by decide +kernel)
def n108_d7_35 := Packed.states xRoots6 wBank 10 32 [0x11ccdb17800024d9,0x3600012399b20001,0x936c38000093,0x26d800048d66d8e8,0x7c000249b0200002,0x493e110124fcee3,0x48a0249f4285f428,0x78363193e208124d,0x791fc0f0f0af9e07,0x780a95e1282a57c,0x30c82d26c080c8bb,0x5e0404a578640213,0x1fc1b1f89f0203c2,0x61285a4fafe3fcf4,0x7c1b0749f0942d23,0xd8464]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_35 : LevelN true n108_T 7 n108_d7_35 := n108_g7 (decHints n108_P 100 [0xe061106613666060,0x2df7ab2df9b2df61,0xbf60bb2df366375a,0xc1f00d33110c6fc,0xdf1e1023f9a2df00,0xcb2df03b2df0aa2,0xa11a001313131b,0x1df110eb2dfdb2df,0xd4f1852df7e1dffa,0x4faa11d4f00c2df5,0x1c2dfd4fa11a88fd,0xb2df2c2dfdb2df0a,0x3c2dfe]) (by decide +kernel)
def n108_d7_36 := Packed.states xRoots6 wBank 10 32 [0x423c9417c940109f,0x4a5784b3d95e1280,0x94af0967c2bc220,0x61e4fa57b003fab2,0x3c3c9fcaf9f83c2b,0x57b001e15f400785,0x49f0204d2ec3c5fc,0x416e140004d85008,0x60a09f5687f0202,0xd00013e340224f8,0x627d5b1fc680009b,0x1c4fa120893e3400,0x5707f1540e27cc90,0x781c6d8600713e,0x5747f00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_36 : LevelN true n108_T 7 n108_d7_36 := n108_g7 (decHints n108_P 84 [0x52df8e1df0b1df11,0x3c2df2c2df86f119,0xdfbb64c2df11d4f,0xf142d4f11c2df154,0x1df0ab8faa445c2d,0x6c4fa52df112df9e,0x7c2dfa6c2df11a6a,0xdf17c2df6b6c2dfa,0x2dfae1df8c2df971,0x2b1df360b9c2dfb5,0xc2df1e6031feafdc,0x1ac2df2411ac2df7,0xdf13bc2df9c2df0b,0xf31cc2dfcb2dfcc2,0xdc2d]) (by decide +kernel)
def n108_d7_37 := Packed.states xRoots6 wBank 10 32 [0x540e36c440389f,0x54071b65b8004d80,0x36c001580e36c001,0x1f01c6d8001801c,0x47f02000038db00,0x4a00c4f9580713f4,0x45a0389f0880e27c,0x58206493e051924f,0x7f224142ec89000b,0x19400177418ff410,0x31ee841fcca050bb,0x2a0a176000aa5d9d,0x1542d27c0a1549f1,0x24fd0c0893f428fe,0x449f0442127c0d04,0x1960]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_37 : LevelN true n108_T 7 n108_d7_37 := n108_g7 (decHints n108_P 87 [0x36ec2df461dc2df0,0x6db6fc2df6db6113,0x1d2dfec2df30d2df,0xd2df42d2df6b2dfa,0xc2df4d2dfa570df3,0xc2df17c2df6c2dff,0x15d2df0bb8c2df0,0xf000240100503508,0x10601b06d2dfbc2d,0x3f6d2df037d2df00,0x308d2df8cd30df0,0xf512df8d2df41f50,0x52dfce1df03fc52d,0xf5fd]) (by decide +kernel)
def n108_d7_38 := Packed.states xRoots6 wBank 10 32 [0x74281127ccc0449f,0x3e0899a4f8860893,0x1fc230449f074112,0x20a9762483e5dd0e,0x24002ec0f3949f12,0x4f9d02f8927413e2,0x4bb028492fc49394,0x7976078ba5d80085,0xa0c09f24c7f2600,0xc64dabc3fd103f8,0x3cbb03c732ec00,0x79b63a01e5d87,0x2f8100000f36c0a0,0x43f81e0697e07894,0xa247f24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_38 : LevelN true n108_T 7 n108_d7_38 := n108_g7 (decHints n108_P 93 [0xd2df03076f19d2df,0x5b0bd2df1030033a,0xdf5b05b0f52df5b1,0x5b05b00f52dfc70,0xd2dfcd2df6612df0,0x60294fad2df310b,0x2bf8cdd2df4dd2df,0xf0fd2df003135ebf,0xdfc9f110fd33fd2d,0xb820e2df003bfde1,0x262dfee1dfbd2df5,0xf5b2e2df1fd1e2df,0xe2dfebf362dfcd2d,0x2df462dffe1df531,0x2e]) (by decide +kernel)
def n108_d7_39 := Packed.states xRoots6 wBank 10 32 [0x7028712fc001c4bb,0x2a5f0002e977450f,0x22c7f261812f9810,0x43f93000177460ff,0x7f57c7f60c7f60,0x4fac23f88800136b,0x4bb0404427c0a110,0x58140002a6d8bc0a,0x3e5887f04000054d,0xde0682a5f8940a9,0x76107f1780427c53,0x101c16ec28fe420f,0x6187f3b47f2fc7f0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_39 : LevelN true n108_T 7 n108_d7_39 := n108_g7 (decHints n108_P 101 [0x4e2dfd6f1037b1df,0xf304200423200d6f,0xf2af6e2df3015e2d,0xe2df33006e2df0a4,0xf8e2df7e2df33307,0xdf5e2df662df1f1d,0xd6f31bae2df009e2,0xe2df4bf3afbe2df1,0xf8e2df1be2df331c,0x69ce2df862df9e2d,0x664b2df65f0df1b9,0xb61b6db1b66db61b,0xb2503131b1de2dfd,0x1315ee2df3536]) (by decide +kernel)
def n108_d7_40 := Packed.states xRoots6 wBank 10 32 [0x70002127c000349f,0x3e0003a4f8002193,0x2ec00a34bb08c002,0x5dd1e001760051c,0x6cc50000436c00a4,0x5d80149176005225,0x4bba50002ee93000,0x21b6181565d8ac55,0x33120002ec002ac0,0x176ba8005d890001,0x32ec5e1a8bb00295,0x3605000351b6350d,0x1783e2ec100006a3,0x629800558a600176,0x6c002a4ab000a92e,0x420005d8bc000086,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_40 : LevelN true n108_T 7 n108_d7_40 := n108_g7 (decHints n108_P 130 [0xfebf962dfe12df37,0x3f1df37ce2df1e2d,0x608b6300336a62df,0x185c066106608b8b,0xf2df080fbf42640,0xd2df002f2df1f2df,0x2df0fbf003f2df01,0xf5f2df001010004f,0x7f2df06f2df2f2d,0xdf8f2df8fbf3f2df,0xdfaf2df9f2dfa4f2,0x2df66240cf2dfbf2,0x969df2df60185ccf,0x7b2df66f2dfef2df,0xf2df66db6cf2df66,0xf610db6003df6dbf,0x68b2df6203df103d,0xdf2df6303df0db1e,0x106103df]) (by decide +kernel)
def n108_d7_41 := Packed.states xRoots6 wBank 10 32 [0x3158732ee96000bb,0x398086d8603997,0x25c002ed77000bb0,0x61c0ac5d8014c177,0x2800158db1d0562e,0x43174080002b1b60,0x842ec001bcba000,0x40605d800c297600,0x2d34c080e0003cc3,0x1b60017e5d870000,0x3000ec2e83800004,0x76005325d9260017,0x28000c0db1d0302,0x7697608000181b6,0x436c00a68bb00,0x5d8e800008658e80,0x1822ec0038c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_41 : LevelN true n108_T 7 n108_d7_41 := n108_g7 (decHints n108_P 179 [0x630bf2df05f2df01,0x3df00100100801e,0x3df503df07f2df04,0xb2df403df6969660,0xb803df666703df69,0xdf4644903df6db6d,0x8bfb62dff12df6f1,0xa03df63b1e6ab2df,0xf6c62df022df0808,0x703df96080cfb03d,0xf7f1dfb03dfd03df,0xe805c803df08d62d,0x8860880666060db1,0x37076e62df8f1df0,0x1df0cfa03df903df,0x2003d2df0f62df9f,0x6d03df000e03df0,0x40013df010f03df1,0x72dfaf1dff03df2,0xdf4213df8fd113df,0x13df6313dfafde03,0x16601513df660184,0x6513df061100603,0x613df1060ab1df6,0x10]) (by decide +kernel)
def n108_d7_42 := Packed.states xRoots6 wBank 10 32 [0x31ac3e2ed83000bb,0x1f1b6050001f1b,0x594bb001862ec100,0x65800358086d800,0x6c000d0bb0006b01,0x8010001b6001325,0x36c080000436c,0x5810000fc6da1804,0x1b0000d26c001f89,0x136001964d800109,0x52ec22000bb33000,0x64d800021360012,0x3349b000b826c001,0xe9760008a5d800,0x1c0436c23000bb00,0x6d800c40086d800c,0x1d010db00045010,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_42 : LevelN true n108_T 7 n108_d7_42 := n108_g7 (decHints n108_P 235 [0x613df0013df08042,0xf172dfbf1df713df,0xa13df101062cf31c,0x6a13df6606313df,0x1b13dfaaf015c06,0xdfcf1df01fd0182f,0x4d82f74fb13df272,0xfd033c13df01afd0,0xd7711e3f0d00a0,0x3df5bfe13dfd13df,0x2dfef1df0d0d66f1,0x72df572df422df32,0xf5bf1cf113dfabf6,0x77223df123df023d,0xdf4d4df3f4d110fd,0x2df522df002dfff1,0x4d66d92df872df77,0xa323df11aa6a004d,0xa00adba423dfaa00,0x101bb600011aaa6a,0x4d110fd3331f0010,0x523df66110021fdc,0x631df660c1fcb1df,0x3df6742dfdcdb1df,0xaf2df46336db1162,0x6aacb1df2cf6db66,0x1eb1dfa82fa60a11,0x85c0420001061c10,0x2df0c1df723df31f,0x1dc0823df001dca7,0xb72df1c1df]) (by decide +kernel)
def n108_d7_43 := Packed.states xRoots6 wBank 10 32 [0x30000436c000749b,0x7f4d8fe118004d84,0x1fe9e1fe9d1fe9c1,0x60e8744fd403fd3e,0x6c34050bb08c3a27,0x5d8440a1764c8285,0xbb114142ec14254,0x2176118285d83a0a,0xd27cee0209f020c,0x1885dd421a176042,0x73b83427cc41ec34,0x685fa1a2f8688693,0x2e8bb0d0042fc060,0x7013e5d8104f810,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_43 : LevelN true n108_T 7 n108_d7_43 := n108_g7 (decHints n108_P 102 [0xf66923df0042f33f,0xdf0011d9fa23df36,0xfa32dfcd2c1df831,0xfc23dfb23df0723d,0x23df04f4dc72df4a,0xdfd9ff23dfe23dfd,0x2df972df822df302,0x304211fdfd0077e9,0x1f5b01bb30240030,0xf30140f3033dffd3,0xf3233df101bb133d,0x5b6170df042fd031,0xf6000333df070df3,0xdf05b10f60df333d,0xf732df1c56f00e60,0xb13d]) (by decide +kernel)
def n108_d7_44 := Packed.states xRoots6 wBank 10 32 [0x31fea21fc990dcbd,0x1027176040445fd4,0x20412ec102b09f0,0x6861584f8fc1713e,0x22a62eea51fea41f,0x3f3124f811539760,0x47f2140d2fd661fc,0x301a4f81a5b17e42,0x2227c0a0880637c0,0x13e0500c4a9be050,0x127c063a49f0285a,0x425f9d41097e0304,0x1fea81ec7a1fc7a0,0xb40fe031964face]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_44 : LevelN true n108_T 7 n108_d7_44 := n108_g7 (decHints n108_P 121 [0x1433dfbb103064f,0x10130533df0433df,0xfc13df0030533df0,0xd13df633dfbb182d,0xe13df30e72df7af,0xff13df282df41fbb,0xfb0f733df14f930d,0x33df833df930df41,0xafa02df41fa33df9,0x482df382df082df8,0xf933df8cb33dfebf,0xbbbb17f50fabc33d,0x33df8c7bf8cd30df,0xfe33dfd33df0ebb8,0xdfbb7bf10ebbf33d,0xbbbbbb0f143df043,0x2dfb02dfa33df8ca,0xdf8cc33dfb33df88,0x8c043df5243df982,0xf023dfeba82df6bf,0x123dfb82dfeb243d,0x223dfd72df050324,0x3df1323df08243df,0x423df1534]) (by decide +kernel)
def n108_d7_45 := Packed.states xRoots6 wBank 10 32 [0x527ccc0189faa47b,0x5a4d9141693e1105,0x3bcbf420222fc410,0x42d976110084f80c,0x7c225b4bb16c7b08,0x4f8201113e111de5,0x49f019512fc10168,0x193e030464f80c0e,0xa17c063349f0184,0x84fd543fad23fb,0x20109f1040426c8a,0x461713e0e85c4fb1,0x2eeab1fc23114bf0,0x63d83ac59775603a,0x62]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_45 : LevelN true n108_T 7 n108_d7_45 := n108_g7 (decHints n108_P 86 [0x1a0aa10bb433df08,0xf443df2c50fbb0a1,0x3df643df3101543d,0x2df0e82df4c2dfd3,0x82df640dfac1df5d,0xf0e33df005d2df0e,0xbb5b6f33df00743d,0xb743df843df643df,0xf443df1f82df0b1b,0xbc82df8c543dfba,0xf42842df843df26f,0x43df00b943df523d,0x943df0b110b43dfa,0x723dfb43dfa43df,0x36f3c43df5b]) (by decide +kernel)
def n108_d7_46 := Packed.states xRoots6 wBank 10 7 [0x42f8c3010be5ac7f,0x705f0466197c3c00,0x2ad1fd6c1fc231]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l7_46 : LevelN true n108_T 7 n108_d7_46 := n108_g7 (decHints n108_P 11 [0xfc02dfb23dfa23df,0x2d23df4c23df092d,0xf23df5e23df]) (by decide +kernel)
def n108_d7 : List (List Nat) := (((((n108_d7_0 ++ n108_d7_1) ++ (n108_d7_2 ++ (n108_d7_3 ++ n108_d7_4))) ++ ((n108_d7_5 ++ (n108_d7_6 ++ n108_d7_7)) ++ (n108_d7_8 ++ (n108_d7_9 ++ n108_d7_10)))) ++ (((n108_d7_11 ++ (n108_d7_12 ++ n108_d7_13)) ++ (n108_d7_14 ++ (n108_d7_15 ++ n108_d7_16))) ++ ((n108_d7_17 ++ (n108_d7_18 ++ n108_d7_19)) ++ (n108_d7_20 ++ (n108_d7_21 ++ n108_d7_22))))) ++ ((((n108_d7_23 ++ (n108_d7_24 ++ n108_d7_25)) ++ (n108_d7_26 ++ (n108_d7_27 ++ n108_d7_28))) ++ ((n108_d7_29 ++ (n108_d7_30 ++ n108_d7_31)) ++ (n108_d7_32 ++ (n108_d7_33 ++ n108_d7_34)))) ++ (((n108_d7_35 ++ (n108_d7_36 ++ n108_d7_37)) ++ (n108_d7_38 ++ (n108_d7_39 ++ n108_d7_40))) ++ ((n108_d7_41 ++ (n108_d7_42 ++ n108_d7_43)) ++ (n108_d7_44 ++ (n108_d7_45 ++ n108_d7_46))))))
theorem n108_l7 : LevelN true n108_T 7 n108_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n108_l7_0 n108_l7_1) (LevelN_append n108_l7_2 (LevelN_append n108_l7_3 n108_l7_4))) (LevelN_append (LevelN_append n108_l7_5 (LevelN_append n108_l7_6 n108_l7_7)) (LevelN_append n108_l7_8 (LevelN_append n108_l7_9 n108_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n108_l7_11 (LevelN_append n108_l7_12 n108_l7_13)) (LevelN_append n108_l7_14 (LevelN_append n108_l7_15 n108_l7_16))) (LevelN_append (LevelN_append n108_l7_17 (LevelN_append n108_l7_18 n108_l7_19)) (LevelN_append n108_l7_20 (LevelN_append n108_l7_21 n108_l7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n108_l7_23 (LevelN_append n108_l7_24 n108_l7_25)) (LevelN_append n108_l7_26 (LevelN_append n108_l7_27 n108_l7_28))) (LevelN_append (LevelN_append n108_l7_29 (LevelN_append n108_l7_30 n108_l7_31)) (LevelN_append n108_l7_32 (LevelN_append n108_l7_33 n108_l7_34)))) (LevelN_append (LevelN_append (LevelN_append n108_l7_35 (LevelN_append n108_l7_36 n108_l7_37)) (LevelN_append n108_l7_38 (LevelN_append n108_l7_39 n108_l7_40))) (LevelN_append (LevelN_append n108_l7_41 (LevelN_append n108_l7_42 n108_l7_43)) (LevelN_append n108_l7_44 (LevelN_append n108_l7_45 n108_l7_46))))))
def n108_x7 := toC16 n108_d7
set_option maxHeartbeats 0 in
theorem n108_len7 : 1479 = n108_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n108_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1479) (nx := n108_x7) hs n108_cfg n108_l7 n108_len7 rfl
def n108_d8_0 := Packed.states xRoots6 wBank 10 32 [0x63c07f5b87f22c7f,0x7e018265f8580997,0x2fc13004bf030132,0x65f8120997e0980a,0x44bf04c0e2fc1b04,0x997e000265d8260,0x42e2fc1004cbf018,0x602e5f0260217e09,0x2c060bf0b01a2fc2,0x181617e160065f8,0x70b0052fc2c004bf,0x7e160225f8580497,0x1fc811fc361deae1,0xa97e078585f8d8,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_0 : LevelN true n108_T 8 n108_d8_0 := n108_g8 (decHints n108_P 486 [0xf290df4243e2f0f,0x343f33f00c40b7b7,0x102225252d1f3230,0x3307b0c0b4244201,0xb2201102256b6b50,0x12b22b2b02e1f4b0,0x5f0502503302b1,0x21e0f1f02022001b,0xf01f7b244051f02,0x427b2230f27b3e2f,0xdf02f227b0b290df,0x61f22f12f53f23a0,0xf27b247b281f71f2,0xb1032f42f32f4b70,0x2f73f63f27b012b2,0x7b012b2b15f83f25,0xb62fe6ff1f193f22,0x822806604422e6f2,0xf408b8b0e1f2d1f2,0xf1e262f63f224230,0x251f102a3f072f91,0xf2b211f91f92f2b1,0xf035f290f80f2160,0x272f01a2fa1f20b3,0x1b27b2e2447b2a0f,0x3024b2f722b1f7b,0xe2f9d2f24c2f7303,0xf2f6cc3f43b2a0df,0x420bf80dff6fec42,0xcf3f424e3f9d3f42,0xb14f9c24422404f7,0x2445f4cf7d17f4b1,0x3431027fbd2b2b10,0x509500090393040,0x443b00900118b909,0xb3b999b3b23b9b3b,0x2423b443b3b9b3b9,0x99b2f2e424249494,0xf14f04ff6ff2fc2f,0x9924f955f27f444c,0x4f4447f37f94465f,0x1b7b441b27b7b423,0x301bf80df2cb20b4,0x1b01104456b6b503,0xbe0df1b57f85f75f,0xb503300b22cb2442,0x4b0b4401104459b9,0xdffe0df77f67f5cf,0xf0df40241f0df0f0,0x405cf1b55f73002,0x67f75f24f73f0df]) (by decide +kernel)
def n108_d8_1 := Packed.states xRoots6 wBank 10 32 [0x70b0142ec000b0bb,0x7e160085f80c1617,0x2f8a31fcb91fca21,0x25f85e0c97c1a832,0x4bf030192fc0306,0xc97e028325f8320,0x40e2fc1b064bf024,0x325d8220c97e0c,0x10064bf018192fc0,0x320217e0c85c5f8,0x72307f1d87b1d87f,0x305f8341a97e790f,0xd4bf00c352fc350,0x20297e1a8025f818,0xd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_1 : LevelN true n108_T 8 n108_d8_1 := n108_g8 (decHints n108_P 582 [0x445f42b1f2e430f4,0x65f3b448848b668b,0x418b8b4477f485f8,0x34f0df43b4498b11,0x7744222e42449934,0xe0df457f737f3b44,0xf4047f9d2401104f,0x100f0df1b2b5f0d,0xdf34f8d6f0df2b4,0x42224f0df1f0dfbe,0x227bcb40b4b0b42,0x225252227f0df303,0xb4201106cf8f0df2,0xcb7b0b221b242221,0xb1b503301be80df4,0xdf220110225520e6,0x2b0bf0df1b222af0,0xcf0df2b12b1202b2,0xdf0df0502503300,0xf00200ef0df1e01b,0x3b3b4401f7b2ff0d,0x295f7b001df7b222,0xba5f7b21b23b3b44,0x27bf3f22297f27b7,0x8cf7cf21a0dfa7f2,0xf7b27b242e80df0b,0xb2d2f901df9cf254,0x27b1b4b427b2b7f7,0x10cf0df1acf2bb7f,0x1df2c01df7b22b2b,0xcfbcf217fe01dfd0,0xf27b012b2b10dcfc,0xf2822806604422cc,0xe8b20af0df27f0d,0x97f95f442ef0df02,0xecfc7f1e2dcfacf2,0x11b8f0df02411df0,0xc7f511df2b1227b0,0xb21711df2b2611df,0xa11df2fcf811df27,0xdf20b11df0ff0df1,0xbf0df6cfd11dfc11,0x3309209400343ecf,0x118b90905095009,0x42e0909090900990,0x7b43b49b3b424209,0x9090909004404242,0xb370df0008b09090,0x11dfe11df3b9b9b3,0xb0440121df021dff,0xb044004409b3b9b3,0x4242447b9b001df7,0x300c20b2d7f390df,0x9b9b421df321df30,0x24201101e49b59b5,0x6b5033020c0b2444,0x1df4b0b01104456b,0x330441b9b621df52,0xdffb242403224030,0x1df9240b390dfe11,0xc821df43bf90df72,0xf9921df42ff11df3,0x1dfcb2442244a21d,0x21df0c22f4bd7f02,1]) (by decide +kernel)
def n108_d8_2 := Packed.states xRoots6 wBank 10 32 [0x70d4112fc090d4bf,0x761a82a5f81e1a97,0x2fc35050bb000352,0x63f86a0217e0306a,0x407f3d07f3cc7fab,0x5f8760c176b78ff5,0x4bf0303b2fc030ec,0x59761d80a5f87600,0x1b2fc000ecbb03c3,0x25f8184d97e019,0x26cbb26c052fc9b,0x181397e138065f80,0x9c052fc27004bf0,0x6138225f84e0497e,0x9c002e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_2 : LevelN true n108_T 8 n108_d8_2 := n108_g8 (decHints n108_P 566 [0x1df240105b012b2b,0x4c21df005b73fb2,0x24440340d21df003,0x88b8b46e21df648b,0x521df4321df4843b,0xf43b95f4448b118b,0xf21df43b4494b21d,0x1e494343031df493,0x1df4421df4743b72,0x5b43b2444011062,0x231df2b04131df2b,0x4399f21df0105b40,0xb91b52950332e043,0x9000344399011094,0x331df959257b0933,0x1df90929901104b9,0x39992999531df043,0x99731df631df9434,0x37b9090831df04b,0x4301100025959993,0x503304b9931df934,0x9009901100056b6b,0xdf0a31df032b2b39,0x50252b33032b0b31,0xdb048b01b0c31df0,0xd31df00900909909,0x40007b00900900,0xf0003300e31df033,0x77000631df02431d,0x97e90df03299090,0x309909030909008f,0xf033300990041df0,0x1df002007b00531d,0x141df7700041e083,0x330033041df08f0,0xb909080984e8b909,0xb08b8bd31df001e8,0x90933909009778,0x47d90df0324202,0x3022002204030202,0x8b012b8b08b20203,0xb01108b2020803b8,0x43309407704008b8,0xb90df241df724040,0x41df341df426b425,0xf7741df641df18f4,0x424941df4242841d,0xb42c5fb41dfb5f24,0xe41df22b4028f26,0xdf244288848822b4,0xdf28fb5f841df441,0x88487768b68b4e41,0x38f48b118b5c245c]) (by decide +kernel)
def n108_d8_3 := Packed.states xRoots6 wBank 10 32 [0x709c042fc0609cbf,0x7e018165f8040596,0x2fc0b004bf0300b2,0x65f8120597e02816,0x2cb70000b2ec1102,0x597e050165b8100,0x4f51fc0b010bf018,0x78565f1ec3fae03f,0x2b004bf0302b2fc2,0x361597e048565f8,0x30ac112fc2b038bf,0x7e080565f8001597,0x2fc2f068bf0ac042,0x65f85e0197e17830,0xbc012fc0c0b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_3 : LevelN true n108_T 8 n108_d8_3 := n108_g8 (decHints n108_P 460 [0x240b41df18f051df,0xfc5f641df22b402b,0x9b3b55427b9b3b38,0xf151df552449b3b2,0xdf451df351df4448,0x3b6b58f651df2551,0x40df851df723b3b2,0xdf351df951df3b57,0x1dfc51dfb51dfa51,0x51df768f3b23b2d5,0x61df161df061df5f,0xd5f48f523b3b23b2,0x23b6b78f561df74f,0x1df451df5740df3b,0x61df023b0861df76,0x5e5f023b0a61df59,0x6603b23b288c61df,0x8b8b05c23b5c840,0xfa51df551df88848,0x61df761dfd5ff51d,0xf488d61df77893ba,0x6b29b5588f3b88f5,0x26b6b3b46b6b3b3b,0x61df48f071df9b44,0xb4003b405544552d,0x61dfb51df3e42b43,0xfc61df4861df74f1,0x1df1e4f5f494171d,0x23b6b55371df4427,0xc51df471df651df0,0x271df5740df561df,0xdf58f5571df203b0,0xf42422288f78fd51,0x22503301b1b22298,0x2a8f01104cb0b7b5,0xb452250330222442,0xf4b0b2201107bcb0,0x971df022b2b02b8,0x12b50250330a71df,0xf000b71df20002b1,0xb298f1b00200c71d,0x27bd71df7b2443b3,0x1dff71df222e71df,0x1bd8fc8f181df208,0xf1b581df02481df0,0xff8f2b12b71df1e8,0x81df2b981df1b206,0xf0c81dfb81df221a,0xb8f2a8f222012009,0x8b204485c5c80660,0x2e71df4c71df020e,0xf19f1e2c81dfe8f4,0x1b239f19f091df29,0x291df0402429f2b,0x9f92430391df0403,0xf69f459f3bb90df4,0x89f0b390df42fb79,0x91df42429991df3c,0x1df4b99f2442244a,0xcbc9]) (by decide +kernel)
def n108_d8_4 := Packed.states xRoots6 wBank 10 32 [0x71fc8d1fc2f014bf,0x5e0897e178125f9e,0xbc152fc2f03cbf0,0x600176418f6418fe,0x3c062fc2f050bb0b,0x3fae23f85e0217e1,0x44005cbe3e07f238,0x78180b97e0182e5f,0x3f014172fc0105cb,0x17e0d82e5f8120b9,0x72ec1105cbf05c0e,0x2e5f80c0b97e0002,0x5cbf05c2e2fc100,0xda3f8cc3f808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_4 : LevelN true n108_T 8 n108_d8_4 := n108_g8 (decHints n108_P 603 [0x7b420ce91dfa9f42,0x9b4a5f7b44a5f27b,0xb59b9b50330447b,0x90df9b9b01100c22,0xa1dff91df4499f3,0x59b9b50330442442,0x9b9b4401100b220c,0x24b9f1a1df444b0b,0x16f5b03a1df2b40,0x3025b05a1df2b401,0x940034330303024,0x5095000990099092,0x9090900118b3093,0x9b3b094042421e09,0x90044042427b43b4,0x89f79f3b9b9b3b09,0x900440e91dfc91df,0x70df0008b0909090,0x44004409b3b9b3b3,0xe71df443b9497f40,0xf1a1df44f91df1e4,0x1df468b68b48b416,0xf4423b43b848496a,0x9343438b118b7a1d,0x42443b24498a1df4,0xb747b9f440a1df1e,0x49a1df5b00110423,0x7a1df5b02b2b102,0x304b0b1e24242221,0x1100c7b40b522503,0x4222a0f422aa1df0,0xa1df333203e2a0f2,0x47b0b5225ca1df0b,0x1df290df2201100c,0x2b22b0222ea1dfda,0xf000b1dffa1df020,0x52521e030301b1d,0x2b1df2b12b102,0xb3b1df44d71df7b2,0xa9f24b1df2e27b27,0xf2740df5b1df227b,0x42290df0b7b1dfc9,0xb1df28b1df7b27b2,0x1df4b427b2ab1df9,0x7b259fbb1df27bda,0xb0102cb1df0bb1df,0x2d9feb1dfdb1df27,0xdf21c1df0c1df2b1,0x14c1df2b3c1df2c1,0x1b1df15c1df227b2,0x222027c1df06c1df,0x80660ea1df2aa1df,0xf2b1f08b8b044822,0x9f4b1df441e28c1d,0xdf9c1df1e26c1dfd,0x102b1df126f2bac1,0xc1df9c1df7b22b2b,0xdc1df29a1df26f2c,0xac1df27b012b2b10,0xf443b1df7b424244,0xd1df1b1bfc1dfe9,0x259b9b503301d1df,0xdf2d1df01102cb0b,0x9b503304424423d1,0xf4401102cb0b259b,0x6d1df4b0b21f4d1d,0xaff9f7d1df]) (by decide +kernel)
def n108_d8_5 := Packed.states xRoots6 wBank 10 32 [0x2fc1a100bfac47f,0x25f8182017e2003,0x44bf024402fc400,0x201762002a5f880,0x42fc40050bb00,0x5a0ff598ff590fe2,0xbf00c9c2feb51fe,0x297e4e0025f8184e,0x1a2fc00270bb2700,0x65f89e0c17e278,0x7004bf13c0c2fc4f,0x7e7d0fe2780a5f89,0x54bf13c0f2fcfb1,0x12e3d92e3f89e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_5 : LevelN true n108_T 8 n108_d8_5 := n108_g8 (decHints n108_P 561 [0x3050950090903043,0x9009040118b93,0xdf4d1dfe9f041af,0xfc1df40bd1df0759,0xfecbc7490df0321f,0x71df431f9cd1dfd8,0xdf04ed1df2b7cddf,0xf7d680df6d1df0d1,0x1d1df400e1df2b36,0xf201bdd70df7d1df,0x9f42d1df4447870d,0x8840e5c488b668bf,0x4448b8b411148b24,0xf43b449436f4b1df,0xd1df1e4943931e1d,0x774440f3b470af43,0xf091df2444011024,0x2b42b441e1df8d3c,0xb41b53b450332e04,0x2b442b442b112b44,0xb52e1df043334000,0x112b4b43e1df4543,0x4443b440043b442b,0x4b444e1df42b42b,0x54544343035e1df4,0xb442b2b112b1e03b,0xb503304b46e1df42,0x1e42b112b0056b6,0x3ba90df092440400,0x4004401090404001,0x8b338b40408b8b04,0xbaa00e8b40408048,0xe1df1010110101e8,0xdf110308e1df1107,0xdfae1df624309e1,0x1df110bbe1df1a79,0xee1df1bfbde1dfce,0xaf61f1df2affe1df,0x114f1df13f1df3c3,0xdf6f1df115f1df0b,0xfcb9f1df8f1df7f1,0x1df111bbf1dfaf1d,0x42b22b20cdf1dfcf,0xf0b59b9b50330114,0x2b2b14b5f1dfef1d,0x17f1dffe1df9b9b1,0xb503301122b2b21e,0xb2b11b0b4b1b59b9,0x8f1df2af9b9b4412,0xff1df110249b2e1,0x102df110002df13,0x6600668b2b32b33,0xb360605065110660,0xe18b6060a06032b2,0xb4a8b68b8b424201,0xba06601e8b4242a3,0xf1df3afde1dfa9b9,0x60a0601e1df1df9,0x9ba9ba318b8b38b6,0x1e19b2e1]) (by decide +kernel)
def n108_d8_6 := Packed.states xRoots6 wBank 10 32 [0x6068bf3e47f5cc7f,0x480d17e0d0305dd6,0x68bf6307f1907f1,0x5fa0a3f8f63f8f6,0x7c6a1fcfc1fc1a3f,0x117e038345f9103,0x1a2fc03068bf068,0x500a5f8340097e06,0x1a038bf06c1a2fc1,0xd176078345d8,0x70281a2fc08068bf,0x7e0d05c5f8200d17,0x1fcc6060bfadc182,0x1fe3f98c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_6 : LevelN true n108_T 8 n108_d8_6 := n108_g8 (decHints n108_P 551 [0xb202df0b442b22b2,0x113030af1df1b1b4,0x1119b11b9b6b56b5,0x1df22b2b21112b2b,0x50330302df0b4b5f,0xf4412b2b11159b9b,0x19b9b11bf1dfee1d,0x402df02e32001,0x2000602df04af332,0x222725004af702df,0xf74af77b802df424,0xdf3030005353902d,0x2df007b02df7a02,0x2df5af6b7d02df7c,0x70204001106bf0,0x1106b0012df6b70,0xc00602df007007,0xdf602df3c424230,0xdf00c30b3112dfa7,0x34b312df03c0212,0x2df55af53c46f3c3,0xfb0204001100051,0x1103c050612df50,0x2000303c00cb00cb,0x6b5033030c0b3244,0xf004b0b01100056b,0x602b22b00c712d,0x5500912df812df05,0xb005b004b0a12df0,0x300311322b2b0005,0x2df050b12df50330,0x5b07e1df001b0c1,0xe12df005b0d12df0,0xf20022df0f12df00,0x902df0353307122d,0xa70df30302222df5,0x322df7590df030b,0x522df0300c422df,0xc6af4b112df03033,0x1822dfc1f305b303,0x922dfd12df103033,0xa02df004b003320,0xa22df1e0212df0,0x24000336af422df0,0xb02df80011100330,0x1100712df046f080,0xf1e0b22dfe12df00,0xdf08af337af0922d,0xf05af05c02df0e22,0x5d02df9af230f22d,0xaf132df110f12df1,0x32df110022df1308,0x1332df130e22df2,0x2703050030020003,0x30003535794f4242,0x2df56f6b007aaf30,0x2007b40001106b73,0x106b04b6b7000702,1]) (by decide +kernel)
def n108_d8_7 := Packed.states xRoots6 wBank 10 32 [0x51fcfd060bf5d87f,0x7e438fe438305f9f,0x1c182fca41fc561,0x6018305f8300117e,0x7c18004bf030182f,0x5f8360c17e028305,0x4bb0601f2ec18038,0x417e000305d8300a,0x182fc0a060bf0201,0x245f0301717e080,0x601c1c2f8121f807,0x65f80e0116e0e0f,0x1cbf01c032f4070,0x60297e038025f818,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_7 : LevelN true n108_T 8 n108_d8_7 := n108_g8 (decHints n108_P 621 [0x56b6b5003c02040,0x6f1b0c00c00110fb,0x42030fb2e00c00c6,0x30003cb30b4b0b42,0xdf556f5cb932df30,0x402dfcb0112e0a32,0x1df424200baf0300,0xb402df3cb30bfbe3,0x1b33fb01bb70dff,0x1111b00056b6b54b,0xd32dffbc32df01b,0xb000fbe32df1b0fb,0x50f32df5006022b2,0xf05b05b0001b04b0,0x6f0daf0005b05bca,0x31315b02b22b007,0xdf50330300086f5b,0x1b0542df050442,0x642df0005b05b,0xdf23035594f742df,0xdfcd1bcb30730842,0x42df7490df032942,0x3030b70df0beaf0a,0xb66f30fbc42df030,0x31b4b3030d42df0,0x2df96f30313086f1,0x505a6f1caf035bf4,0x3b00073370007050,0x1e0d32df05005330,0xdf152df00020004b,0x1b0003300330252,0x332040d42dfeaf0,0x2df080aaf8001110,0xf0011100e32df093,0xa6f00faf0020642d,0xbf330552df0452df,0x852df056f001bf00,0xf2952df1101daf03,0x110176f300bfa52d,0xc52df1301bfb52df,0x27b9b2742df10301,0xdfe52df222d52df2,0xd52df222bf1e2f52,0xdf362df2262df3bf,0xbf662df44fa4f462,0xafe2962df862df4,0xdfb62dfa62df23bf,0x2dfe62dfd62dfc62,0xf6e2172df072dff6,0xf4e2372df3e2272d,0x72df672df572df5b,0xe3b872df3b9b2227,0xb72dfa72df972df0,0x72dfd72df9c72df9,0xf9bf72df872df9be,0xdf282df182df082d,0x4482df44382df270,0xb43b43b49494247b,0xdf99122df1e47b47,0xdf6bf3b9b9b3b842,0x982df882df7bf682,0x82df9293ba82df44,0x44d82df99c82df9b,0x3b9b3b9b3be82df9,0x92df44f82df3b44,0xfd52df223fbc31e5,0xb6f41f55872df23b,0xbfa62df29bc4fb4f,0x92df7c5bc692df76,0xdf0ed0f41f892df7,0xf5d0fd0f972dfe52,0x9cd0f7cd0f556cd0,0x92df9bf8bfd0fd0f,0x6cd92df41f6cabfb,0xf92dfe92df0bcd0e,0xa2df9c682dfb62df,0x50b50bbc1a2df570,0x23f56c3a2dfbbf6b,0xb55bc7bfc62df6b,0xb6f882dfd62df56b,0x4b1bd0f]) (by decide +kernel)
def n108_d8_8 := Packed.states xRoots6 wBank 10 32 [0x701c092fc07014bd,0x7e0381c5f8360397,0x1fc0723cbf01c112,0x60797e039fe5f91e,0x1c002fc07054bf01,0x38745f80e001760,0x40801cb701c142ec,0x798e0397e038ea5f,0x5c2fc4b1fc0712cb,0x1fc0397e2e0fe038,0x701caa2fc07294bf,0xe5f80c0397e550f,0x10bf01c2e2fc100,0x20117e013185f80e,0x6347f63]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_8 : LevelN true n108_T 8 n108_d8_8 := n108_g8 (decHints n108_P 511 [0x554b0b559c4a2df5,0xfa72dff52df6cd0f,0xcc6fb6f9ccbf5a2d,0xb9a2df0b8a2df0e9,0xdfa982dfe62df4b4,0x57ba2df4f62dfaa2,0xf05151da2dfca2df,0xd0b2df7fa2dfea2d,0x52b2dfdbf4072df7,0x10a82df172df5015,0x3530240073b72df2,0x3b2df0307300075,0x729b00700701101b,0x2df270c72df2394f,0x2df6bbc05bc8bfb8,0x6b2df5b2df1b304b,0xb2df08b2df07b2df,0xf870df9bfc82df29,0x60605bb2df92ab2d,0x272df2bf21073030,0xf88d82dfd72df424,0xf5a2dfb92df888b4,0x608cb2dfdbfaa2d,0xc888db2dfb4f8776,0xdf0d4f5ceb2df0b5,0xc2df0111c2df10c2,0x425b15b183c2df2,0x2df4242228773731,0xf777c4f77e82dfe7,0xf74c2dfc4f7cbfab,0x11040f5c2df4c40,0x72df2372df262df2,0x6c2dfc6fd92df55f,0x2df8c2df23f7c2df,0x9c2df6bbc4c2dfdb,0xf556b23f6b6bbc6b,0xa2df56c082df362d,0x62df6bbc4bbc5bc8,0xac2df9c9b2182df4,0xc2df6b0bbc1a2df7,0xf6b23f56c5cc2dfb,0xc2df9a2df282dfa4,0x5554bcb2442dd0b9,0xb57c7c503300b0b,0xdf0e4b0b0b01100b,0x2dfeb2dfab2df5b2,0xec2dfdc2df0e7c5c,0xdf1d4f382df662df,0xdf51512b22b00fc2,0xc2df0030300da2,0xd2df007d057d50,0xb244bf1d2df0001b,0xdfca2df72d2dfbd9,0x2df73d2dfbc01fc2,0xf11c2df4862df04d,0xdf12b2dfa29b5d2d,0x5d2df0482df962,0xbd00330a02200e2b,0x2df5bf1e06b04b6b,0x9d9d5bc9de92dff8,0xc2df1b6b6d2dfbc0,0xdf7d2df4572df10d,0xdf79d2df2c2df8d2,0xcd2df7bd2df11ad2,0x2dfdd2df6bbc15bc,0xd2dfebf11d2df467,0x2df1e2df00e2df0f,0xc2dff92df092df77,0x2df73ec2df3cf8d3,0x5357002407030790,0x2e2df0307300703,0x70701101b]) (by decide +kernel)
def n108_d8_9 := Packed.states xRoots6 wBank 10 32 [0x72fc161fc16008bf,0x1e0117e1b8fe0106,0x2fc461fc02118bf3,0x45f8042397e3e004,0xc022fc671fc6700,0x60045f8060117a0,0x405008bf008012fc,0x78120117e028045e,0x3f0080e2fc1b008b,0x17e078045f822011,0x22ec00008bf00815,0x45d8041d17e0000,0x8bf018022fc140,0x40217e0105c5f820,0x15c7e00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_9 : LevelN true n108_T 8 n108_d8_9 := n108_g8 (decHints n108_P 691 [0xdf4e2df6bd6fbcbc,0x2df7e2df6e2df5e2,0xae2df79e2df9c58e,0xcde2dfce2dfbe2df,0x4fecbc4242151dfe,0x5ec5fbfee2df64f6,0x2df0f2dffbf0c50b,0x2df03f2df2f2df1f,0x36f2df3035f2df4f,0xf9f2df8f2df7f2df,0xec4b50b5ececaf2d,0xf2dfbf2dfd6f7cec,0xff2dfef2dfdf2dfc,0x3df1103df0003df,0x3df6c6b011303df2,0xdf2442ddd6f23f40,0x7c603df03306c503,0x3f48f7c0110ecd6f,0xf803df703dfed7c2,0xecb03dfa03df903d,0x3df0cfed9c5dd6b,0x3dff03dfa1e03dfd,0x3df0113df4e2df01,0x13df413df313df21,0x7d00330a022b2b05,0x13df006b0613df6b,0x2df2cf0001cf0007,0xdfa13df01113df5e,0xdfd13df7c13dfb13,0xff13df77d29b0e13,0xf16e2df123df023d,0xdf423df323df223d,0xf07e2df1623df523,0xdf823df723df223d,0x152b22b0923dfd03,0xd5003030a23df015,0x1b0b23df00bd05b,0x64f57c56b0c23df0,0xdd23df729bebeb0b,0xd41ff23dfe23df5d,0x233df133df033dfe,0xf533df433df333df,0x6c41f5ed56c5633d,0x13dfeded64f8e2df,0x723df323dfa13df2,0x5eded351df6ceded,0x3df1eed9ced56ced,0x33df933df833df73,0xc6c6cc33dfb33dfa,0x3df2ce33dfd33df2,0xf9cbbbb6b043dff3,0xf343df243df7143d,0xc6b557c543df443d,0xab4bee2df5403df6,0x43df743df643dfab,0x43df943df1c1cec8,0xc43dfb43dfedb6fa,0xcf43dfe43dfd43df,0xdffbf9cb6f053dfe,0x3dfb13df313df703,0xf2c6ced55823df42,0x1df9c253df2c153d,0x53df453df353df45,0x53df2c9c9c653df5,0xf2df5150853df2c7,0xdf953df5f03df010,0x3dfa53dfb43df033,0xfbd1713df1f2dfb5,0xf7c53dfc43df133d,0xdff53dfe53dfd53d,0x3df163df70551063,0xdf12f2df263df502,0x3dfd43df233dfa23,0xf103f2dfa463df36,0xdf333df563df943d,0xd763df6b663dfe43,0xdf863df733df300d,0xf0b63df0a63df963,0xdfe63dfd63dfc63d,0x73df833df03f63,0xdf107f2df0330066,0x3df863df353df933,0x442173df7073dfa6,0x2df5c8b4f0660882,0xc0cf803df8f2dfae,0x523df11cf0413df5,0xf88b4f8551df8011,0xdf243dfa33df433d,0x3df453dff43df643,0x73df273df363dfa5,0xf573df473df88773,0x85b15b1773df673d,0x33df109f2df873df,0x23773973df553dfb,0xf2df40f7c4f77244,0x787011040f903dfa,0x53dfc33df77c4f72,0x3df6bb73dfa73df6,0x73dfe73dfd73dfc7,0xdfbf2df0d03dfddf,0xd1623df0513dfa03,0x943df083df651df9,0x43dfd33df2c533df,0x3df463dfb53df2c7,0x73df473df183df86,0x83df8d283df9d9da,0x23df1cf2df283df3,0x3df583df11483dfc,0x83df683df753dfe3,0x83df7883df573df7,0xdf7dd1983df6b8d3,0x2c12cfdf2df9da83,0xdfc83df0b83df02c,0x3dff83dfe83dfd83,0xdfef2df9d283df09,0xd0923df1d13dfb03,0xdff33df633df58f8,0x3df853df843df043,0x73df173df663dfd5,0xb73df973df773df6,0x222df7b447b283df,0xb3b9b9b3b942df99,0xdf44193df4b4b0b0,0x47b43b43b4949293,0xdf91b99b93b2e47b,0x3df944493df99393,0x3b443b1b3b9b3b59,0x693df441b]) (by decide +kernel)
def n108_d8_10 := Packed.states xRoots6 wBank 10 32 [0x30c47f0047f0e47e,0x7e328be028fe188f,0x24032fc2917c291,0x60181c5f8360197e,0x3c0307cbf00c112f,0x578060a97e078065,0x4bb000032fc03054,0x2176018745f80001,0x32fc0800cbf00c1,0x6578061697e050,0x3010bf040032fc06,0x180497e018085780,0x300e2fc1b030bf0,0x603e5f8180897e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_10 : LevelN true n108_T 8 n108_d8_10 := n108_g8 (decHints n108_P 895 [0x3df4b4b0b0b0afe2,0x93df993df893df79,0xdf1b9e2b93df6e2a,0xb2442d93df1bc93,0xb0b57c7c503300b,0xcbcb4b4b0b0b0110,0xa3dfe4fabcbe93df,0xdf500fb33020400,0xfb00110fb33050a6,0xfb0fb00fbfb00fb,0xdf01a3df2e0fb0fb,0x3df03a3df0fb02a3,0x3df01b0fb087f04a,0xe2f02f6a3df0005a,0x241df87f721dfa7f,0x1df49f1b87f851df,0x660dfae1df01b5b,0x87fd23df692df87f,0xdf7a3df04b4b0b0b,0x1b87f9a3df1b08a3,0xba3df0087faa3df0,0x503300b0b244201b,0xc9c01100b0b56b6b,0xcca3df4b4b0b0b9,0x4a466947cf453f1c,0x2df1e14c9f41ba3b,0xf792dfaa42df6632,0x1e14b4b0b0bae23d,0xe16da3df61badb6a,0x2b07e11baea3dfa3,0x3df00fa3df11022b,0x11050f4f5033035a,0x560dfbe1df0001b,0xdf0001b3df0b3df0,0xb3df03b3df1e02b3,0xf001b5b3df0003f4,0xb3df07b3df06b3d,0xdf009b3df08b3df0,0xf003f0bb3df00ab3,0x8cfc3f12f1b05b3d,0xdf03f05b5b0821df,0x69f1b03f951df341,0x3f05b5b01b7b1df,0xb0b03ff23df892df,0x5b003f05b04b4b0,0xdf1b03fcb3df1b1b,0xf05b0110793df193,0xdfdb3df017d680d,0xdfeb3df033df0b82,0xf7a3df6893df4fb3,0xc3df0b3df1a380d,0xdfebfb1c3df133df,0xb01fa3df10b1b2c3,0xb2deb4c3df3c3dff,0xdf8a3df6993df40,0xdf233df1b3df1a18,0xd1b7c3df6c3df5c3,0xdf05ba93df293dfc,0xc3df333df01bdd70,0x329b7076b9c3df8,0x1bac3df0db5870df,0x333fbcb1bfb08f1b,0xbb70df2e1b33fb1b,0x3df8bffb422df0e1,0xffbbc3df1bfb1b73,0xdc3dffbcc3dfac3d,0x7870df032393df0c,0xe0f0c1be0f0da3df,0x3dfec3dffb1bcd0b,0xf333fbcb0ee0ffc,0x833df9bfeaffb2ee,0x60291d3dffb0d3df,0x933df0185c033006,0xd3dfcc3dfec3df1b,0xb423d3df2d3dffb0,0xd4b93df0b2493df0,0xf0bada51df441dfa,0xb64d3df60b0e93d,0xd0e5c0b0b85a3df0,0x10b0ca3df0b880ba,0x92dfad2b3df00b11,0xbcdcda33df433dfb,0x3df5c3dfeb3df0b0,0xfb7d3df6d3dfad5d,0x9d3dfebad8d3dffb,0xd3dfbd3dfad3dfeb,0xfd3dfed3dfdd3dfc,0x41b0e3df0b0b15b1,0xb33df017470df032,0xe3df4cfb31e3dfeb,0xf4c420b3efb3fb32,0x4c7cb4c424c2593d,0x4c00c4c774c0e40f,0xdfabf3b3df04c111,0xdf3e3dfeb1e4cc33,0xc56b9a3df729b4e3,0xd92dfcb3dfea3df9,0x5e3df1b8d3dfedcd,0x51df6c2ac4acebeb,0xc6e3dfeb460dfebb,0xfacaa3dfac7acaba,0xdfac1eb1cac56cf4,0xe3dfac6b1eb0b4b3,0x8c3dfebacac6c6c7,0xd3dfdc3dfeb8e3df,0xeeb9d3dfeb2d3df1,0xdfeb8cfbeb9e3df0,0xbe3dfeb1b0eebae3,0x3beba0a6bce3dfeb,0x3df6c6c0153cf072,0x8fc0f1b1bde3dfad,0x1be4f1bc0fc51df1,0xc0f1b111b1b1114e,0xfd33df533dfe92df,0x3dffb3df0e1b140d,0xdfbd3dfee3df1b6c,0xebae3dfeb1b1b3e3,0x6c93df42d1bde3df,0xf5b3df1af4fba3df,0xdfcd3dfe33dffe3d,0x1f3df2d1bebfb0f3,0xbd93df693df2f3df,0x2df33df018d3cf05,0xf1b84f5e3dfdd3df,0xfec3dfcd0b2d3f3d,0x1b1b84f5f3df4f3d,0x51df641df84f2d2d,0xf1e2d0a3df2d84fd,0xdf84f2d1112d2d84,0x3df043df633dff92,0xd3df3d3df9c3df2c,0x4e3df1e3dffd3dfe,0xdf7f3df6f3dfebeb,0x3df108f3df5b0a50,0x40dfbb3caf3df69f,0x11cf3df1bf3df0b5,0xfbbef3dfdf3df3c0,0xf104df6004dfff3d,0x1010140df0b1204d,0x10304df5b0e70df,0xdb030707]) (by decide +kernel)
def n108_d8_11 := Packed.states xRoots6 wBank 10 32 [0x7030152fc0c03cbf,0x180017e120f6120f,0x303a2fc0c000bb0,0x6040185f8180a176,0x34bf0280c2fc521f,0x617e0600c5f8181,0x42fc0c0b8bf040,0x20be0f0be0f0fe06,0x79004bf004d52fc5,0x2f60097e00af45fa,0x72cc012fc01414bf,0x443f8c40097e598f,0x4722fc010dcbf1,0x20c0097e390fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_11 : LevelN true n108_T 8 n108_d8_11 := n108_g8 (decHints n108_P 693 [0xdf0b404df0cb30cb,0x4df0cb303030a70,0x33c303c3c002405,0x4df5004b0b03c3c0,0x3c00110303c35060,0xf61f1e03c03c03c0,0x704df0921df54fd3,0x8f741df13f0804df,0xdf991df081df13f6,0xdf1f1df0cd1df8b1,0x13f03c904df00360,0xe0b13f143df0a2df,0x4df9f3df00e4b0,0x12df013f0a04df00,0x4df000b04df03c03,0xdf13fd04df13fc0,0x4df0013fe04df019,0x303060600014dff0,0x41df10f10114df3c,0x10f424210ff51df8,0x3df0b0bcdcd243df,0xdf104df8f3df0bca,0x6b04df0b010f214,0x14df3c3c314df0b6,0x4df0b80b810f10f4,0x714dfbb614dfbb51,0x14df814df0be93df,0xb0110b1a14df00b9,0x3c310bb305b10b10,0xb3cb14df4c3c33c3,0x4c74c0c1e4c42420,0xf04c4ccbbbc14df7,0xf0b64f0114c1d14d,0xb5dd5414df7d04d,0xbbbf14dfe14df57c,0xb033056b6b52442b,0xfec011057cec50b0,0xf4b0bec1a2df061d,0x4dfecddc14df514d,0xbb161dfec124df02,0xacac224dfbb160df,0x324df304dfbbac1c,0x524dfbbbb424dfbb,0xb114df7ace04dfac,0xb624df0ebb614dfb,0xbbbb724dfacab3cb,0xc1bb924dfac824df,0xa0bb0b1bb1a24dfa,0xdf5b010714df70a0,0xe4fb24df724df024,0x14df6f04df0b2d10,0x1d24dfbb3cc24df8,0xff24df3c011e24df,0x34dfbb6014df034d,0x10234df820df0b11,0xf124df914df5b010,0x1df02b22b0100a3d,0xb0b343df0260df3f,0xfbf3df001cf3df14,0x303b04df000204d,0xd14df1e0a14df003,0xf924df005334df5,0xd24df001e24df10b,0xcfe3f71f000134df,0xfb0f05b5b0a21df9,0x81dfb0f261df941d,0xf031f9b1dfa91df1,0x5b5b00534df434d,0xbb0f443dfbbfb0f,0x4df634df00e4b0e,0x5b05b0b0f05b002,0xb0f834df000734df,0xdf0d80dfb0fe14df,0x4dfa34df00b0f934,0x1df481f04fe1013,0xf4c8fa3b4a466949,0x42df66522df4ab1d,0xb0ba543df3a2dfac,0x6404dfadb6a4b4b0,0xdfaf14dfa6504df,0xb34df70fda1df4c8,0x2c34df7c24b34df2,0xdf4d7fd34dfcb99f,0xf34df3e34df24e34,0xb03044df0cb112df,0xb00240144df0bcbc,0x44df500cb03cb30c,0xb0cb011030cb3502,0xf5603df7cd0f000c,0x2544df2444df344d,0x3df7c7b644df424,0x744dfd0f56b56b4,0xf7c944df844df303,0x1054b0b57cbc603d,0xbabee2dfa44df501,0xfb44df7c603dfeda,0xfe44df1d44dfc44d,0xf0154df054dff44d,0x22b2b0354df254d,0x454df50330fa3df,0x554df00e24df05,0xdf754df000654df0,0xdfabcb854df01154,0x4be4f954]) (by decide +kernel)
def n108_d8_12 := Packed.states xRoots6 wBank 10 32 [0x71a4012fc01320bf,0x25780a0097e348f,0x4bf014012f4050,0x20717e0d8025f812,0x7c012fc11004bf00,0x78025781e0097e0,0x415004af054012fc,0x780000976000025f,0x3f050012ec010e8b,0x17e050025f810009,0x12bc06004bf0b401,0x5c5f8200097e0300,0x4af010012fc010,0x297f5c00a5f808,0x1071fd07014bf35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_12 : LevelN true n108_T 8 n108_d8_12 := n108_g8 (decHints n108_P 532 [0x4dfb54dfcba54df0,0xfe54df1d54dfabc5,0xe54df01064dff54d,0x264df0be4f164df,0x364df014b102b22b,0xdf05464df5003030,0x664df014b10564,0x4df764df66f7e0b0,0xdfb7f32f964df86,0x64dfa64df880df88,0xf744df0e0bc64dfb,0xfbb1df1b1e0b703d,0x880df1be64dfd64d,0x74df010110f64df,0x74df950df4b054df,0xc3df1554df274df1,0xf474dfabcb374df7,0x4dfcb014b14b574d,0x4bd54dfab774df67,0x974df874df364df1,0xdf0b864df100c3df,0x770b74dfa74dff70,0xcb1b303cc74df030,0x3ce74dffb1bd74df,0xcb041df3cb3044df,0x4dfcb6af66ff74df,0xcb184df084dfcbd7,0x84dfcb284dfc74df,0xff34df4b0303303,0xe0f0b333cbd74dfe,0x484df144df33cbfb,0xcbd74df584df0b4b,0x42dfcb784df684df,0x660984dfcb884dfd,0x84df084df1003300,0x4dfcb884df284df6,0xb0b2442b84dfa8,0x44df844df8e7f066,0x254df0b0b8803dfb,0xf011f54df1654df0,0xdfe7fe7fd5fb5fe7,0x64dfa64df0b0b643,0xc84df874df174dfd,0xbcbe84dfd84dfe7f,0x94dfabe7ff84dfc,0x94df294df194dfab,0x694df594df494df3,0x794dfe93df5b15b1,0xb3994dfab10894df,0x4df7fb4c24423cbc,0x1103c4c7903df94,0x4df4c4ce93df0ecb,0xdfa94dfabe64dfb6,0x44df57c0b55bcb94,0x4dfc94dff84df4ba,0xabbbacebacababd9,0xe94df564df164df1,0x7c0a4df1ab1f94df,0xa4dfabf50dfab74f,0xbf64dfc64dfacac1,0x4dfab2a4dfa74dfa,0x384df4a4dfabab3a,0x94dfaba84df984df,0xdfcbab5a4df0eab0,0xdd0eab7a4dfab6a4,0xa09a4dfab8a4dfab,0xaa4df194dfab010a,0xdf1b10034dfa03df,0xba4df6a4dff7fc94,0x44dff7f1b1bca4df,0x354dfea4dfda4dfc,0xfb41dff7f1064df1,0xf743dff7ff7f561d,0xdf274df864dffa4d,0x4df0b4df084df974,0xbf7f1b4dfa94df29,0x4dfaa4dfab7a4dfa,0x110664df10a3dfca,0xdf394df4ba54df4b,0xa3dfba4dfabcb2b4,0xe4f3b4dfcbb24df0,0x3df0110ab1754df,0xd4b4dfe44df4b01b,0x620dfd94df494df2,0x2d2d0b1114bca4df,0x1954dfd44df620df,0xf0b4b5b4df264df1,0xdf7b4df684df6b4d,0xe4fca4df720df8b4,0x720df78fc5f720df,0xf474df843df720df,0xdf594dfb84dfb74d,0xbabb94df994df694,0x1b240c9b4df241ba,0x300c30240e0f0c03,0xc33050a60df500,0xc0764dfe0f00c011,0]) (by decide +kernel)
def n108_d8_13 := Packed.states xRoots6 wBank 10 32 [0x52fc791fca0014bf,0x203f8a00297e5e80,0x6c052fc09014bf1,0x60880a5f80a0717e,0x7c05054bf0141f2f,0x5f800029760000a5,0x4bf014142ec050e8,0x697e0500a5f81002,0x42fc10014bf0142,0x2fc5fafa0497e028,0x7080092feb91fc09,0x543f8540497e100f,0x27c961fc09258bf0,0x60493e088fe04822,6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_13 : LevelN true n108_T 8 n108_d8_13 := n108_g8 (decHints n108_P 566 [0xdf9c0b4a2df56b1b,0xdf022b2b01c1cab4,0x1b056b6b50330cf3,0xdf1b943df340df00,0xcb4df00bb4df0864,0x4df153df011b01b0,0x50df11c0ceb4dfdb,0xfb4df253df1b02dd,0x14b12b22b00c4df,0x64df2da43dfd50df,0xf4f5033001c4df9,0x2c4df1e04b1105,0xf3c4df10ff3df1b0,0x1c4df14c4dfb43d,0xc5c4dfc43df4b11,0x4df0c7f3df4b1b1c,0xf1bb4df1c7c4df6c,0xb0101108c4dfd43d,0x76b9c4dfe43df1b4,0x300660fb30fb3070,0xac4df0c353df0103,0x4df806600b0b2442,0xdf00b0b86d5c5cab,0xc4df00c4df111db4,0xf6d6d761df28f6d2,0xb453dff43df5a2d,0xc4dfd64dfa64df0b,0xc0c6dbc4df8c4df4,0xcdc4df1c6dcc4df0,0xd4dffc4dfec4df1,0x3df01ca3df1b15b1,0xa3df1e0c30c31c55,0x40f40f73c4c2442c,0x53dfcbf0110fb4c7,0xce64dfb64df4c4c6,0x703df0bc6f6c6b51,0xbacbbac1c1ccc4df,0xc1b1c11ccb4df8ce,0x2d4df1c1d4df6b11,0x1cc50df1c861df9c,0x4dfacac9c9c3d4df,0xdf9c4df1cf64dfc6,0xc4df1cac4df1c4d4,0x8c0c1c5d4df0e1cd,0x1ca0a6b6d4df1c1c,0xdf11bec4df9c9c10,0x4dffc4df753df1f3,0x8d4dffe3df1c0c7d,0xb00d4df853df102d,0xad4df002b9d4df22,0x505b50013312040,0xb5b05b003301b05b,0xd4dfbd4df0005b05,0x7ded4dfdd4df500c,0xf4242fd4df2961df,0x151f03df7d7b0e4d,0x74df6f3dfdb3df5,0xbdd4df1e4df3c4df,0xe4df2e4df30307d5,0x6e4df5e4df4e4df3,0x4df6b007d7e4df00,0x4df05506b9e4df8e,0xce4df4b00be4dfae,0x581df100de4df5b0,0xdf953df4242db1df,0xdf0c10b1054df820,0xdffe4df0ce4dfee4,0xf4df31f4df3030f4,0x5f4df4f4df3f4df2,0xf4df58e4df56f4df,0xf09f4df08f4df007,0xf019f4df14b0a34d,0x420af4df0010e24d,0xb6b5033010c0b124,0xbeb1df1b01100056,0x100cf4dfbf4df4b0,0xdf11df4df0001131,0x22b2b00ce4df0dd4,0xb04b050bd5033011,0xe4df110103e10101,0x554dfee4df713df1,0xf1010ff4df1ef4df,0x5df1105df11005d,0x112]) (by decide +kernel)
def n108_d8_14 := Packed.states xRoots6 wBank 10 32 [0x3000092ec000249f,0x76048744f8000493,0x27c08024bf024142,0x65f8121713e03012,0x487f06c152fc1b03,0x4f8360417e190f61,0x40427ce11fc1b0b4,0x60fe128de128fe0d,0x4d1fc091fc3c1bc3,0xd03f8503f89a3d8,0x62fc110389fae87f,0x1c4f82a0717e0781,0x38bf0000e26c000,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_14 : LevelN true n108_T 8 n108_d8_14 := n108_g8 (decHints n108_P 992 [0x300033301105b5b0,0x2f4df02e4df0330,0x1105b5b1e0305df,0xb05b00d05b0405df,0x3301101108b28b05,0x3f4df0803e4df80,0x1002e10010bf4df,0x4df9d4df00110011,0x21dfacf45f63f0ad,0xf0d0605df505df0b,0x6fe8f0da61dfe41d,0x3030011136fd9f1,0xd1cf04e4dfed4df0,0x4df04f4dfde4df00,0x5df705df0af4df65,0xf0d0a05df905df80,0xeb3df0da53dfaa2d,0x4c4df174df8f3df,0xf0c05df00d0b05df,0xdf0de05df0dd05d,0xb1f05df0115b0167,0x5f4df05e4df33115,0x240f05df11e03030,0xf4df0706e4df0110,0xdf1001e10cf4df06,0x15df08e4df057e4,0xae4df1110e05df,0xdf008f4df0004b0,0xf000115dfb53df93,0xdf11100274dffb3d,0x1e1415df315df215,0xfbe4df1101515df0,0x5df1754df9f4df2c,0xdf1b30715df11061,0x5df30915df110815,0x6600668bb15dfa1,0x5065111006600363,0x6060a06031136060,0x4c01df452f0102e1,0x1df406fa3b4a0660,0xba2dfa06601e141c,0xaf3df1c3dfac53df,0x5df15c4df374df,0x111316060a0601e1,0x2e1580dfac15dfa3,0x5dfe15df2e1d15df,0xdf1025dff15df7c1,0xf325df11225df125,0x11a125dfa11a713d,0xf5511d15df10103b,0x4a3b11525df1425d,0xdfa6b11033050a5a,0xa2df3ba51156b325,0xf625df554df1e1ac,0x825df11125df725d,0x2c3dfd53df925df1,0x11e15df1010474df,0x1b424211a25df11b,0xdf0be53df42c1df4,0x4df540df1b0cbcf3,0x1b30301105df1b57,0xa6b56b5116a15df6,0xe1425df11baf15df,0x3fa25df11b3e11b4,0x3b4a46694d01df48,0xc1f1e14b25df41ba,0xf53dfea2dfa96f66,0x11b574dfc25df1ba,0x61badb6a1e1205df,0xae25dfa3e16d25df,0x5df2e1525df2e11b,0x3300b04bcb2442a2,0x3e15325dff25df50,0xb0b43c1df4981df,0x6b15df6815df4b4b,0xe1480dfa025dfa11,0xb4b135df44035df1,0x35df66235df0b0b4,0x1e1a535df435dfa3,0x4a46694e01df415f,0x2df66822df1e1a3b,0xe1a063dffa2dfaf4,0x12b22b07e1adb6a1,0xe24df0507d503301,0x1f05df1001e104b0,0x363006600668b101,0x1360605065110660,0x93f1e16060a06031,0xdfa3b4a06604bcf4,0x6601e145c1df4b81,0x3dfa163df0b2dfa0,0xc4df674dfdf3df3c,0x11316060a0601e16,0xe1280dfa635dfa31,0x5a023dfaa3b4aa45,0x74dfef3df4c3df50,0x3030735df17c4df7,0x935df1e1835df1db,0x1156baa35df6b11a,0x263df42421b35df5,0xc00bfa3dfd54df2d,0xd35df3030c35df10,0xf5a35df511e35df1,0xdf111045df11f35d,0xc4b0b042423e1045,0xb56b51130304b0b0,0x1ff4df145df6e16,0x111c35df1735df11,0x5dfbb4df245dfcaf,0x1445df1ccfe6f34,0xdf1645df1545df03,0x5df845df10301745,0x1db1313311610194,0xdfcaf646691d35df,0x6545df11a6f66922,0x945df6645dfadb6a,0xa45df11f05df3e16,0x1e35df2e1835df11,0x4a46694dcf462f11,0xf46c1df4c81dfa3b,0xfdbfac45df66b45d,0xf104df5c3dfa363d,0xdfadb6a8c4df874d,0xf45dfa6e45df6d45,0x35df635df7570dfa,0xdf055df1a35df159,0x1155dff45]) (by decide +kernel)
def n108_d8_15 := Packed.states xRoots6 wBank 10 32 [0x7aec112fc060389f,0x225f9923fd780897,0x328112fc891fc890,0x23f8aa0897e650fe,0x44142ec00044bb15,0x50224f8100897e0,0x4100449f0442d27c,0x78fec70fe088084f,0x7cbb03c1f2ed8,0x920797f5e81e5f8,0x31fc0f42cbf1247f,0x320797e0782a5da1,0x3cbb18c7f0c07f4,0x401e5f800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_15 : LevelN true n108_T 8 n108_d8_15 := n108_g8 (decHints n108_P 737 [0x255df11b35df1101,0x3df11045df1925df,0xc3dfbb4df355df46,0x455df545df974df6,0x240002b5b022b011,0x5b0505b50031130,0x245df005b03301b,0x655df0555df005b,0xf4242e5fbd010500,0xdf30301515bd2b2d,0x5df6b1e0855df755,0xb0005506ba55df95,0xb10b4b0b42420101,0x5dfb55df3030001c,0xe0d55df5955df5c5,0x5bdf4df004b0112,0x1b0cb110b4242001,0x6b6b5e55df01b333,0xdf4b01b111b0005,0xdf1b140df563df08,0xff55df00345dfdf4,0xb0265df165df065d,0x3301128b8b001b1,0xf0b55df080755df8,0x11000f05df10f55d,0x4011e03030101101,0x5df070855df01120,0x1e100110065df0c5,0x1365df0955df0010,0xf55555dfdaf11440,0xd1465df165dfcb4d,0x4df8c3df11c61dfb,0x65df9c4dfa74df30,0x505665df1101115,0x865df11765df0005,0x5df05005001103b0,0x1b1b655df76f1126,0xa65df315df1965df,0xe04b0010b65df1e1,0x1e10d65dfc65df2,0xdf663df320df1b2e,0x4b02040b74df9c3,0x70110707000e65df,0xdb0db2b2b000700,0x7006b0db6b8000db,0x5057070087088070,0x65df03b1e0703350,0x5005c74dfac3df0f,0x5858707070700033,0x11085c075c33851,0x5805db00db03b70,0x3021e0db8833db,0xcb330cb075df1b0,0x42423c141df175df,0xb70df0003c0a22df,0xb904df01bf74df1b,0xf3cf65df3c3c3034,0xddbc53c275df075d,0xf3cbf74df0b333c5,0x575df1475df0375d,0xcb3303c675df011,0xc503300024421b00,0x1103cb0b35ddb,0xdf020cb775df4b0b,0x330975df333875,0x33d74df1b0075df,0x22b02b003056b00,0x4ba75df05b02b2,0xf0084df1b863df5b,0x5500e6b0500545d,0xb75df0001b05b006,0xc75df022b2b001b0,0x4f50330300d75df0,0xf5b05b000311350f,0xdf184dfbc3df963d,0x75df0005b05b0615,0x5df02002401b000e,0xdff75df00775df27,0xdf0284dfcc3dfa63,0x85c5c80011100645,0xdfe75df001110033,0xdf3300185df00085,0x370385df0285]) (by decide +kernel)
def n108_d8_16 := Packed.states xRoots6 wBank 10 32 [0x70400f2fc0a03cbf,0x7e3882a5fd7c0a97,0x1747f174152fc711,0x43f9303f9300a97e,0x7c00054bb1107f0f,0x5f8140a97e0402a5,0x7f0542e2fc10054,0x20fe1c0fe398fe2f,0x1f020002fc6b1fc7,0x13e0005a4f814001,0x72ec000109f04000,0x565d98a001760057,0xbb0006a2ec002,0xe65d8bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_16 : LevelN true n108_T 8 n108_d8_16 := n108_g8 (decHints n108_P 941 [0xdc3df675df485df2,0xdf5f4f585df384df,0x5df685df6b101b75,0x30385df5b11b3028,0xb03484df0fb00200,0xdf6b2df1e042423f,0x503304b4b0b0bd63,0x30b0b5785df8b2df,0xc885df01100c330c,0x3875df000c985df0,0x4242584df03fb0,0xdf54b03a3df33fb0,0xc330b5c63dfa85,0xb2df0152dffb0011,0xf34dfa70dfe63df7,0xdffbb85dffb875df,0x4222c85df2500975,0xf252df77bd85df42,0xdfc63df8b2dfe85d,0x975df36b36b00f85,0x57a60df007095df7,0x4b022b2b00110533,0x50295df500195df0,0x84dfec3df05b0060,0x2df2b22b0005b06,0xffc3dff63df05b00,0x495df395df0784d,0x30303005b0845df0,0x5695df500595df00,0x895df31310795df0,0x5df0885df02041e0,0x95df80011100b8,0xdf595df001100338,0xdf0d3df073df0995,0x331b000945df0884,0x60df0b95df0a95df,0xdf1985df3030355a,0x95df2c95df110795,0xe95df984df1d3dfd,0x130895df130a95df,0x6969035b30b95df3,0x5df00060b22df46,0xf6db663131610603,0xdf1b65db6566995d,0x16133664b4b66f95,0x96460a5df6db63,0x5df656db51163361,0xfaf6031134b61a,0x2699897666f75df0,0xb2df452df77b6466,0x883a5df662a5df8b,0x787085df83131e80,0x5df66b0884a5df08,0x2df6466935536b5a,0x85df04b666a5df55,0xb565666313161601,0x5df6964631131e0d,0xb6b511633614b67a,0x7af6933611630056,0x61b060db66405df6,0x54a5df01b60db66,0x4779460173030606,0xbf778afdaf61198,0xfa84df114df2d3df,0xdf551118a5dfac4d,0xf7285df1e8176b75,0xf11831311387a95d,0x30853335db09a5d,0xb077003b0db81033,0x8db058051107700d,0xdf76f6466970701e,0x111aa5df1bf66e22,0x6385dfadb6a1661b,0xdb131311316b95df,0x30003330ba5df010,0xb5b0110ca5df0330,0xdf05b5b000a5df05,0x11b84df3d3df173,0x5b05b04d05b01b00,0x9080988b8b909060,0x8b08b8bd31df0090,0xb0909009090099db,0x8b8c1df40e8b68b8,0xdfea5df66da5df8b,0xf83b68663b1e6505,0x8b8b360b5df6fa5d,0xdf68b01b5df63b63,0x6db88b63b5df62b5,0x8b35b5df64b5df68,0xb5df60029046038b,0xb1e67b5df6605df6,0x608b28b08b5df6d,0x800ab5df9b5df080,0xf00cb5df0bb5df08,0x45df1e0db5dfe12d,0xf0fb5df00eb5df0b,0xdb5df46696900c5d,0x805df0705df00060,0x8661c5df6db66606,0x63c5df2c5df68db6,0x133665c5df4c5df6,0x6466c5df6db63116,0x7c5df686db866009,0x60311613368c5df6,0x5df0905df09c5df,0xdf6db1e6ac5df06a,0xbc5]) (by decide +kernel)
def n108_d8_17 := Packed.states xRoots6 wBank 10 32 [0x30e0002ec00158bb,0x76000605d800c797,0x2ec000f8bb1d0002,0x4d81000176000d6,0x349b0002d2ec0a00,0x136030005d8001,0x426c00010bb040,0xf7608ff600fe00,0x11fd021fec21fc0,0x5a1d13e040745fa,0x3020142ec040e89f,0x76030285d8281697,0x1fc080d0bf050042,0x1b97e638105f868,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_17 : LevelN true n108_T 8 n108_d8_17 := n108_g8 (decHints n108_P 1127 [0xcc5df8006028b8b0,0xec5df0dc5df080,0x5df006b5df0642df,0xf0fc5dfc45df009c,0x5df01d5df0000d5d,0x663d5df69989602d,0x2dffc5df64d5df64,0xf6d5df665d5df8cb,0xdfc84df214df5d3d,0xf8880886b05dfbc4,0xe88d5df087767d5d,0xcad5df65c9d5df01,0xb0bd5df63371e835,0xc8088db0db0db8b8,0xdb03b7005c0db5,0xdb8800db08808db,0x8bcd5df028b08b0,0xed5dfdd5df07b5df,0xd3df273dfac5df00,0x800d45df0d84df6,0xe75df00608800e5c,0xf1e0fd5df007d5df,0x6466901e5df00e5d,0xe5df662e5df0d5df,0xe60fd5df06c05df3,0x5df6000db6db8682,0x336111635e5df04e,0x5df06e5df028b8b0,0x60808e5df8007e,0x373df01c5df595df,0xe45df0e84df7d3df,0xae5df009e5df000,0xce5df696460be5df,0x85c5c866de5df6,0x6eb5df6933611163,0xe5df060db66d05df,0xdf0ee5df60db6669,0x2df4242d61df8fe5,0x4df414df8d3df8db,0xdf0b0f5dfcc4dff8,0x5dfe05df1f5df803,0x8877606088d5dff4,0xdf2f5df1e85c85c8,0xf5df1114f5df03f5,0x8466942426f5df05,0x5df3e142428f5f1e,0xd3df1e81d5df66fb,0xdc4df094df614df9,0xe5df1e81e17f5df1,0xe13e81716ae5df60,0xa0a0a8b8b08f5df3,0x10885c0a5c818338,0x8811881080011001,0xfa0a1cf0a0a00110,0xfa08188303889f5d,0xb23b2a6f5df0af5d,0x3b23b21e80db3b03,0xdfad3df1e80dbdb0,0xf88ec4df194df714,0x1e8db0db08889d5d,0xf5df0473df8b28b0,0x94dfbd3df0cf5dfb,0xc85c810003030102,0x111df5df1011015,0x3b4a46694c7f491f,0xdf1e149c1df419fa,0x2c2dfa2d5df660c5,0x814dfcd3dfa573df,0xef5df1fc4df394df,0xdf61e5dfadb6a1e1,0xf5dfa1ff5df16be5,0x5df1006df2e1fda2,0x106df028b8b01df,0x306df80330206df,0xdf673df011010118,0x11e0110594dfed3,0xdf0406df02e10011,0xf0606df654df0506,0x30300806df706d,0x6f5df0a06df906df,0xecf4f0df72f1114d,0x8b5df1b5df0f21df,0xdf29f4d88f38f4d0,0xdf01e1dfac1df7a1,0x3c2df4d0bc5df6c5,0xd3dfdd3df4d773df,0x694df494df914dff,0xf04d0bd5df00d4df,0xfee5df05e5df4e5d,0x82f4d3f5df4dfe5d,0x3301115b00114242,0x4b0b1b5b06df5b50,0xb15b1e1331315b1b,0x6df503301142425,0x14b5bd06df0b55bc,0x8b8b42421e100133,0x601e8b42421e88b6,0xdfe93df0b0b1e806,0x1e81e1f05df1ca3,0xf5df2e17e8333606,0x3000a5b5baa3b4ad,0x53356ba5b6b3e138,0xdf794df0e3df4242,0x13030004b5b0be06,0x1332e1f06df55b51,0x16df0b873df4242,0x3015b894df1b1b4b,0x15b16b56b5110030,0x5b181b1e11b3331e,0x88115b13b01015b1,0xb010a1133a05b155,0x6df01b1df5df0115,0x73df110216df3311,0x77373994df1e3df9,0x6df74c2df4242278,0x77416df903df4c31,0x301107740f740f7,0xa0a011a0a0a0a030,0x111001018800010,0xdf01024011e03031,0xf0616df516df0a73,0x740f010a94df3e3d,0x40300301e1011010,0xf0816df0716df020,0xdf1000101170916d,0x4df4e3dfb73dfdf5,0x6ba16df7111001b9,0x2dfc16dfb16df4b5,0x6c4242503df64f7c,0x6df07c503df071df,0xf16df0e16df333d1,0x50b56c0e6bd60df5,0x26df111026df00c5,0xe6c6c2df226df01,0x6df0f5dfa44df64f,0xf9b2426df326df31,0x7c7cdd7526df0b64,0xbecbc726df626df,0x826df503df]) (by decide +kernel)
def n108_d8_18 := Packed.states xRoots6 wBank 10 32 [0x2fc991fc08264bf,0x10c717e6c0fe041b,0x40082fc08018bf0,0x6040085f8101717e,0x20bf2b07f020ac2f,0x3f17e043125fa180,0x47f1287e1f87f020,0x50f64d0fe820fe06,0x7f0847f0280627c9,0xff620fe658ff618,0x50b89f0182d27ccc,0xd6317f6280c5f85,0x221fc22018bf0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_18 : LevelN true n108_T 8 n108_d8_18 := n108_g8 (decHints n108_P 758 [0x26df0b8c2df6c6b5,0x6b503300b0b24428,0xc9c01100b550c56b,0x3416df1f5df4b0b9,0xdf926df070024007,0x5336b6b300700a26,0x60df000707011035,0x94df1bb26df7037a,0xdf01aa03df326dfc,0x6df3cf57c26df2f5,0x19de26df705151d2,0x3df50155f4ff26df,0x3df426dfd94df5e,0x36df1103f5dfb,0x236df136df02b22b,0x6b5003030155df00,0xd26df515109d6b5,0x7336df4f5df9b200,0x6df701036df8d3cf,0xdf1af4f536df1043,0x22b2b0536df05f5,0x8d00330636df04b,0x6f5df000125df00a,0x647b47b4f26df000,0xb47b47ba47b3ba96,0xbaa52df669af1e17,0xdf224df6e3dfa9b9,0xadb6a1e13d4df1a4,0xa3e16d95df6485df,0xdf7d42425e19ba9b,0xb507d5033011171,0xff94df836df736df,0x565df555114b936d,0xf324df8e3df7d7d1,0xdf3a4df2a4df424d,0x585df565df1114d4,0x7f5df18a5dfe95df,0x11244211a36df111,0xb0b4b1b50bd50330,0xdf524dfbdbd15511,0x7700668b1e14a4,0x603883110770066,0x111870701e835536,0x142421e806604242,0xdf9e3df1e806601e,0x1e15d4df5a4df624,0x5e831883860601e8,0x9d1144271df9d1e1,0x36dfc36dfb36df9d,0x4dfae3df8ccb4dfd,0xf18c7a4df6a4df72,0xe36dfb75df11a36d,0xf11f36df11105511,0x6dff94df2442046d,0x346df246df0b4b14,0xf5551e1508d50330,0x8d8d371df8d1046d,0xf824dfce3dfbe3df,0xf16d4df9a4df8a4d,0x18f5df19a5df665d,0x3b111046df82f8d1,0x15033000aa1e04aa,0x4aaa5115a4ba1b51,0x46df0a333a000a3b,0xa54ba546dfa51154,0x765dfa0aa0055a11,0x646dfaa9f5dfadb0,0x138005b5b003b40a,0x753351b05b031,0xfa4baa746df4aa3b,0x303846dfa000865d,0x5151eaaf5dfadb3a,0xa155a0a0946df001,0x5050511646df051,0xdf9d9d03b00946df,0xaa4dfde3df0a46,0xb46df13ba1110505,0x2cf0155c46df01e1,0x25b02b0f26dfa11a,0xd46df5b001b1e02b,0xf4bb36dfe46df50f,0x1df50f10e4f1f46d,0xf424250f471df05,0x4df1b140df083df5,0x55df0115df001bfa,0x303156df056df003,0x516dfbf5df3256df,0xbc550f440dfb26df,0xbc36dfbbdd356df5,0x10b1c25df1a46dfb,0x46df456dffa4dfcb,0x1355df14b0634dff,0]) (by decide +kernel)
def n108_d8_19 := Packed.states xRoots6 wBank 10 27 [0x21fc951fc06254bf,0xc0213e8400c5f8b,0x1fc100189f0107f0,0x43d89c3fa003f886,0x447f2287f3347f13,0x30fe208f6208fe7,0x587010bf0102e27c,0x788a0217ec40085f,0x1d1fc1d010bf1147,0xfe118085fa063f8,0x23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l8_19 : LevelN true n108_T 8 n108_d8_19 := n108_g8 (decHints n108_P 774 [0x10e4f1cf3dff73df,0x2442d36df01b00,0x1cb0b15ddbc50330,0xfcf5df004b0b0110,0x5b05b02040616d,0x5b03301331505b5,0xb4dfee3df183df,0xe36df001b0455df,0x4df1bd46df0556df,0x6b0f73df656df1b,0x10856df756df0015,0xb0f46df283df1131,0x22b2b01100ca4df1,0x8d50330fa3df04b0,0x10a3df2d8d101150,0x1b111011df5df100,0xb1b456df383df26f,0xdf1b1956dfba4df1,0x11b11a56df111556,0x33011424210b56df,0xf0b5483dfc56df50,0x1a65df2e10c0e24d,0x54df2d683df7d2df,0xf1aa5dfa65df111a,0x42111956df11ef5d,0xdfd56df503301124,0xdf1e10b04b0c5bd2,0xb1e14b0b783df8d2,0x660066006600668,0x6031133063506511,0x1df411f1e16060a0,0x439fa3b4a0660461,0xdfa06601e14cc1df,0xdf0f3dfa883df9d2,0x1e17d4df2b4dfc24,0xfa3111316060a060,0xa3b5e1630dfac26d,0x30abd2dfa483dfa4,0xf156b6b550a51103,0xcf11006df1dbb65d,0x1df80f1a56df11a3,0xdf1b1baa11424281,0x5ddbc50330111415,0xf6e1415df0cb0b1b,0xf4242e56df1b46d,0x5ddbc5033011fcf9,0x4b0baa1e14bcb0b0,0x66006600668b3e1,0x6330506511100660,0x2e16060a0603113,0x6604a11df435f01,0xe14dc1df41ba3b4a,0xa83dfcd2dfa06601,0x11b3b4dff24df1ba,0x6060a0601e1515df,0x11bae26dfa311131,0xf56df2e1c46df2e,0x4bcf3df09d2b22b,0x6b511303010e4f1b,0x6df101e1011016b5,0x1e1e56dfb56df06,0x66df754df01f56df,0x2b011f26df266df1,0x506df002b406df2,0xd83df366dffa3df0,0x606df0112d05b4df,0xf1e04242c11dfa1f,0x4b4b0b0be83dfeb,0x466df0e2df503300,0x1100c114b10b0b5,0x4b1c716df106df,0x3df0112d05b756df,0x242706df06b4dff8,0x66df000d11dfa2f4,0x5766df0666df3335,0xc110b5c83df866df,0xb08b3df11625df00,0xdf093dffd2df004,0x5df625df0e44df82,0x6df206dfba5df0c6,0x56df816df116df80,0x5b05b00240166df7,0x7b4df4f3df5b005b,0xb03303113505b500,0xf500366df0005b05,0xdfa66df966df856d,0xf8d906df8b4df5f3,0xdf4242b66df2571d,0xf0e2dfd66df7bc66,0xdf2f3dfe66dfc83d,0x5df8d4df4b4df234,0xca5df3030d65df72,0xf216dfa06df306df,0x11500fdf4f00916d,0x66df856df6b556b5,2]) (by decide +kernel)
def n108_d8 : List (List Nat) := ((((n108_d8_0 ++ n108_d8_1) ++ (n108_d8_2 ++ (n108_d8_3 ++ n108_d8_4))) ++ ((n108_d8_5 ++ n108_d8_6) ++ (n108_d8_7 ++ (n108_d8_8 ++ n108_d8_9)))) ++ (((n108_d8_10 ++ n108_d8_11) ++ (n108_d8_12 ++ (n108_d8_13 ++ n108_d8_14))) ++ ((n108_d8_15 ++ n108_d8_16) ++ (n108_d8_17 ++ (n108_d8_18 ++ n108_d8_19)))))
theorem n108_l8 : LevelN true n108_T 8 n108_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n108_l8_0 n108_l8_1) (LevelN_append n108_l8_2 (LevelN_append n108_l8_3 n108_l8_4))) (LevelN_append (LevelN_append n108_l8_5 n108_l8_6) (LevelN_append n108_l8_7 (LevelN_append n108_l8_8 n108_l8_9)))) (LevelN_append (LevelN_append (LevelN_append n108_l8_10 n108_l8_11) (LevelN_append n108_l8_12 (LevelN_append n108_l8_13 n108_l8_14))) (LevelN_append (LevelN_append n108_l8_15 n108_l8_16) (LevelN_append n108_l8_17 (LevelN_append n108_l8_18 n108_l8_19)))))
def n108_x8 := toC16 n108_d8
set_option maxHeartbeats 0 in
theorem n108_len8 : 635 = n108_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n108_g9 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 635) (nx := n108_x8) hs n108_cfg n108_l8 n108_len8 rfl
def n108_d9_0 := Packed.states xRoots6 wBank 10 32 [0x70647f0b07f04c7f,0x7e4d8fe1d8fe1a8f,0x1fc2b1fc0b1fc271,0x3f8803f82e3f85e,0x607f0687f13c7f27,0x18fe010fe038fe0,0x4051fc011fc0c1fc,0x781c3f8363f8123f,0x7f03c7f07c7f0447,0xfe000f6000fe0a8,0x3a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l9_0 : LevelN true n108_T 9 n108_d9_0 := n108_g9 (decHints n108_P 2944 [0x252223232227b2e2,0x270f222f0f22252e,0x43f2233f22b22b22,0x1f05fe1fd1f0cfe2,0x6e202f30f01f51ff,0xf61f22f12f9e253f,0xb7b47b42243f2271,0x27b4243b43b49497,0x2f9932f2222e481f,0xf73f63f3b9b9b3b4,0x6f993f4415f83f52,0xb4557b3b7b43934e,0x1f7b5462f9b7b3b7,0x42b47b472f7b7b49,0xf9a3f9293b2b4141,0xb3b60f94411f9992,0x4480f3b443b9b3b9,0x223232227b2e290f,0xf22235f22252e252,0xe2a1f22b22b222b3,0xb1fce2a0f7e2a2f3,0xfc3fe2fd2fc2fb2f,0x3f9e2d3f6e2f6ff2,0x27b7b414f04ff3fe,0xf7b934337b97b422,0x3b7b49b3b544cf17,0x7f7b7b445f7b7b45,0x7b4222b414142b42,0x3b49b3b4949a2f22,0x4f9955f2e42427b4,0xf37f65f3b9b9b3b2,0x93b85f4475f34f47,0x5cf99be0df957f92,0x3b9b3b9b3b67f944,0x33fe0df4477f3b44,0xf0df9200f0df9203,0xf920572029503231,0xb0203f0df9202f0d,0x392924f0df02b8b2,0xb90929277297723e,0xf72275f0df2e38b8,0xcf8f0df7f0df6f0d,0x2e3af0df2e309906,0x79027271e3bf0df,0x27b0227b03330990,0x7b0572023b503232,0xb010102b0227b022,0x73b4772e32342422,0x72271e3044042427,0xfef0dfdf0dfcf0df,0xf3e321e30440ff0d,0x74027271e3001d,0x521e547794242044,0x21e527722e42422e,0xfa5f95f227b47b42,0x1e58cf447cfa7f97,0x54f9727237243729,0x7b46b25e52552747,0xf2b414142b46b422,0x3b22555901df449c,0x3b3737229b3b229b,0xb3b229b3b6b25252,0x9b3b2b3b2b3b23b6,0x525553b7723b23b2,0xe527722e3b23b255,0x1dfc01dfacf5b7f1,0xcf3b3bbcfe01dfd0,0x73b7dcf272721e5c,0xf555ecf2e5c7f552,0x3e2511df3b3b411d,0x222711df222611df,0x2526b26b25222323,0x11df22b22b2227b2,0x11df1bde2fcfbe28,0x1dfc11df1bb11dfa,0xf6e2f11dfe11dfd1,0x1b121df1b9e2021d,0x49494a0f27b42d7f,0x2fcf227b43b49b3b,0x21df1e47b7b47b42,0x3b9b9b3b421df993,0xf721df621df521df,0xb47b4921df7b821d,0xf44b21dfa21df7b7,0xf9d21df9293bc21d,0x1df7bf21df99e21d,0x1df937b397b43403,0x3b9b3b231df94413,0x3b9b3b547b453b9b,0xdf44331df2223b44,0x3e22b414142b4431,0x222631df222531df,0x27b2252e25222323,0xf22731df22b22b22,0xf9e2831df01fe281,0xdfb31dfa31df931d,0x8fe31dfd31dfc31,0x9e2141df6e2041df,0xf441df341df241df,0x41df7b7b47b7b418,0x397b4741df7b7b46,0x6b7b3b54841df934,0xb4222557b3b6b46b,0x494942422b414142,0x1df227b42243b43b,0xbb5f99941df1e483,0x5fb41df1b3b9b9b3,0x93be41df4428f1bc,0x4051df9938f91b92,0xb1b3b9b3b151df94,0xe2b48f441b3b443,0x451df420351df420,0x5420245020303020,0x651df420551df420,0x423b094042420e2b,0x9904e2b4242243b,0xdf851df58f3b223b,0x90900110a51df951,0x3b2011b51df09090,0x42420110011023b2,0xe2b4242a3b4a4669,0x9bad51df66c51df7,0x61dff51df68fa9b,0x2e1261df2e1161df,0x61df674fadb6ad5f,0x31761df178f4e165,0xb2e19ba9ba313111,0x1df2e19b15111519,0x200e2b961df2e186,0x32f27b0227ba61df,0x21df272271e355f2,0x302c51df0941df23,0x1dfc61df503e5f1e,0xdf88f4b057f5f0d6,0xdf271df171df0071,0xdf01010471df0371,0xa8f98f7e5f3e3571,0xdfa71df971dfb8f7,0x30d71dfc71df0b71,0x3f71df2e3e71df2e,0xf0590df7081df71e,0x200d8fc8f007181d,0xf1e3227b07b481df,0x8f0e8f581df503e5,0x81df981df06f057f,0xf0c81dfb81df4b0a,0xf242f219f0101009,0x272271e35f0df324,0x2d51df0b5f2421df,0x91df29f72e3e5f30,0xf391df291df39f70,0x79f1e3069f59f049,0x1e3991df3389f2e3,0x99f0490df7a91df7,0x29b20a9fc91df007,0xe91df221e527729b,0xf7b9b227b9bf91df,0x29b29b21a1df0a1d,0x1e529f7798f9b29b,0xdf16f3a1df2e5b9f,0x1df7a1df6a1df5a1,0xa1dfaa1df9a1df8a,0xdfda1df1e5ca1dfb,0xf37f8ffa1df37ea1,0x2b1df71b1df70b1d,0xb1df74b1df73b1df,0xdf4e5c9f55b9f555,0xb1df4b8b1df6b7b1,0xfbb1df6bbcab1df9,0x1eb1df1db1dfcb1d,0x1df1c1df0c1dfd9f,0x9b224c1df3c1df2c,0x5c1df555227b9b7b,0xc1df6c1df3737f5f,0xf8c1df6bdd5b9f57,0xc1df26fac1df9c1d,0xfc1dfe9fdc1df6bc,0xd1df1d1df10d1df1,0x7f1e527729b29b22,0x8f9b29b29b29b25b,0x55b9f555091df77a,0xdf21f4d1df3d1df5,0xaf0aff9f7d1df6d1,0x1f1e5cd1dfbd1df1,0xe1df36f7ed1df73,0xf5e52e1df71e1df7,0xdf5e1df4e1df3e1d,0xe1df4b7b4b20b6e1,0xf7b0b8e1df4b24b7,0x6f0df65fb1f63fd1,0xcf95f6ccf0dffbfb,0xb931df521df1b6ca,0x60df460df68f58f1,0xfb4b0b9e1df4b4b4,0xae1df4b4b30b334b,0x6b6b4b4b50bbe1df,0xdf4b4b554b4b6b0b,0xbde1df10e4b0bce1,0xfe1dfee1df4b4b10,0xa1df6c39ffbfbb8f,0x6c4d1df3d1df16f3,0x1f1df2af1e4b0e0b,0xf1dffb6c3f1df3af,0xf1dffb5f1df1bfb4,0x1df8f1dffb7f1df6,0xbf1dffbaf1dffb9f,0x1df6c1b6ccf1df1b,0xff1df1bef1df6cdf,0x2df102df1b002df,0xdf37fb2f73fe1f2,0xa5fecdf0df3c3c7f,0x21dfa11dfecc01df,0xb24bb41dfa31df6,0xdf851df7b4b20b7b,0x1df160df160dff51,0x1dfec291df3c3c97,0xf2e4b0e0bec21f5a,0x402df302df4bce1d,0x2df3cec602df4af,0xc902df3c802df3c7,0xbb02df4ba02df4b3,0x2df34b33c4b0b30,0x2df3c5af3cd02dfc,0x54bbcec012dfecf0,0xec112df4b50b4b0b,0xdf4b312dfec212df,0x2df512df46f4b9e1,0x812df4b4b712df61,0x2df14b4b10b912df,0x12df2b12df4b0ba1,0x2e12df7bd12df7bc,0xcb171dff12df0e4b,0x7c122df022df3cb3,0x422df322df222df5,0xf522df0e4b57c26f,0x22df1822df1c1f6a,0xfc2f52f05fa22df9,0xef0dfcbcb8f0df47,0x11df7cd01df97f7c,0xdfc5fb31df721dfb,0xdff50df061df951,0x391dfcbcba71dff5,0x4b7c6d1df6a1df7c,0x2df8af7afb22df1e,0xc132df9aff22dfe2,0xf332dfcb232dfcb7,0x32dfcb56faafcb94,0x2dfcb932dfcb66f7,0x2df7cdd7cbaf7ca3,0xdfe32dfd32df7cc3,0xb86f76fdafcaff32,0x2df7b1b7b442df21,0xc30c06f1b0e4b254,0xf51b742df642df30,0xe4b59c6b1b6b842d,0x1b1a42df942df1b0,0xf83ff1fc42dfeaf1,0xf0df0c0c6cf34fd2,0xf1b9ce01dfa7f9cf,0xa51df1bc31df821d,0xfc50dfc50df161df,0x1df9c49f0c0cb71d,0xcf9f7d1df8a1df7a,0x8af7afb22df1e4b9,0xa6ff42df96fd42df,0xf0c1b0c152df0c9c,0xc452dffaf0c252d,0xc1bf1b0bf0c552df,0x52df9c852df9c1b9,0xb52df1ba52df1b9,0xb02d52df2bc52df2,0x5b075fe2f15f51f2,0x1df7dbcf7cf7d05b,0x28fd31dfb21dfc1,0x3030471df0111011,0x2bff52df50e52df0,0x2df3bf4b057de9f0,0x462df362df6af026,0xd05b5b0662dfa4f0,0xdf2af7d0af9a1df7,0xbf1d42dfe22df302,0xb07d05b0a4f01114,0xf962df862df05b05,0x62df0b62df11a62d,0x680df7dd62df7dc,0xf62df11e62df0011,0xb4a46694c3f401f0,0xe14e31df4d11dfa3,0xc71df7b12b1112b2,0xfa1afaa1dfa59f66,0x6ff22df402df1f1d,0x6a1662df3e14bf19,0x16172df6072dfadb,0x131372df1272df4e,0x1380dfa5bfa31311,0xdf1511151572df2e,0x72df1772df2e1672,0x1a72df2e1972df18,0x1117b12b1e1b72df,0x31331e1c72df112b,0xf151e72dfd72df11,0x82df1115111f72d,0xf430f111182df111,0x11dfa3b4a46694f2,0x66d71df1e1408f4e,0xfabd1dfba1dfa69f,0x2e1f42df9af4af3a,0x382dfadb6a1282df,0x82df16bf16482df6,0xe1180dfa7bfa2e16,0x982df201e1882df2,0xf01112a82df2b02b,0xdf50b82df0303009,0xbd0c1df0d82dfc82,0x82dfe82df942df05,0xa4f023f092df4b0f,0x5ff6f93f02fc72df,0xdccf8cfbd05b5b08,0x41dfc21dff11dfb,0xd05b5b00110e41df,0x1dfbdcd1dfca1dfb,0xa6f132df602df3f,0x5b01282df111a4f,0xf01141f05b05b0bd,0x10d70dfbdb4fbdb6,0x92df10692df01c4f,0x77207720892df017,0xe35377f8f077f5f0,0xbf06b78bf0776b01,0xe522e31e27010109,0x79f2e30dbdb01e21,0x2df702df4f1df1e5,0x3530dbdb0152df23,0x1e3abf2e3b92df3e,0x7f2a3f20dbdb05e5,0x37b0227bd92df205,0x1df272271e3af0df,0xdf4b00274f01b2d2,0x2df0a2dff92dfe92,0x71e3e71df306f01a,0x5f1df1b731f0b1df,0x1b94f332df802df,0x3bbf30382df072df,0x33576b06b3a2df50,0xa2df010104a2df03,0x3bbf2e3b92df1e35,0x1b7c6f71e3cbf33,0x1b9a2df0078a2df,0xf0227b07baa2df20,0xb0ca2dfba2df171d,0x3bbf3ea2dfda2df4,0x8bf00b2dffa2df50,0xdf01010dbf033357,0x1e3be0df292f22b2,0xf038f2e21df27227,0x1df789f2e302561d,0x1df6f1df7ed1df1b,0x2df56faaf902df7f,0xe30482df172df025,0x71e33b2df3e3bbf2,0xb2df0870df74b2df,0x207b2df6b2df0075,0xf32b8b262b620929,0x8298001df2e3bf0d,0x471df08b8b109292,0x9f09b2df68b2df6,0xf8991df2e3f71df3,0x2df8f1df836f2b1d,0x862df0faf732dfc0,0xb2df65831306bf11,0xdf64a2df0589bf0a,0x1e3cb2df6dbf0bb2,0x333cbf333abf3338,0x2df81e313e33b2df,0x4f08eb2df185c8db,0xf1c2df010c2df10d,0x2c2df5cfd3f11f53,0x54f88b4c2df3c2df,0xdf131df021df8dcf,0x8b1b51df051df141,0xc2df6c2df5c2df8b,0xe1df3b1df88c2df7,0xf66fd02df9f1df80,0x11a62df962df452d,0xdf9c2df841f682df,0xdfcc2dfbc2df8ac2,0xc2df8333ec2dfdc2,0xd2df80d2df185c8f,0xd2df13d2df2d2df1,0x12b16d2df5d2df14,0x17d2df1112b1117b,0x19d2df3138d2df11,0xdf1115111ad2df15,0x42333cd2df111bd2,0xe1424273b471e342,0x71e1df4b1df71e31,0x2df932df5afaf1df,0x316e31e1b62df155,0xe1470df7dd2df72e,0xfd2df2e1ebf2]) (by decide +kernel)
def n108_d9_1 := Packed.states xRoots6 wBank 10 8 [0x70287f0207f0507b,0x7e080fe030fe168f,0x41fc2e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l9_1 : LevelN true n108_T 9 n108_d9_1 := n108_g9 (decHints n108_P 733 [0xf260f29d2df00fe3,0x1df2231df2722767,0x5b1df7370df11215,0xf02dfbf1df72e1df,0xf11c62df0bfa32df,0xf11740f70e2df7b6,0xb2d6f112e2df1e2d,0x25c7f1e527729b29,0xb9b227b9b229b29b,0xdf77081df9b29b27,0xcf1df555c9f55a91,0x4e2df1bfbaf012df,0xe2df4b6e2df5e2df,0xdf9e2df8e2df26f7,0xf1e5b4f7bf5bfd62,0xdfae2df74b2df7c6,0xf378bfce2df37be2,0x7dd2df7fc2dfdb2d,0xe56b556b3e50e2df,0xdffbfee2dfde2df4,0x2df2f2df1f2df0f2,0xdf5f2df14f2df13f,0xcf1e5477942426f2,0xb12b19b2e142425e,0xf7f2df17b12b1112,0xf1df1e599f77181d,0x852dfc32df212dfd,0xf2e18f2df1c4f2e1,0x2df78a2df1e59f2d,0x10d2df1eb2df175b,0x131bf2df1af2df3e,0x2df115517e531311,0x2df16b1116b2e1cf,0x2a2b02ba20555df,0xa0c1df0ef2dfae9f,0xdf030309bf0ff2df,0x103dfa6b0515003,0xb23b25556ba6f2df,0x103b23b21e507703,0x1df1e507709b019b,0x52dfd32df312dfef,0x5692df01572df109,0xf1d2dfd4f070701e,0x51e2df0ebf112d2d,0xdf11203df055514e,0x77fe3f80f12f0303,0x411df9cf9d05b5b0,0x503df2b403df209d,0x241df331df1b2b02,0xdf9d05b5b001101b,0x3df4b09d3e1df1c1,0x3df803df703df60,0x6fff1df1b942df09,0xdf01bf32dfe32df4,0xd05b00882df11e62,0xa03df0304a2df09,0x113d2df01b05b03,0x9d6bb03df502e2df,0x1b9dde2df1b6b05,0x111203df01cf2df1,0x1e03df1d03df0cf0,0x694f3f422f0cf011,0x1df4121dfa3b4a46,0x7b12b1112b2e1434,0x2c1dfac91df66c8f,0x512df002dfa4e1df,0x792df2e1a52dfcaf,0x6a013df2e1f03df1,0x166b2df69a2dfadb,0xdf3e14d2df10c2df,0x1311131213df1113,0x152e1f4faee2dfa3,0x1e03df1313df1511,0x17b12b2e1d03df3e,0xf111413df1112b11,0x3df1131331e1513d,0x16b16b151713df61,0x4f461f1111cf115,0x1df41ba3b4a46694,0xfaa9f66d8f1e1444,0x12df1ba5e1df3c1d,0xa1e1f62df11bdaf6,0x3e167b2df61badb6,0x1303df2e11bafbfa,0x2ba13df2012cf2e,0x13df6af02b13df2b,0xdfe13df4b0d13dfc,0x23df03030dbf0f13,0xdf0223df123df500,0x1cf0cf011158d6f2,0xb0fe0df14f90f71f,0x511df901df8d05b5,0x48f18f431dfd7f8d,0xc1df8d05b5b00110,0x2df102df8d6e1df4,0x2df86f76f712df20,0x892df01772df10b5,0x2df05b05b08d05b0,0xdf116d2df5d2df1c,0x8d0f2df8dd6f0fd2,0xcf1110cf001103cf,0x12]) (by decide +kernel)
def n108_d9 : List (List Nat) := (n108_d9_0 ++ n108_d9_1)
theorem n108_l9 : LevelN true n108_T 9 n108_d9 := (LevelN_append n108_l9_0 n108_l9_1)
def n108_x9 := toC16 n108_d9
set_option maxHeartbeats 0 in
theorem n108_len9 : 40 = n108_d9.length := by decide +kernel
def n108_d10_0 := Packed.states xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l10_0 : LevelN true n108_T 10 n108_d10_0 := levelStep_fast (nl := 40) (nx := n108_x9) (decHints n108_P 62 [0x3d1f43f33f70ff0f,0xf51f5f1f05f5e1f3,0x2b12f53f02f30f01,0x1f71f561f3322f2b,0x2f73f63f42f32f58,0x3e6f3593f15f83f5,0xf3a3f72f391f362f,0xf56b560f511f392,0x2fa1fb3f35f90f58,0xa]) n108_cfg n108_l9 n108_len9 rfl (by decide +kernel)
def n108_d10 : List (List Nat) := n108_d10_0
theorem n108_l10 : LevelN true n108_T 10 n108_d10 := n108_l10_0
set_option maxHeartbeats 0 in
theorem n108_L : LowN true n108_R n108_T 11 := lowSearch n108_B n108_l10 (by decide +kernel)

def raw : Nat := 3616577968081513164
def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [13, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n108_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 11) (p3 := 27)
    (by decide +kernel) (by decide +kernel) n108_B n108_L h hlt

end PEqualNP.Outside.V_meta_129071__k13

theorem PEqualNP.Outside.V_meta_129071__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616577968081513164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616577968081513164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129071__k13.upper, PEqualNP.Outside.V_meta_129071__k13.lower⟩
