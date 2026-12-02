import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130274__k13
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xc0c0c0c0c0c0c0c0
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xc0c0c0c0c0c0c0c
def w5 : Nat := 0x3030303030303030
def w6 : Nat := 0xc4c4c4c4c4c4c4c4
def w7 : Nat := 0xa2a2a2a2a2a2a2a2
def w8 : Nat := 0xa0a0a0a0a0a0a0a0
def w9 : Nat := 0xa0a0a0a0a0a0a0a
def w10 : Nat := 0x8888888888888888
def w11 : Nat := 0x4444444444444444
def w12 : Nat := 0xecececececececec
def w13 : Nat := 0x8a8a8a8a8a8a8a8a
def w14 : Nat := 0xfcfcfcfcfcfcfcfc
def w15 : Nat := 0xdcdcdcdcdcdcdcdc
def w16 : Nat := 0xbabababababababa
def w17 : Nat := 0xfafafafafafafafa
def w18 : Nat := 0x5050505050505050
def w19 : Nat := 0xff00ff00ff00ff00
def w20 : Nat := 0x4c4c4c4c4c4c4c4c
def w21 : Nat := 0xaf00af00af00af00
def w22 : Nat := 0xaa00aa00aa00aa00
def w23 : Nat := 0xaa00aa00aa00aa
def w24 : Nat := 0xd0d0d0d0d0d0d0d0
def w25 : Nat := 0x2222222222222222
def w26 : Nat := 0xcc88cc88cc88cc88
def w27 : Nat := 0xcc44cc44cc44cc44
def w28 : Nat := 0x2a2a2a2a2a2a2a2a
def w29 : Nat := 0xffc0ffc0ffc0ffc0
def w30 : Nat := 0xccc0ccc0ccc0ccc0
def w31 : Nat := 0xff88ff88ff88ff88
def w32 : Nat := 0x88008800880088
def w33 : Nat := 0x7700770077007700
def w34 : Nat := 0xffaaffaaffaaffaa
def w35 : Nat := 0xff44ff44ff44ff44
def w36 : Nat := 0xffa0ffa0ffa0ffa0
def w37 : Nat := 0x8c8c8c8c8c8c8c8c
def w38 : Nat := 0xff50ff50ff50ff50
def w39 : Nat := 0xcc00cc00cc00cc
def w40 : Nat := 0xeaeaeaeaeaeaeaea
def w41 : Nat := 0x3f003f003f003f00
def w42 : Nat := 0xaa22aa22aa22aa22
def w43 : Nat := 0xaa0aaa0aaa0aaa0a
def w44 : Nat := 0xcc0ccc0ccc0ccc0c
def w45 : Nat := 0xf000f000f000f0
def w46 : Nat := 0xfcccfcccfcccfccc
def w47 : Nat := 0xccfcccfcccfcccfc
def w48 : Nat := 0x8aba8aba8aba8aba
def w49 : Nat := 0xf000f000f000f000
def w50 : Nat := 0x3000300030003000
def w51 : Nat := 0x30003000300030
def w52 : Nat := 0xeeeeeeeeeeeeeeee
def w53 : Nat := 0x6666666666666666
def w54 : Nat := 0xf2f2f2f2f2f2f2f2
def w55 : Nat := 0xff22ff22ff22ff22
def w56 : Nat := 0xdd00dd00dd00dd00
def w57 : Nat := 0xf4f4f4f4f4f4f4f4
def w58 : Nat := 0xbb00bb00bb00bb00
def w59 : Nat := 0xb0b0b0b0b0b0b0b0
def w60 : Nat := 0xffff0000ffff0000
def w61 : Nat := 0x4848484848484848
def w62 : Nat := 0xcccc0000cccc0000
def w63 : Nat := 0x8484848484848484
def w64 : Nat := 0x5a5a5a5a5a5a5a5a
def w65 : Nat := 0xa5a50000a5a50000
def w66 : Nat := 0xcccc4040cccc4040
def w67 : Nat := 0xdcdc5050dcdc5050
def w68 : Nat := 0x8c8c00008c8c0000
def w69 : Nat := 0xffff5050ffff5050
def w70 : Nat := 0xafaf0000afaf0000
def w71 : Nat := 0x55aa55aa55aa55aa
def w72 : Nat := 0xf0a0f0a0f0a0f0a0
def w73 : Nat := 0xf050f050f050f050
def w74 : Nat := 0x5500550055005500
def w75 : Nat := 0xf000f000f000f00
def w76 : Nat := 0xfaaafaaafaaafaaa
def w77 : Nat := 0xaaa0aaa0aaa0aaa
def w78 : Nat := 0xaaa0aaa0aaa0aaa0
def w79 : Nat := 0x5550555055505550
def w80 : Nat := 0xafaaafaaafaaafaa
def w81 : Nat := 0xa0aaa0aaa0aaa0aa
def w82 : Nat := 0xfff0fff0fff0fff0
def w83 : Nat := 0xfff02220fff0222
def w84 : Nat := 0xffff4444ffff4444
def w85 : Nat := 0xbbbb0000bbbb0000
def w86 : Nat := 0xf080f080f080f080
def w87 : Nat := 0xf8f8f8f8f8f8f8f8
def w88 : Nat := 0xffccffccffccffcc
def w89 : Nat := 0x3300330033003300
def w90 : Nat := 0xffff6666ffff6666
def w91 : Nat := 0x9999000099990000
def w92 : Nat := 0x88b888b888b888b8
def w93 : Nat := 0x4474447444744474
def w94 : Nat := 0xdddd0000dddd0000
def w95 : Nat := 0x4e4e4e4e4e4e4e4e
def w96 : Nat := 0xe4e4e4e4e4e4e4e4
def w97 : Nat := 0xa8a8a8a8a8a8a8a8
def w98 : Nat := 0xfcfc0000fcfc0000
def w99 : Nat := 0xfcfcf0f0fcfcf0f0
def w100 : Nat := 0xffff2222ffff2222
def w101 : Nat := 0xd2d2d2d2d2d2d2d2
def w102 : Nat := 0xccff0022ccff0022
def w103 : Nat := 0xb000b000b000b0
def w104 : Nat := 0xf040f040f040f040
def w105 : Nat := 0xf444f444f444f444
def w106 : Nat := 0x44f444f444f444f4
def w107 : Nat := 0xb000b000b000b000
def w108 : Nat := 0x5a5a00005a5a
def w109 : Nat := 0x3232323232323232
def w110 : Nat := 0xf0c0f0c0f0c0f0c0
def w111 : Nat := 0xa3a0a3a0a3a0a3a
def w112 : Nat := 0xfafa0000fafa0000
def w113 : Nat := 0xf5c4f5c4f5c4f5c4
def w114 : Nat := 0xfffff5c4fffff5c4
def w115 : Nat := 0x5454545454545454
def w116 : Nat := 0xaa88aa88aa88aa88
def w117 : Nat := 0xaabb0000aabb0000
def w118 : Nat := 0xafafaaaaafafaaaa
def w119 : Nat := 0xcfcfcccccfcfcccc
def w120 : Nat := 0xececeeeeececeeee
def w121 : Nat := 0xf800f800f800f8
def w122 : Nat := 0xf8f80000f8f80000
def w123 : Nat := 0x70007000700070
def w124 : Nat := 0x5f5f00005f5f0000
def w125 : Nat := 0x7272727272727272
def w126 : Nat := 0xfa00fa00fa00fa
def w127 : Nat := 0xcececececececece
def w128 : Nat := 0xff0aff0aff0aff0a
def w129 : Nat := 0xd8d8d8d8d8d8d8d8
def w130 : Nat := 0xeeeecccceeeecccc
def w131 : Nat := 0x7474747474747474
def w132 : Nat := 0xfc00fc00fc00fc
def w133 : Nat := 0xb8b8b8b8b8b8b8b8
def w134 : Nat := 0x88f888f888f888f8
def w135 : Nat := 0xfafaaaaafafaaaaa
def w136 : Nat := 0xa0aaaaa0a0aaaaa
def w137 : Nat := 0x8f8f88888f8f8888
def w138 : Nat := 0xff0fff00ff0fff00
def w139 : Nat := 0x2e2e2e2e2e2e2e2e
def w140 : Nat := 0x3f3f00003f3f0000
def w141 : Nat := 0xe2e2e2e2e2e2e2e2
def w142 : Nat := 0xff0cff0cff0cff0c
def w143 : Nat := 0x5544554455445544
def w144 : Nat := 0x3333000033330000
def w145 : Nat := 0x3030f0f03030f0f0
def w146 : Nat := 0xffccff00ffccff00
def w147 : Nat := 0x1f1f00001f1f0000
def w148 : Nat := 0xe0e0e0e0e0e0e0e0
def w149 : Nat := 0xff0eff0eff0eff0e
def w150 : Nat := 0xe0e0e0e0e0e0e0e
def w151 : Nat := 0xe0e0eeeee0e0eeee
def w152 : Nat := 0xdfdf0000dfdf0000
def w153 : Nat := 0x2020202020202020
def w154 : Nat := 0xf200f200f200f2
def w155 : Nat := 0xff02ff02ff02ff02
def w156 : Nat := 0xfdfd0000fdfd0000
def w157 : Nat := 0x202020202020202
def w158 : Nat := 0x4444cccc4444cccc
def w159 : Nat := 0x2f2f22222f2f2222
def w160 : Nat := 0x2020222220202222
def w161 : Nat := 0xf400f400f400f4
def w162 : Nat := 0xf400f400f400f400
def w163 : Nat := 0xaaaa0000aaaa0000
def w164 : Nat := 0x4f4f44444f4f4444
def w165 : Nat := 0x32003200320032
def w166 : Nat := 0xfac8fac8fac8fac8
def w167 : Nat := 0xffceffceffceffce
def w168 : Nat := 0xdcdc0000dcdc0000
def w169 : Nat := 0xdcdc0000dcdc
def w170 : Nat := 0xddddccccddddcccc
def w171 : Nat := 0x3c3c3c3c3c3c3c3c
def w172 : Nat := 0xaeaeaeaeaeaeaeae
def w173 : Nat := 0xffffa2a2ffffa2a2
def w174 : Nat := 0xaaaa0000aaaa
def w175 : Nat := 0xffffaaaaffffaaaa
def w176 : Nat := 0xf5f4f5f4f5f4f5f4
def w177 : Nat := 0xeeeeaaaaeeeeaaaa
def w178 : Nat := 0x2222aaaa2222aaaa
def w179 : Nat := 0xf0f00000f0f0000
def w180 : Nat := 0xa0a0aaaaa0a0aaaa
def w181 : Nat := 0xf0c0ffccf0c0ffcc
def w182 : Nat := 0x3232222232322222
def w183 : Nat := 0xceceeeeececeeeee
def w184 : Nat := 0xa8a88888a8a88888
def w185 : Nat := 0xa2a22222a2a22222
def w186 : Nat := 0x2323222223232222
def w187 : Nat := 0x8a8a88888a8a8888
def w188 : Nat := 0xffcfffccffcfffcc
def w189 : Nat := 0x2a2a22222a2a2222
def w190 : Nat := 0x7070707070707070
def w191 : Nat := 0x5555000055550000
def w192 : Nat := 0xf0f00000f0f00000
def w193 : Nat := 0xeeee0000eeee0000
def w194 : Nat := 0x2222000022220000
def w195 : Nat := 0xc8c8c8c8c8c8c8c8
def w196 : Nat := 0x8888cccc8888cccc
def w197 : Nat := 0xbbbbaaaabbbbaaaa
def w198 : Nat := 0x8888aaaa8888aaaa
def w199 : Nat := 0xfcfcccccfcfccccc
def w200 : Nat := 0xc0ccccc0c0ccccc
def w201 : Nat := 0xc0c0ccccc0c0cccc
def w202 : Nat := 0xccc0ffc08800aa00
def w203 : Nat := 0xffc0ffc0aa00aa00
def w204 : Nat := 0xb3b38080b3b38080
def w205 : Nat := 0xd5d5d5d500000000
def w206 : Nat := 0xff80ff8000000000
def w207 : Nat := 0xb3008000b3008000
def w208 : Nat := 0x6a6a6a6a6a6a6a6a
def w209 : Nat := 0xccccffff48486a6a
def w210 : Nat := 0x48486a6a48486a6a
def w211 : Nat := 0xccccffff00000000
def w212 : Nat := 0xffc0ffc000000000
def w213 : Nat := 0x9595959500000000
def w214 : Nat := 0xb3808080b3808080
def w215 : Nat := 0xffffffff00000000
def w216 : Nat := 0xc8c8eaeac8c8eaea
def w217 : Nat := 0xcc00ff00cc00ff00
def w218 : Nat := 0xffd5ffd52a002a00
def w219 : Nat := 0xcc2aff2acc2aff2a
def w220 : Nat := 0xffffffff2a2a2a2a
def w221 : Nat := 0xccffffff082a2a2a
def w222 : Nat := 0xff2aff2aff2aff2a
def w223 : Nat := 0xccccffff08082a2a
def w224 : Nat := 0xccccffff40404040
def w225 : Nat := 0xf3f3c0c0f3f3c0c0
def w226 : Nat := 0xff40ff40ff40ff40
def w227 : Nat := 0xbf00bf00bf00bf00
def w228 : Nat := 0xbfbfbfbf00000000
def w229 : Nat := 0xf3c0c0c0f3c0c0c0
def w230 : Nat := 0x55ff55ff00000000
def w231 : Nat := 0x8080808080808080
def w232 : Nat := 0x7373404073734040
def w233 : Nat := 0xeac0eac0eac0eac0
def w234 : Nat := 0x40ea40ea40ea40ea
def w235 : Nat := 0xccccffff8800aa00
def w236 : Nat := 0xd5d5d5d580008000
def w237 : Nat := 0xea40ea40ea40ea40
def w238 : Nat := 0xffaaffaa00000000
def w239 : Nat := 0x3f2a3f2a3f2a3f2a
def w240 : Nat := 0xf300c000f300c000
def w241 : Nat := 0xc0eac0eac0eac0ea
def w242 : Nat := 0x33bb00aa33bb00aa
def w243 : Nat := 0xc0c0c0c040404040
def w244 : Nat := 0xd5d5d5d5c0c0c0c0
def w245 : Nat := 0xd5d5d5d540404040
def w246 : Nat := 0x33330000f3f3c0c0
def w247 : Nat := 0xb300b300b300b300
def w248 : Nat := 0xff80ff80ff80ff80
def w249 : Nat := 0xcc80ff80cc80ff80
def w250 : Nat := 0x4c007f004c007f00
def w251 : Nat := 0x7f007f007f007f00
def w252 : Nat := 0xffffffff6a6a6a6a
def w253 : Nat := 0x33ff000033ff0000
def w254 : Nat := 0x3300000033000000
def w255 : Nat := 0xffffffff33330000
def w256 : Nat := 0xccccffccccccffcc
def w257 : Nat := 0xccc0ffc0ccc0ffc0
def w258 : Nat := 0xea00ea00ea00ea00
def w259 : Nat := 0xea00ea00ea00ea
def w260 : Nat := 0x15ff15ff00000000
def w261 : Nat := 0x33fb00ea33fb00ea
def w262 : Nat := 0xea00eaeaeaeaea
def w263 : Nat := 0x33ff00ff33330000
def w264 : Nat := 0x4c407f404c407f40
def w265 : Nat := 0x7f407f407f407f40
def w266 : Nat := 0x8c80bf808c80bf80
def w267 : Nat := 0xbf80bf80bf80bf80
def w268 : Nat := 0xff08ff2aff08ff2a
def w269 : Nat := 0xf700d500f700d500
def w270 : Nat := 0xf7f7d5d500000000
def w271 : Nat := 0x8aa2aaa08aa2aaa
def w272 : Nat := 0x4cff7fff00000000
def w273 : Nat := 0xffb3ff8000000000
def w274 : Nat := 0xffaaffaaaaaaaaaa
def w275 : Nat := 0xaa00aaaaaaaaaa
def w276 : Nat := 0xffc0ffc0c0c0c0c0
def w277 : Nat := 0xc0eac0eaeaeaeaea
def w278 : Nat := 0x8c8cbfbf00000000
def w279 : Nat := 0xaa80aa80aa80aa80
def w280 : Nat := 0xb3bb80aab3bb80aa
def w281 : Nat := 0x80aa80aa80aa80aa
def w282 : Nat := 0xffc0ffc0ff00ff00
def w283 : Nat := 0xccccffffc800ea00
def w284 : Nat := 0xccccffff08002a00
def w285 : Nat := 0xd52ad52ad52ad52a
def w286 : Nat := 0x2a002a002a002a00
def w287 : Nat := 0xcc08ff2acc08ff2a
def w288 : Nat := 0x2a002a002a002a
def w289 : Nat := 0xd500d500d500d500
def w290 : Nat := 0xd5d5d5d52a2a2a2a
def w291 : Nat := 0x2a2a2a2a00000000
def w292 : Nat := 0x4040404040404040
def w293 : Nat := 0x3b3b2a2a3b3b2a2a
def w294 : Nat := 0xc4c4d5d500000000
def w295 : Nat := 0xccccffcc08082a08
def w296 : Nat := 0xf7f7d5d533330000
def w297 : Nat := 0xffeaffea2a2a2a2a
def w298 : Nat := 0x8c88bfaa8c88bfaa
def w299 : Nat := 0x8c00bf008c00bf00
def w300 : Nat := 0xcc40ff40cc40ff40
def w301 : Nat := 0xffffffff40404040
def w302 : Nat := 0x7340404073404040
def w303 : Nat := 0x7300400073004000
def w304 : Nat := 0x8cffbfff00000000
def w305 : Nat := 0xff8cffbf00000000
def w306 : Nat := 0xcc03fc00cc03fc0
def w307 : Nat := 0x3fc03fc03fc03fc0
def w308 : Nat := 0x5540554055405540
def w309 : Nat := 0xaa2aaa2aaa2aaa2a
def w310 : Nat := 0xccccffff8808aa2a
def w311 : Nat := 0x8c88bfaa00000000
def w312 : Nat := 0x2a2a2a2aaaaaaaaa
def w313 : Nat := 0xccccffff8888aaaa
def w314 : Nat := 0xff00ff00aa00aa00
def w315 : Nat := 0x5555555540404040
def w316 : Nat := 0x55aa55aa
def w317 : Nat := 0xcc88ffaacc88ffaa
def w318 : Nat := 0x40c040c040c040c0
def w319 : Nat := 0xffffffffaa00aa00
def w320 : Nat := 0x7f2a7f2a7f2a7f2a
def w321 : Nat := 0xd580d580d580d580
def w322 : Nat := 0xffaaffaa
def w323 : Nat := 0xf3b3c080f3b3c080
def w324 : Nat := 0xc083f2a0c083f2a
def w325 : Nat := 0xd5c0d5c0d5c0d5c0
def w326 : Nat := 0xf3fbc0eaf3fbc0ea
def w327 : Nat := 0xc040c040c040c040
def w328 : Nat := 0xf373c040f373c040
def w329 : Nat := 0xd5c0d5c000000000
def w330 : Nat := 0xeaeaeaeac0c0c0c0
def w331 : Nat := 0x40404040c0c0c0c0
def w332 : Nat := 0x73734040f3f3c0c0
def w333 : Nat := 0xaaaaaaaa00000000
def w334 : Nat := 0xeaeaeaea40404040
def w335 : Nat := 0xaaaaaaaa
def w336 : Nat := 0xc0c0c0c0
def w337 : Nat := 0xb3b38080f3f3c0c0
def w338 : Nat := 0xd5d5d5d580808080
def w339 : Nat := 0x5555555500000000
def w340 : Nat := 0xffffc0c0ffffc0c0
def w341 : Nat := 0xffff8080ffff8080
def w342 : Nat := 0x7f7f00007f7f0000
def w343 : Nat := 0xcc00cc00cc00cc00
def w344 : Nat := 0xffffccccffffcccc
def w345 : Nat := 0xff000000ff000000
def w346 : Nat := 0xff000000ff00
def w347 : Nat := 0xeaeaeaea00000000
def w348 : Nat := 0xff00ff0000000000
def w349 : Nat := 0xff00ff00000000
def w350 : Nat := 0x8082a2a08082a2a
def w351 : Nat := 0xffb3ff80ffb3ff80
def w352 : Nat := 0xb3008000b30080
def w353 : Nat := 0xb3b3808000000000
def w354 : Nat := 0x4c4c7f7f00000000
def w355 : Nat := 0xff80ff8080808080
def w356 : Nat := 0x2aea2aea2aea2aea
def w357 : Nat := 0xffffffffc000c000
def w358 : Nat := 0x3fff3fff00000000
def w359 : Nat := 0xf333c000f333c000
def w360 : Nat := 0xffc0ffc0
def w361 : Nat := 0xea2aea2aea2aea2a
def w362 : Nat := 0x33f300c033f300c0
def w363 : Nat := 0x2a2a2a2aeaeaeaea
def w364 : Nat := 0x3f003f00ff00ff00
def w365 : Nat := 0xf3f3c0c033330000
def w366 : Nat := 0xaaaaaaaa80808080
def w367 : Nat := 0xeaeaeaea2a2a2a2a
def w368 : Nat := 0xffffffffea00ea00
def w369 : Nat := 0xccccffffcc00ff00
def w370 : Nat := 0xaaaaaaaaaa00aa00
def w371 : Nat := 0xc0c0c0c0c000c000
def w372 : Nat := 0x3f3f3f3f3f003f00
def w373 : Nat := 0xeaeaeaeaea00ea00
def w374 : Nat := 0xffffffff2a002a00
def w375 : Nat := 0xd5ffd5ff00000000
def w376 : Nat := 0xffffffff002a002a
def w377 : Nat := 0xffd5ffd500000000
def w378 : Nat := 0x333b002a333b002a
def w379 : Nat := 0x3f3f0c0c3f3f0c0c
def w380 : Nat := 0x3333000022220000
def w381 : Nat := 0xffffffff3b3b2a2a
def w382 : Nat := 0x33330000f7f70000
def w383 : Nat := 0xffff00002a2a
def w384 : Nat := 0xcccccccc08080808
def w385 : Nat := 0xccccffffcccceeee
def w386 : Nat := 0xc0c0c0c0eaeaeaea
def w387 : Nat := 0x2a2a2a2a
def w388 : Nat := 0xff00ff00aa00aa
def w389 : Nat := 0xbfaabfaabfaabfaa
def w390 : Nat := 0xff2aff2a2a2a2a2a
def w391 : Nat := 0x2a002a2a2a2a2a
def w392 : Nat := 0xc000c0c0c0c0c0
def w393 : Nat := 0x2a2a2a2a2a002a00
def w394 : Nat := 0xd5d5d5d5d500d500
def w395 : Nat := 0x5555555555005500
def w396 : Nat := 0x7300730073007300
def w397 : Nat := 0x7340734073407340
def w398 : Nat := 0xff400000ff400000
def w399 : Nat := 0xbf000000bf000000
def w400 : Nat := 0xff404040ff404040
def w401 : Nat := 0xffc0ffc040404040
def w402 : Nat := 0xff73ff40ff73ff40
def w403 : Nat := 0x73004000730040
def w404 : Nat := 0x7373404000000000
def w405 : Nat := 0xffffffff73734040
def w406 : Nat := 0xff40ff4040404040
def w407 : Nat := 0x2aaa2aaa2aaa2aaa
def w408 : Nat := 0xaaeaaaeaaaeaaaea
def w409 : Nat := 0xffffffffaa2aaa2a
def w410 : Nat := 0xeaeaeaeaaaaaaaaa
def w411 : Nat := 0xffffffffaaaaaaaa
def w412 : Nat := 0xffffffffc0c0c0c0
def w413 : Nat := 0x8c8cbfbf8888aaaa
def w414 : Nat := 0xcc88ffaa8888aaaa
def w415 : Nat := 0x3f2a3f2a2a2a2a2a
def w416 : Nat := 0xaa80aa8080808080
def w417 : Nat := 0xaa2aaa2a2a2a2a2a
def w418 : Nat := 0x7788778877887788
def w419 : Nat := 0xff88ff8800000000
def w420 : Nat := 0xffaaffaaaa00aa00
def w421 : Nat := 0x4488448844884488
def w422 : Nat := 0x50a050a050a050a0
def w423 : Nat := 0xc080c080c080c080
def w424 : Nat := 0xd5c0d5c0
def w425 : Nat := 0x80c080c080c080c0
def w426 : Nat := 0x80808080c0c0c0c0
def w427 : Nat := 0xc000c000c000c000
def w428 : Nat := 0xc000c000c000c0
def w429 : Nat := 0xc0c0c0c000000000
def w430 : Nat := 0x3f3f3f3f00000000
def w431 : Nat := 0xeaeaeaea
def w432 : Nat := 0xffffffffff00ff00
def w433 : Nat := 0xff00ff00
def w434 : Nat := 0xcccccccccc00cc00
def w435 : Nat := 0xcc00cc00cccccccc
def w436 : Nat := 0x3333333322222222
def w437 : Nat := 0xffff00002a2a0000
def w438 : Nat := 0xcccccccc88888888
def w439 : Nat := 0xeaaaeaaaeaaaeaaa
def w440 : Nat := 0x4c444c444c444c44
def w441 : Nat := 0xbfbfbfbfaaaaaaaa
def w442 : Nat := 0x80808080aaaaaaaa
def w443 : Nat := 0xcc88cc8888888888
def w444 : Nat := 0x2a3f2a3f2a2a2a2a
def w445 : Nat := 0xeac0eac0eaeaeaea
def w446 : Nat := 0x80aa80aa80808080
def w447 : Nat := 0x2aaa2aaa2a2a2a2a
def w448 : Nat := 0x44cc44cc44cc44cc
def w449 : Nat := 0x77ff77ff00000000
def w450 : Nat := 0x8800880088008800
def w451 : Nat := 0x44444444cccccccc
def w452 : Nat := 0xff88ff88ff00ff00
def w453 : Nat := 0x77007700ff00ff00
def w454 : Nat := 0x7777777700000000
def w455 : Nat := 0xff88ff8888888888
def w456 : Nat := 0x88008888888888
def w457 : Nat := 0xbbbbbbbb00000000
def w458 : Nat := 0xff44ff4444444444
def w459 : Nat := 0xaaffaaffaaaaaaaa
def w460 : Nat := 0xaa00aa00aaaaaaaa
def w461 : Nat := 0xc0ffc0ffc0c0c0c0
def w462 : Nat := 0xc000c000c0c0c0c0
def w463 : Nat := 0xcc44cc4444444444
def w464 : Nat := 0x88cc88cc88888888
def w465 : Nat := 0x44cc44cc44444444
def w466 : Nat := 0x8888888800000000
def w467 : Nat := 0x4400440044004400
def w468 : Nat := 0x88cc88cc88cc88cc
def w469 : Nat := 0x88888888cccccccc
def w470 : Nat := 0xeeaaeeaaeeaaeeaa
def w471 : Nat := 0x22aa22aa22aa22aa
def w472 : Nat := 0xaaeeaaeeaaeeaaee
def w473 : Nat := 0xeeeeeeeeaaaaaaaa
def w474 : Nat := 0x22222222aaaaaaaa
def w475 : Nat := 0xcc00cccccccccc
def w476 : Nat := 0xcccccccc00000000

def s0_T : Nat := 0x6a6a6a6a6a6a6a6a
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
def s0_PM : List Nat := [0x2,0x8,0x20,0x40]
def s0_QM : List Nat := [0x1,0x4,0x10,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w0,w1,w3],[w0,w1],[w4,w0,w2],[w5,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0x0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x6e6e6e6e6e6e6e6e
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
def s1_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s1_QM : List Nat := [0x1,0x10,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w6],[w7,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w0,w2],[w9,w0,w2],[w0,w1,w2],[w4,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x4848484848484848
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x8,0x40]
def s2_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w10,w1],[w4,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w10,w2,w3],[w11,w2,w3],[w0,w1,w2],[w4,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 4 [0x1010]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x4e4e4e4e4e4e4e4e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4,0x8,0x40]
def s3_QM : List Nat := [0x1,0x10,0x20,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x4646464646464646
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x40]
def s4_QM : List Nat := [0x1,0x8,0x10,0x20,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w12],[w13,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w8,w0,w2],[w9,w0,w2],[w0,w2,w14],[w5,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0xd8d8d8d8d8d8d8d8
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x8,0x10,0x40,0x80]
def s5_QM : List Nat := [0x1,0x2,0x4,0x20]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x7676767676767676
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s6_QM : List Nat := [0x1,0x8,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w15],[w16,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w2,w17],[w18,w0,w2],[w0,w2,w14],[w5,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0xcacacacacacacaca
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x40,0x80]
def s7_QM : List Nat := [0x1,0x4,0x10,0x20]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0xb8b8b8b8b8b8b8b8
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x8,0x10,0x20,0x80]
def s8_QM : List Nat := [0x1,0x2,0x4,0x40]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x2e2e2e2e2e2e2e2e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x4,0x8,0x20]
def s9_QM : List Nat := [0x1,0x10,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x6aea6aea6aea6aea
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000]
def s10_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x1000,0x8000]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x8e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 0x48ea48ea48ea48ea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,11,14],[0,2,4,8,9,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x800,0x4000]
def s11_QM : List Nat := [0x1,0x4,0x10,0x100,0x200,0x400,0x1000,0x2000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s11_d_3 : List (List Nat) := [[w20,w0,w3,w19],[w0,w21,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w8,w0,w2,w3,w19],[w18,w0,w2,w3,w19],[w22,w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 8 [0x44003021]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 14 [0x3e11e06035521e1,0x5e]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x486a486a486a486a
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(0,1,2)]),(1,[(0,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,11,14],[0,2,4,7,8,9,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x8,0x20,0x40,0x800,0x4000]
def s12_QM : List Nat := [0x1,0x4,0x10,0x80,0x100,0x200,0x400,0x1000,0x2000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,5,7,1,9,6,8,3,4]]
def s12_d_2 : List (List Nat) := [[w23,w10,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0x2]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w10,w0,w1,w19],[w0,w2,w24,w19],[w25,w0,w1,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 3 [0x232]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w10,w0,w2,w3,w19],[w25,w0,w2,w3,w19],[w0,w1,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 21 [0x6116253540713904,0xe2622]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 19 [0xe151041e01e18783,0x4e04001]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x4e6e4e6e4e6e4e6e
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,9,10,11,14],[0,4,7,8,12,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x200,0x400,0x800,0x4000]
def s13_QM : List Nat := [0x1,0x10,0x80,0x100,0x1000,0x2000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0xd080d080d080d080
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[7,12,14,15],[0,1,2,3,4,5,6,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x80,0x1000,0x4000,0x8000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x2000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x7f6a7f6a7f6a7f6a
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,8,9,10,11,12,13,14],[0,2,4,7,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s15_QM : List Nat := [0x1,0x4,0x10,0x80,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x4e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x4c6a4c6a4c6a4c6a
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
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
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(1,0,2)]),(1,[(2,0,2)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,10,11,14],[0,2,4,7,8,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x8,0x20,0x40,0x400,0x800,0x4000]
def s16_QM : List Nat := [0x1,0x4,0x10,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,3,0,7,4,5,13,10,11,8,12,6,9,15,16],[18,14,17,19,20,21,22,26,27,28,31,32,33,23,24,25],[29,30,34,35,36,37,38,39,40,41,42,43,44]]
def s16_d_3 : List (List Nat) := [[w0,w1,w26,w19],[w0,w1,w27,w19],[w28,w0,w2,w29],[w0,w1,w30,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x4]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w10,w0,w2,w3,w31],[w0,w2,w3,w19,w31],[w0,w2,w3,w31],[w32,w0,w2,w3,w19],[w33,w10,w0,w2,w3],[w10,w2,w3,w19,w34],[w23,w10,w2,w3,w19],[w0,w2,w3,w19,w35],[w23,w11,w2,w3,w19],[w20,w0,w2,w3,w19],[w0,w2,w3,w19,w36],[w8,w2,w3,w19,w34],[w23,w8,w2,w3,w19],[w37,w0,w2,w3,w19],[w0,w2,w3,w19,w38],[w0,w2,w3,w38],[w23,w18,w2,w3,w19],[w0,w1,w2,w19,w34],[w4,w0,w2,w19,w34],[w0,w26,w2,w3,w19],[w0,w27,w2,w3,w19],[w23,w0,w1,w2,w19],[w23,w4,w0,w2,w19],[w23,w39,w0,w2,w3],[w28,w0,w2,w3,w19],[w0,w2,w3,w19,w29],[w0,w2,w3,w29],[w0,w1,w2,w40,w19],[w28,w0,w1,w2,w19],[w0,w1,w2,w19,w29],[w0,w1,w2,w29],[w41,w0,w1,w2],[w42,w0,w2,w3,w19],[w43,w0,w2,w3,w19],[w0,w44,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 61 [0x252201b320331e63,0x41149198618631b,0xe40b2424aa2a214,0x4421e4742a20b210,0x202b2]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 35 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := [[w10,w0,w2,w3,w19],[w11,w0,w2,w3,w19],[w8,w0,w2,w3,w19],[w18,w0,w2,w3,w19],[w0,w2,w3,w19,w34],[w23,w0,w2,w3,w19],[w0,w1,w2,w3,w19],[w0,w1,w2,w19],[w4,w0,w2,w19],[w39,w0,w2,w3,w19],[w45,w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 35) (nx := s16_x_4) (decHints s16_P 237 [0x6b70b98320021511,0x2151e14b3b50e133,0x15b50e15357b3200,0x329b3028b112001,0x112002002bbab20e,0x233224c3c23022c,0x5335ab53b02cb50e,0x21515c36ebdb0e3,0x520026c117335302,0xcfb3353cbbb5b4b3,0x200227c5231b1c30,0xe033229c8c230100,0xe12bcac202021412,0x2dccc20e04fbdb41,0x11e013e01e141ec4,0x5571e12b0ceb2b1e,0x3111c331200233fc,0x331d1120d252331,0x330302023]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 11 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 11) (nx := s16_x_5) (decHints s16_P 26 [0xb33b6b37000b9118,0xb0338b1315b007b4,0x39]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 0xb380b380b380b380
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,8,9,12,13,15],[0,1,2,3,4,5,6,10,11,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x80,0x100,0x200,0x1000,0x2000,0x8000]
def s17_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x400,0x800,0x4000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0xcafacafacafacafa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,11,14,15],[0,2,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x200,0x800,0x4000,0x8000]
def s18_QM : List Nat := [0x1,0x4,0x100,0x400,0x1000,0x2000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0x4676467646764676
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],true) := mkSlice (w := 4) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],true),(0x3333333333333333,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[(3,0,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,5,6,9,10,14],[0,3,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x4,0x10,0x20,0x40,0x200,0x400,0x4000]
def s19_QM : List Nat := [0x1,0x8,0x80,0x100,0x800,0x1000,0x2000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,3,8,9,10,11,1,6,7,4,5,12,13,14]]
def s19_d_1 : List (List Nat) := [[w16,w46],[w13,w47],[w48,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_1 : LevelN true s19_T 1 s19_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 0) rfl rfl (by decide +kernel)
def s19_x_1 := toC16 s19_d_1
theorem s19_n_1 : 3 = s19_d_1.length := rfl
def s19_d_2 : List (List Nat) := [[w16,w2,w49],[w45,w13,w2],[w50,w16,w2],[w51,w13,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 3) (nx := s19_x_1) (decHints s19_P 6 [0x453543]) s19_cfg s19_l_1 s19_n_1 rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 4 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w16,w2,w3,w19],[w13,w2,w3,w19],[w5,w16,w2,w19],[w5,w13,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 4) (nx := s19_x_2) (decHints s19_P 4 [0x6543]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w2,w52,w3,w19],[w25,w0,w2,w3,w19],[w8,w0,w2,w3,w19],[w18,w0,w2,w3,w19],[w0,w2,w14,w19],[w5,w0,w2,w3,w19],[w5,w0,w2,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 23 [0x98170431122120ba,0x22981165]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 7 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 7) (nx := s19_x_4) (decHints s19_P 23 [0x11b121e061152432,0x74e07003b2b]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 0xa8f8a8f8a8f8a8f8
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,6,7,11,13,15],[0,1,2,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x8,0x10,0x20,0x40,0x80,0x800,0x2000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x100,0x200,0x400,0x1000,0x4000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 0xd888d888d888d888
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,7,11,12,14,15],[0,1,2,4,5,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x8,0x80,0x800,0x1000,0x4000,0x8000]
def s21_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x2000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x766e766e766e766e
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,9,10,12,13,14],[0,4,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x200,0x400,0x1000,0x2000,0x4000]
def s22_QM : List Nat := [0x1,0x10,0x80,0x100,0x800,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,3,2,4,6,11,12,5,7,9,10,13,14,8,15],[16,19,20,17,18,21,22,23,24]]
def s22_d_3 : List (List Nat) := [[w10,w52,w3,w19],[w53,w0,w3,w19],[w53,w2,w3,w19],[w53,w10,w3,w19],[w53,w52,w3,w19],[w0,w2,w54,w55],[w0,w2,w56,w54],[w0,w2,w24,w55],[w0,w2,w24,w56],[w0,w2,w57,w35],[w0,w58,w2,w57],[w0,w59,w2,w35],[w0,w59,w58,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 13 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w25,w10,w2,w3,w19],[w25,w0,w2,w3,w19],[w11,w10,w0,w3,w19],[w11,w0,w2,w3,w19],[w10,w0,w52,w3,w19],[w10,w2,w52,w3,w19],[w10,w52,w3,w19],[w25,w0,w52,w3,w19],[w11,w2,w52,w3,w19],[w10,w0,w2,w3,w19],[w0,w2,w52,w3,w19],[w25,w0,w2,w54,w19],[w25,w0,w2,w24,w19],[w25,w0,w2,w3,w55],[w25,w0,w2,w56,w3],[w25,w11,w0,w3,w19],[w25,w11,w2,w3,w19],[w11,w0,w2,w57,w19],[w11,w0,w59,w2,w19],[w11,w0,w2,w3,w35],[w11,w0,w58,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 13) (nx := s22_x_3) (decHints s22_P 48 [0xb958013240013240,0x6a7620ba34404043,0xb4b22b1b35870b10,0x5b2b104b1b5]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 21 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w10,w0,w2,w3,w19],[w0,w2,w52,w3,w19],[w25,w0,w2,w3,w19],[w11,w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 21) (nx := s22_x_4) (decHints s22_P 78 [0xba3b011032239584,0x236879760ba3b540,0x24b32b61b4011032,0x9b0e18b0335b0e,0x2ab31b52b77b6b64,0xdb0e1cb033bb0e,0x7b6b75]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 4 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 24 [0x3223011032239584,0x1100110]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 0x4c484c484c484c48
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,10,11,14],[0,1,2,4,5,7,8,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x8,0x40,0x400,0x800,0x4000]
def s23_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0xca8aca8aca8aca8a
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,7,9,11,14,15],[0,2,4,5,6,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x8,0x80,0x200,0x800,0x4000,0x8000]
def s24_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x400,0x1000,0x2000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 0x464e464e464e464e
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,6,9,10,14],[0,4,5,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x2,0x4,0x8,0x40,0x200,0x400,0x4000]
def s25_QM : List Nat := [0x1,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 0xd8d0d8d0d8d0d8d0
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,6,7,11,12,14,15],[0,1,2,3,5,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x10,0x40,0x80,0x800,0x1000,0x4000,0x8000]
def s26_QM : List Nat := [0x1,0x2,0x4,0x8,0x20,0x100,0x200,0x400,0x2000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0x4746474647464746
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,6,8,9,10,14],[0,3,4,5,7,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x2,0x4,0x40,0x100,0x200,0x400,0x4000]
def s27_QM : List Nat := [0x1,0x8,0x10,0x20,0x80,0x800,0x1000,0x2000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0xaf88af88af88af88
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,7,8,9,10,11,13,15],[0,1,2,4,5,6,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x1000,0x4000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 0x2e2a2e2a2e2a2e2a
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,9,10,11,13],[0,2,4,6,7,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x8,0x20,0x200,0x400,0x800,0x2000]
def s29_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x1000,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0xeac8eac8eac8eac8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x400,0x1000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 0x48ea6aea48ea6aea
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11,13,14,17,19,21,22,23,27,30],[0,2,4,8,10,12,15,16,18,20,24,25,26,28,29,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x40000000]
def s31_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x1000,0x8000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x80000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x20fe0]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 0x4c6a7f6a4c6a7f6a
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s32_B s16_B s16_L (by decide +kernel)
def s32_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,6,8,9,10,11,12,13,14,17,19,21,22,26,27,30],[0,2,4,7,15,16,18,20,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x2,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000,0x4000000,0x8000000,0x40000000]
def s32_QM : List Nat := [0x1,0x4,0x10,0x80,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_7 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x1cfe0]) s32_cfg (LevelN_nil true s32_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 0x7f6a6aea7f6a6aea
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false) := mkSlice (w := 4) s33_B s22_B s22_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,6,7,9,11,13,14,17,19,21,22,24,25,26,27,28,29,30],[0,2,4,8,10,12,15,16,18,20,23,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s33_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x1000,0x8000,0x10000,0x40000,0x100000,0x800000,0x80000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x1bfe0]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 0x4c6a48ea4c6a48ea
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xffff0000ffff0000,7,[0,1,2,3],false) := mkSlice (w := 16) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s34_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s34_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkSlice (w := 10) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (0xf0f00000f0f00000,4,[0,1,3],false) := mkSlice (w := 20) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (0xcccc0000cccc,4,[0,2,3],false) := mkSlice (w := 2) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (0xaaaa0000aaaa0000,3,[1,2,3],true) := mkSlice (w := 17) s34_B s5_B s5_L (by decide +kernel)
def s34_Z : List SliceD := [(0xffff0000ffff0000,7,[0,1,2,3],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xff000000ff00,4,[0,1,2],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xcccc0000cccc,4,[0,2,3],false),(0xf000f000f000f0,4,[0,1,4],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0xaaaa0000aaaa0000,3,[1,2,3],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(0,0,1)]),(1,[(0,0,1),(3,0,1)]),(0,[(3,0,2)]),(2,[(0,0,2)]),(1,[(1,0,1),(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1),(2,0,1)]),(1,[(3,0,1)]),(12,[(2,0,2)]),(9,[(2,1,2)]),(14,[(0,0,2)]),(2,[(3,0,2)]),(2,[(0,0,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,5,6,7,11,14,17,19,21,22,26,27,30],[0,2,4,8,9,10,12,13,15,16,18,20,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x800,0x4000,0x20000,0x80000,0x200000,0x400000,0x4000000,0x8000000,0x40000000]
def s34_QM : List Nat := [0x1,0x4,0x10,0x100,0x200,0x400,0x1000,0x2000,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 31 31 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[3,4,5,8,6,9,0,7,10,1,14,2,12,11,17,15],[31,25,18,23,37,21,19,32,33,34,35,36,20,38,39,43],[22,26,28,24,40,41,42,27,44,47,48,13,29,30,16,45],[46,49,50,51,52,53,54,55]]
def s34_d_3 : List (List Nat) := [[w61,w0,w62,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 1 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w61,w0,w2,w19,w60],[w63,w0,w2,w19,w60],[w64,w65,w0,w2,w19],[w64,w0,w62,w2,w19],[w0,w66,w2,w3,w38],[w0,w2,w67,w3,w38],[w68,w0,w21,w2,w3],[w0,w21,w2,w67,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 1) (nx := s34_x_3) (decHints s34_P 3 [0x6c5b5b]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 8 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w64,w8,w0,w2,w19,w60],[w64,w0,w2,w19,w60],[w0,w2,w3,w19,w38,w69],[w37,w0,w2,w3,w38,w60],[w0,w2,w3,w38,w69],[w4,w18,w0,w2,w38,w60],[w18,w0,w62,w2,w3,w38],[w37,w0,w21,w2,w3,w60],[w0,w21,w70,w2,w3],[w18,w0,w21,w62,w2,w3],[w37,w0,w70,w2,w3,w19],[w4,w18,w0,w70,w2,w19],[w71,w0,w2,w3,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 8) (nx := s34_x_4) (decHints s34_P 45 [0x4b581bebdb1bcb5b,0xccc6c34bfb6c4744,0x7c44b9b42b9b3350,0xc1b44b1b60b9b2c5,0x1e32b57cc]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 13 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w18,w8,w0,w2,w19,w60],[w8,w0,w2,w3,w19,w36,w60],[w8,w0,w2,w17,w19,w60],[w8,w0,w2,w3,w19,w34,w60],[w23,w8,w0,w2,w3,w19,w60],[w9,w18,w0,w2,w19,w60],[w18,w0,w2,w3,w19,w38,w60],[w18,w0,w2,w3,w38,w60],[w0,w2,w3,w38,w60],[w18,w0,w21,w2,w3,w60],[w0,w21,w2,w3,w60],[w18,w0,w70,w2,w3,w19],[w23,w18,w0,w2,w3,w19,w60],[w22,w0,w2,w3,w34,w60],[w0,w2,w72,w3,w19,w60],[w0,w2,w73,w3,w19,w60],[w23,w74,w0,w2,w3,w60],[w23,w75,w0,w2,w3,w60],[w0,w2,w3,w76,w19,w60],[w77,w0,w2,w3,w19,w60],[w78,w0,w2,w3,w19,w60],[w79,w0,w2,w3,w19,w60],[w0,w30,w3,w19,w60],[w0,w80,w2,w3,w19,w60],[w81,w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 13) (nx := s34_x_5) (decHints s34_P 507 [0x7b4111e47b411611,0xbab111b1c2044b7b,0x1aba714ab7cb15ba,0x4120101b1c7a1bab,0x71e18c141cb71a20,0x5db2a041b8c1e78c,0x4b442a0e4eb48474,0xb9b0c447445544fb,0x75751e04a7478784,0x1e0581e51e041e84,0xc4340a4741e05454,0x443c4b442b2b1e42,0x473731e24b9ca447,0x1e349e272b72b4a7,0x61b4742b42b43e34,0xc7c44551e4ac40d4,0xb20abc44b1d47443,0xe300e24c020052,0x472121002d50a033,0xb660b3e085849894,0x5849894a41212000,0xb0b40e640b044e08,0x200204c205440e00,0x4020201e373522a3,0xe24474e352003227,0x11010339790e31,0x1103993220b660b1,0x244330b660b10010,0x1e18998002a1e32,0x851800110b660b1e,0xb072e01e1899700,0x2e85180e07110b66,0x1e1811e51e0a01e1,0xe01e13e0581e51e0,0x932b727221173111,0xb720700e2100179,0x931133130b66760b,0xb660b2002100139,0x33132b2b221133]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 25 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w8,w0,w2,w3,w19,w60],[w0,w2,w3,w17,w19,w60],[w9,w0,w2,w3,w19,w60],[w18,w0,w2,w3,w19,w60],[w22,w0,w2,w3,w19,w60],[w0,w2,w3,w19,w34,w60],[w23,w0,w2,w3,w19,w60],[w74,w0,w2,w3,w19,w60],[w0,w2,w49,w3,w19,w60],[w0,w2,w3,w19,w82,w60],[w45,w0,w2,w3,w19,w60],[w75,w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 25) (nx := s34_x_6) (decHints s34_P 768 [0x43b3b9493b3b40e1,0xb42a040cb24bb5b,0xdb11e3b0b4b6461b,0x1b1cafbeba5b40e1,0xb3ba43b113b41c1b,0x143b3b1b1b3b3ba3,0x75c1c1b1ba141414,0x7a7a1bb3e1db17ab,0x915c2e15c171b71b,0x11e1b5c1b1ea90e1,0x61610b0e1010129e,0x190e13b111e1b0b1,0x10b1210103e18b19,0x11e8b0b0b1161661,0x18b11e1b1ea10c2e,0x5e11e1b8b1b1ea1e,0xb9497b6b40e11e1b,0xc02c9b243b5b46b6,0xbb1b0b4ac29ca043,0xb76b0b0bbc4b6466,0x74c7a10c0e15b477,0xba46b116b471b73d,0x7bbb1b1b6bbba6b7,0xbb1b1ba14141414,0x1210e2329290e20e,0xb226266220b1e2a2,0x20e0dc01ea1e30b0,0x2300223e352b2b52,0x252b2b5220a023e3,0xa7eb8737882b0202,0x3887575023e0dc07,0x35590e09082e0388,0x1e512e04d2e0385,0xb06600600b0b6e,0xe010e0809090e020,0x80b060600b1e05d0,0xec2e04caafb88338,0x51e0803883881e50,0x501e5fc2e038535,0x1210e2329290e24e,0x730b262620b1e2a2,0x750ec0e0227a7a73,0x23e320023e372b,0xe21e3020252b2b52,0x20024114227d26d0,0x34923290e252b2b5,0xe10e03e320024311,0xb0b226266220b20,0x802021414110e010,0x2e08d2e0a01e1833,0xd082e01e1811e59d,0x3853559090e090a,0xb0b6e01e1013e01,0xe0a0e00b0660060,0xb1e0200809090e0a,0x411483380b060600,0x51e04811841e51e0,0xe01414012e038535,0x190e1cd0e1bd0e11,0x61610b12110e0319,0x2fc00221e11e30b1,0x320021e13152b2b5,0x2021e1010e0113e]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 12 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 12) (nx := s34_x_7) (decHints s34_P 24 [0xb0cfbebdbcb5b1e9,0x3c1e6967e91e62c9,0x5e6bcac9c]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 0x4c7f486a4c7f486a
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
def s35_Z : List SliceD := [(0xffff0000ffff,6,[0,1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,5,6,11,14,16,17,18,19,20,21,22,26,27,30],[0,2,4,7,8,9,10,12,13,15,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x8,0x20,0x40,0x800,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x40000000]
def s35_QM : List Nat := [0x1,0x4,0x10,0x80,0x100,0x200,0x400,0x1000,0x2000,0x8000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x80000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_6 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1cfe0]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def s36_T : Nat := 0xcafa8aaacafa8aaa
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,9,13),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s36_B s18_B s18_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,7,9,11,15,17,19,20,21,22,23,25,27,30,31],[0,2,4,6,8,10,12,13,14,16,18,24,26,28,29])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x800,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x40000000,0x80000000]
def s36_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0x0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 0x46764e6e46764e6e
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s37_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s37_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s37_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s37_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s37_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (0xf000f000f000f00,4,[0,1,4],false) := mkSlice (w := 8) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (0xff000000ff000000,4,[0,1,2],false) := mkSlice (w := 24) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_12 : SliceProp true s37_R s37_T (0xf0f00000f0f0,4,[0,1,3],false) := mkSlice (w := 4) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_13 : SliceProp true s37_R s37_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s37_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_14 : SliceProp true s37_R s37_T (0xff000000ff00,3,[0,1,2],false) := mkSlice (w := 8) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_15 : SliceProp true s37_R s37_T (0xf0f00000f0f00000,3,[0,1,3],true) := mkSlice (w := 20) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_16 : SliceProp true s37_R s37_T (0x3333000033330000,3,[0,2,3],false) := mkSlice (w := 16) s37_B s9_B s9_L (by decide +kernel)
def s37_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xf000f000f000f0,4,[0,1,4],false),(0xff000000ff,4,[0,1,2],false),(0xf000f000f000f00,4,[0,1,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0xf0f00000f0f0,4,[0,1,3],false),(0xf000f000f000f,4,[0,1,4],false),(0xff000000ff00,3,[0,1,2],false),(0xf0f00000f0f00000,3,[0,1,3],true),(0x3333000033330000,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_16
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(2,0,1)]),(0,[(2,0,1),(0,0,1)]),(0,[(3,0,1),(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,1),(1,0,1)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1),(1,0,1)]),(0,[(3,0,1),(1,0,1)]),(9,[(0,1,2)]),(12,[(1,1,2)]),(0,[(2,0,1),(3,0,1)]),(1,[(0,0,2)]),(1,[(2,2,3),(0,0,2)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(12,[(3,1,2)]),(9,[(0,0,2)]),(1,[(1,1,2)]),(11,[(2,0,2)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,6,9,10,11,14,17,18,20,21,22,25,26,30],[0,4,7,8,12,13,15,16,19,23,24,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x200,0x400,0x800,0x4000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x4000000,0x40000000]
def s37_QM : List Nat := [0x1,0x10,0x80,0x100,0x1000,0x2000,0x8000,0x10000,0x80000,0x800000,0x1000000,0x8000000,0x10000000,0x20000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 39 39 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[4,9,2,5,7,3,1,8,0,6,12,11,16,17,10,15],[22,14,24,19,18,13,41,29,21,20,40,25,39,31,48,56],[61,74,23,53,57,89,43,44,52,60,62,63,64,77,86,90],[96,106,47,55,58,59,65,70,72,78,98,104,34,28,42,49],[51,54,66,69,71,32,35,76,79,80,81,84,85,87,88,92],[93,95,99,100,101,102,103,105,107,36,45,46,50,67,68,73],[75,82,91,94,97,37,108,124,125,132,133,159,172,180,191,83],[111,112,120,121,123,127,137,140,141,143,146,154,161,163,166,168],[169,171,33,175,176,178,189,226,247,266,109,110,113,114,115,116],[118,119,122,126,128,129,131,134,136,138,142,144,145,147,148,149],[151,152,153,155,156,157,158,30,162,164,165,167,170,173,174,177],[179,181,182,183,184,185,186,187,190,192,194,204,220,222,223,38],[26,117,130,135,139,150,160,188,193,195,197,198,201,202,203,206],[207,208,211,212,215,217,218,219,221,224,225,227,229,230,232,233],[234,235,236,237,238,240,241,243,244,246,251,252,253,254,255,256],[257,258,259,261,262,271,272,273,274,275,276,277,27,196,199,200],[205,209,210,213,214,216,228,231,239,242,245]]
def s37_d_3 : List (List Nat) := [[w83,w0,w2,w24],[w0,w59,w46,w84],[w0,w59,w85,w46]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 3 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w0,w2,w86,w87,w60],[w53,w0,w3,w31,w60],[w53,w0,w3,w88,w60],[w89,w53,w0,w3,w60],[w53,w33,w0,w3,w60],[w53,w0,w3,w19,w90],[w53,w91,w0,w3,w19],[w53,w0,w49,w3,w60],[w45,w53,w0,w3,w60],[w45,w10,w8,w52,w60],[w89,w53,w52,w3,w60],[w53,w91,w2,w3,w19],[w53,w2,w49,w3,w60],[w45,w53,w2,w3,w60],[w10,w47,w52,w3,w60],[w92,w0,w2,w3,w60],[w93,w0,w2,w3,w60],[w0,w94,w52,w3,w88],[w45,w95,w0,w2,w60],[w45,w0,w2,w96,w60],[w97,w52,w3,w88,w60],[w0,w52,w3,w98,w88],[w0,w52,w99,w88,w60],[w13,w2,w3,w19,w100],[w0,w2,w101,w19,w60],[w0,w2,w24,w49,w100],[w0,w2,w24,w94,w49],[w53,w0,w3,w19,w100],[w25,w0,w2,w102,w3],[w83,w25,w0,w2,w3],[w53,w0,w94,w3,w19],[w53,w2,w94,w3,w19],[w0,w59,w2,w94,w19],[w11,w0,w94,w3,w88],[w16,w2,w3,w19,w100],[w103,w0,w2,w57,w60],[w0,w2,w104,w57,w60],[w0,w2,w105,w57,w60],[w11,w0,w57,w46,w60],[w0,w59,w2,w49,w84],[w45,w0,w59,w2,w84],[w0,w59,w85,w2,w49],[w45,w0,w59,w85,w2],[w0,w59,w2,w105,w60],[w11,w0,w59,w46,w60],[w106,w0,w59,w2,w60],[w0,w107,w59,w2,w84],[w103,w0,w59,w2,w84],[w0,w107,w59,w85,w2],[w103,w0,w59,w85,w2],[w0,w85,w2,w104,w3],[w0,w2,w3,w105,w84],[w11,w0,w3,w46,w84],[w106,w0,w2,w3,w84],[w0,w85,w2,w3,w105],[w11,w0,w85,w3,w46],[w106,w0,w85,w2,w3],[w11,w0,w3,w98,w88],[w108,w64,w0,w2,w19],[w109,w0,w2,w110,w60],[w111,w0,w2,w60],[w0,w2,w110,w112],[w0,w2,w3,w113,w114],[w115,w0,w2,w110,w60],[w0,w2,w110,w98],[w116,w0,w117,w2,w3],[w0,w118,w2,w110,w60],[w0,w2,w119,w110,w60],[w0,w120,w3,w88,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 3) (nx := s37_x_3) (decHints s37_P 20 [0xfb1bbfb11c4b1c6b,0xf48fcbbbfbbbfbbb,0x6b20f6be1]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 69 = s37_d_4.length := by decide +kernel
def s37_d_5_0 : List (List Nat) := [[w10,w0,w2,w94,w3,w19],[w25,w0,w2,w3,w31,w60],[w25,w10,w52,w3,w19,w60],[w25,w10,w2,w94,w3,w19],[w45,w25,w10,w2,w3,w60],[w45,w11,w10,w0,w3,w60],[w0,w2,w3,w87,w31,w60],[w121,w10,w0,w2,w3,w60],[w10,w0,w2,w3,w122,w19],[w123,w10,w0,w2,w3,w60],[w10,w0,w52,w3,w31,w60],[w10,w0,w2,w86,w3,w60],[w0,w2,w52,w3,w31,w60],[w53,w0,w2,w3,w19,w60],[w10,w0,w52,w3,w88,w60],[w53,w10,w0,w3,w19,w60],[w53,w0,w3,w19,w60],[w10,w8,w52,w3,w19,w60],[w45,w10,w0,w52,w3,w60],[w53,w2,w52,w3,w19,w60],[w53,w2,w3,w19,w60],[w5,w10,w52,w3,w19,w60],[w45,w10,w2,w52,w3,w60],[w10,w0,w12,w3,w19,w60],[w124,w10,w0,w2,w3,w19],[w45,w10,w8,w0,w2,w60],[w125,w0,w2,w3,w19,w60],[w126,w10,w0,w2,w3,w60],[w10,w0,w2,w3,w112,w19],[w10,w0,w127,w3,w19,w60],[w10,w0,w2,w3,w128,w60],[w45,w9,w10,w0,w2,w60],[w0,w2,w129,w3,w19,w60],[w10,w0,w130,w3,w19,w60],[w131,w0,w2,w3,w19,w60],[w132,w10,w0,w2,w3,w60],[w10,w0,w2,w3,w98,w19],[w0,w133,w2,w3,w19,w60],[w51,w10,w0,w2,w3,w60],[w10,w0,w2,w110,w3,w60],[w10,w134,w0,w2,w3,w60],[w10,w0,w2,w47,w3,w60],[w10,w2,w3,w135,w19,w60],[w136,w10,w2,w3,w19,w60],[w137,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w138,w60],[w0,w2,w94,w52,w3,w19],[w25,w0,w52,w3,w88,w60],[w25,w0,w52,w3,w19,w100],[w25,w0,w94,w52,w3,w19],[w45,w25,w0,w52,w3,w60],[w45,w11,w2,w52,w3,w60],[w95,w0,w2,w3,w19,w60],[w124,w0,w2,w52,w3,w19],[w45,w8,w0,w2,w52,w60],[w0,w2,w96,w3,w19,w60],[w0,w2,w52,w3,w128,w60],[w45,w9,w0,w2,w52,w60],[w139,w0,w2,w3,w19,w60],[w0,w2,w52,w3,w29,w60],[w140,w0,w2,w52,w3,w19],[w97,w2,w52,w3,w19,w60],[w0,w52,w3,w14,w88,w60],[w132,w0,w2,w52,w3,w60],[w0,w2,w52,w3,w98,w19],[w0,w2,w141,w3,w19,w60],[w0,w2,w52,w3,w142,w60],[w4,w0,w52,w3,w88,w60],[w13,w2,w52,w3,w19,w60],[w51,w0,w2,w52,w3,w60],[w116,w2,w52,w3,w88,w60],[w143,w2,w52,w3,w88,w60],[w0,w62,w52,w3,w88,w60],[w144,w0,w52,w3,w88,w60],[w0,w2,w52,w110,w3,w60],[w0,w2,w52,w99,w19,w60],[w145,w0,w2,w52,w19,w60],[w0,w2,w52,w3,w146,w60],[w147,w0,w2,w52,w3,w19],[w45,w0,w2,w148,w52,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 69) (nx := s37_x_4) (decHints s37_P 132 [0xb59b1c8826b0b76b,0x1c89bfb446b540b6,0xccbcfbbb30fbb261,0xf3c7d3c7d02ff1f,0xc7cdc50f3312f1b4,0x6b54583c14711dc8,0x346b545806214454,0x8c8d5141460f6258,0x5388264c84c45852,0xad9d9d2603c9c9c8,0x6020fec01ec5b1ad,0x5c145b3b5c87c412,0x24b]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w0,w2,w52,w3,w149,w60],[w45,w150,w0,w2,w52,w60],[w0,w2,w47,w52,w3,w60],[w0,w2,w151,w3,w19,w60],[w0,w2,w52,w3,w138,w60],[w25,w13,w2,w3,w19,w60],[w25,w0,w12,w3,w19,w60],[w25,w0,w2,w152,w3,w19],[w153,w0,w2,w54,w19,w60],[w153,w0,w2,w3,w19,w100],[w153,w0,w2,w94,w3,w19],[w25,w0,w2,w49,w54,w60],[w154,w25,w0,w2,w3,w60],[w25,w97,w2,w3,w19,w60],[w25,w0,w127,w3,w19,w60],[w25,w0,w2,w3,w155,w60],[w25,w0,w2,w3,w156,w19],[w157,w0,w2,w24,w19,w60],[w0,w2,w24,w3,w19,w100],[w0,w2,w24,w94,w3,w19],[w25,w0,w2,w24,w49,w60],[w25,w0,w130,w3,w19,w60],[w25,w0,w2,w94,w3,w19],[w25,w11,w0,w3,w19,w100],[w25,w0,w2,w3,w88,w100],[w25,w89,w0,w2,w3,w100],[w25,w0,w2,w49,w3,w100],[w45,w25,w0,w2,w3,w100],[w25,w11,w0,w94,w3,w19],[w25,w11,w2,w94,w3,w19],[w25,w0,w2,w94,w3,w88],[w25,w89,w0,w2,w94,w3],[w25,w0,w2,w94,w49,w3],[w45,w25,w0,w2,w94,w3],[w11,w0,w2,w94,w3,w19],[w0,w2,w94,w3,w88],[w25,w0,w2,w57,w19,w60],[w25,w0,w59,w2,w19,w60],[w25,w0,w2,w3,w35,w60],[w25,w0,w85,w2,w3,w19],[w25,w11,w0,w3,w88,w60],[w25,w53,w0,w3,w19,w60],[w45,w25,w11,w0,w3,w60],[w25,w53,w2,w3,w19,w60],[w45,w25,w11,w2,w3,w60],[w25,w20,w0,w3,w19,w60],[w25,w124,w0,w2,w3,w19],[w45,w25,w8,w0,w2,w60],[w126,w25,w0,w2,w3,w60],[w25,w0,w2,w3,w112,w19],[w25,w0,w6,w3,w19,w60],[w25,w0,w2,w3,w128,w60],[w45,w9,w25,w0,w2,w60],[w25,w158,w0,w3,w19,w60],[w25,w0,w2,w3,w29,w60],[w25,w140,w0,w2,w3,w19],[w25,w115,w2,w3,w19,w60],[w132,w25,w0,w2,w3,w60],[w25,w0,w2,w3,w98,w19],[w25,w0,w2,w3,w142,w60],[w25,w16,w2,w3,w19,w60],[w51,w25,w0,w2,w3,w60],[w25,w116,w2,w3,w88,w60],[w25,w143,w2,w3,w88,w60],[w25,w0,w2,w110,w3,w60],[w25,w0,w2,w99,w19,w60],[w25,w145,w0,w2,w19,w60],[w25,w0,w2,w3,w146,w60],[w25,w0,w2,w47,w3,w60],[w159,w0,w2,w3,w19,w60],[w160,w0,w2,w3,w19,w60],[w25,w0,w2,w3,w138,w60],[w0,w59,w2,w57,w19,w60],[w0,w2,w3,w57,w35,w60],[w11,w0,w2,w49,w57,w60],[w45,w11,w0,w2,w57,w60],[w161,w11,w0,w2,w3,w60],[w0,w2,w57,w19,w35,w60],[w0,w2,w57,w35,w60],[w0,w2,w57,w19,w84]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 69) (nx := s37_x_4) (decHints s37_P 161 [0xd268fc8012418c1,0xba88a0ba4b14bafc,0xd1d0bd1dab0d26a0,0x71d4b22f7770f68b,0xa0e3b4ccd80f732f,0xdd76b90fa27b3bbd,0xf1ba4b6bcb77dd4c,0x70fddbb21b6b0b90,0xf21bdccd1b7d80f,0x2a4ba0ba24ba0baa,0xa0b24ba0b21b6b0b,0x4bcb0b1486b0b42f,0xb266b0f0b23b21b2,0x58b6c52f1ab6c423,0x4b16c42da4b14c0f,0x36cc0f33a0b1054a,0x4b4b3]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_2 : List (List Nat) := [[w11,w0,w2,w162,w57,w60],[w161,w11,w0,w2,w57,w60],[w0,w2,w57,w88,w60],[w0,w59,w2,w3,w19,w84],[w0,w59,w85,w2,w3,w19],[w103,w11,w0,w2,w3,w60],[w11,w0,w59,w2,w49,w60],[w45,w11,w0,w59,w2,w60],[w0,w59,w2,w19,w84],[w0,w59,w85,w2,w19],[w11,w0,w107,w59,w2,w60],[w103,w11,w0,w59,w2,w60],[w163,w0,w59,w2,w19,w60],[w0,w85,w2,w3,w35],[w11,w0,w2,w104,w3,w60],[w11,w0,w2,w49,w3,w84],[w45,w11,w0,w2,w3,w84],[w11,w0,w85,w2,w49,w3],[w45,w11,w0,w85,w2,w3],[w0,w85,w2,w3,w88],[w11,w124,w0,w2,w3,w19],[w45,w11,w8,w0,w2,w60],[w11,w0,w2,w3,w128,w60],[w45,w9,w11,w0,w2,w60],[w11,w0,w3,w14,w88,w60],[w132,w11,w0,w2,w3,w60],[w11,w0,w2,w3,w98,w19],[w51,w11,w0,w2,w3,w60],[w11,w0,w2,w110,w3,w60],[w11,w106,w0,w2,w3,w60],[w11,w0,w2,w47,w3,w60],[w136,w11,w2,w3,w19,w60],[w164,w0,w2,w3,w19,w60],[w11,w0,w2,w3,w138,w60],[w64,w0,w2,w19,w60],[w109,w8,w0,w2,w19,w60],[w8,w0,w2,w112,w19],[w8,w0,w2,w98,w19],[w8,w0,w2,w47,w60],[w8,w0,w2,w119,w19,w60],[w165,w109,w0,w2,w3,w60],[w109,w0,w2,w3,w88,w60],[w0,w2,w110,w17,w60],[w0,w2,w3,w166,w60],[w0,w2,w3,w112,w88],[w0,w2,w127,w3,w88,w60],[w0,w2,w127,w3,w167,w60],[w9,w0,w2,w15,w19,w60],[w51,w9,w0,w2,w60],[w0,w2,w3,w113,w60],[w0,w2,w168,w15,w3,w19],[w169,w0,w2,w15,w3,w19],[w0,w2,w130,w3,w88,w60],[w0,w2,w170,w3,w88,w60],[w28,w0,w2,w14,w19,w60],[w171,w0,w2,w19,w60],[w97,w0,w2,w3,w88,w60],[w115,w0,w2,w3,w88,w60],[w0,w2,w110,w14,w60],[w0,w2,w3,w98,w88],[w0,w172,w2,w3,w88,w60],[w7,w0,w2,w3,w19,w173],[w5,w7,w0,w2,w19,w60],[w7,w0,w2,w3,w88,w60],[w174,w16,w2,w3,w19,w60],[w13,w2,w3,w19,w60,w175],[w174,w13,w2,w3,w19,w60],[w143,w116,w0,w2,w3,w60],[w143,w0,w2,w176,w88,w60],[w0,w2,w176,w88,w60],[w143,w0,w117,w2,w3,w88],[w0,w117,w2,w3,w88],[w0,w2,w177,w3,w88,w60],[w178,w0,w2,w3,w88,w60],[w0,w2,w99,w88,w60],[w179,w0,w2,w110,w60],[w0,w118,w2,w3,w88,w60],[w180,w0,w2,w3,w88,w60],[w0,w2,w119,w3,w88,w60],[w0,w2,w181,w3,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5_2 : LevelN true s37_T 5 s37_d_5_2 := levelStep_fast (nl := 69) (nx := s37_x_4) (decHints s37_P 360 [0xb16c42da4bab4c0f,0x7d0fed0b3b0e43a4,0x6b0b16c4f0fe0f6b,0x1f43fe0fed162f0,0x1e33d11ff0fd0f01,0xf11f462f3331f21f,0x331f3d6c01f43f21,0xac0b152f88b6bac3,0x1f72f7ed4b3b4d8b,0xa751f3b7d0f4b0b4,0xfa3b6b61f82fe0f,0x14711a22c6bcb73f,0xc14a0b4510aa0f9d,0xa0b10545d8b1a4b9,0x148d5d46b24b20f0,0x458bcb0b14146b0b,0xb1460f61f41f01f,0x23b4510685321b0f,0xe1fae1f0014192fa,0x420faaa2fa20f004,0x8fd4811b0e40e10e,0x41171f41fd441fd5,0xe4e1f55884481f6b,0xf41a84854481f6b1,0x154588141410e471,0x31ba14726cb91f41,0x4141a1f4a1f3ad13,0xf5dec44b1f6b411,0x1b244b1f6b471e42,0x8f100f18211273b3,0xfe1fcb3b1e4cb4,0x5c3730bcb770b00f,0x1f76b1e4334371b3,0xb0b6b0b141446d4c,0x6d8573d1fc1f4116,0x44715570b8870b]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_3 : List (List Nat) := [[w182,w0,w2,w3,w19,w60],[w0,w2,w183,w3,w19,w60],[w184,w0,w2,w3,w19,w60],[w185,w0,w2,w3,w19,w60],[w186,w0,w2,w3,w19,w60],[w0,w2,w120,w3,w19,w60],[w187,w0,w2,w3,w19,w60],[w0,w2,w119,w3,w188,w60],[w189,w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5_3 : LevelN true s37_T 5 s37_d_5_3 := levelStep_fast (nl := 69) (nx := s37_x_4) (decHints s37_P 16 [0x8485d1f262626582,0x66d]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := (((s37_d_5_0 ++ s37_d_5_1) ++ s37_d_5_2) ++ s37_d_5_3)
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append (LevelN_append (LevelN_append s37_l_5_0 s37_l_5_1) s37_l_5_2) s37_l_5_3)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 249 = s37_d_5.length := by decide +kernel
def s37_d_6_0 : List (List Nat) := [[w25,w10,w0,w2,w3,w19,w60],[w25,w10,w2,w3,w19,w60],[w11,w10,w0,w3,w19,w60],[w10,w0,w2,w3,w87,w19,w60],[w190,w10,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w31,w60],[w0,w2,w3,w31,w60],[w10,w0,w2,w52,w3,w19,w60],[w10,w0,w52,w3,w19,w60],[w10,w2,w52,w3,w19,w60],[w10,w8,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w17,w19,w60],[w9,w10,w0,w2,w3,w19,w60],[w18,w10,w0,w2,w3,w19,w60],[w10,w163,w0,w2,w3,w19,w60],[w191,w10,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w14,w19,w60],[w5,w10,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w88,w60],[w45,w10,w0,w2,w3,w60],[w10,w0,w2,w192,w3,w19,w60],[w179,w10,w0,w2,w3,w19,w60],[w25,w0,w2,w52,w3,w19,w60],[w25,w0,w52,w3,w19,w60],[w11,w2,w52,w3,w19,w60],[w8,w0,w2,w52,w3,w19,w60],[w9,w0,w2,w52,w3,w19,w60],[w163,w0,w2,w52,w3,w19,w60],[w0,w1,w2,w52,w3,w19,w60],[w0,w2,w52,w3,w14,w19,w60],[w4,w0,w2,w52,w3,w19,w60],[w5,w0,w2,w52,w3,w19,w60],[w0,w2,w52,w3,w88,w60],[w0,w62,w2,w52,w3,w19,w60],[w144,w0,w2,w52,w3,w19,w60],[w0,w2,w148,w52,w3,w19,w60],[w150,w0,w2,w52,w3,w19,w60],[w0,w2,w193,w52,w3,w19,w60],[w45,w0,w2,w52,w3,w60],[w0,w2,w52,w192,w3,w19,w60],[w179,w0,w2,w52,w3,w19,w60],[w153,w25,w0,w2,w3,w19,w60],[w25,w0,w2,w3,w54,w19,w60],[w157,w25,w0,w2,w3,w19,w60],[w25,w0,w2,w24,w3,w19,w60],[w194,w25,w0,w2,w3,w19,w60],[w25,w0,w2,w3,w19,w100],[w25,w0,w2,w94,w3,w19,w60],[w25,w0,w2,w94,w3,w19],[w0,w2,w94,w3,w19],[w25,w11,w0,w2,w3,w19,w60],[w25,w11,w0,w3,w19,w60],[w25,w11,w2,w3,w19,w60],[w25,w8,w0,w2,w3,w19,w60],[w25,w0,w2,w3,w17,w19,w60],[w9,w25,w0,w2,w3,w19,w60],[w25,w18,w0,w2,w3,w19,w60],[w25,w163,w0,w2,w3,w19,w60],[w25,w191,w0,w2,w3,w19,w60],[w25,w0,w1,w2,w3,w19,w60],[w25,w0,w2,w3,w14,w19,w60],[w4,w25,w0,w2,w3,w19,w60],[w25,w5,w0,w2,w3,w19,w60],[w25,w0,w2,w3,w88,w60],[w25,w0,w62,w2,w3,w19,w60],[w25,w144,w0,w2,w3,w19,w60],[w45,w25,w0,w2,w3,w60],[w25,w0,w2,w192,w3,w19,w60],[w179,w25,w0,w2,w3,w19,w60],[w11,w0,w2,w3,w57,w19,w60],[w11,w0,w2,w57,w19,w60],[w0,w2,w57,w19,w60],[w11,w0,w59,w2,w3,w19,w60],[w11,w0,w59,w2,w19,w60],[w0,w59,w2,w19,w60],[w11,w0,w2,w3,w35,w60],[w0,w2,w3,w35,w60],[w11,w0,w2,w3,w19,w84],[w11,w0,w85,w2,w3,w19],[w0,w85,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 249) (nx := s37_x_5) (decHints s37_P 1083 [0x32b3bb2bfb91c1b9,0xbc9b3e330f1b3bb8,0x3cc8b3394e393833,0x1b7d02f9b4f1f10,0xf0e3fb3ab1333c9b,0xf6b30b389b313f1,0x3fb50f33c12f2e34,0x5513131e0b1e51e1,0x11e5150b30b38558,0xc3bb5b50fdc1e51e,0xc40f8d960f9bb7c8,0xe39c7c97c94c337,0xc0e3ec3bb0e3ad9d,0x3fc411010035c0e7,0xf9b41bd1d4c0d1b,0xf332f30101b22f7,0x294190fcd41109b8,0x70b7b3dd2670b266,0x52f6c9b4142f0362,0x3ec41032d9bc0f1b,0x3b3ebeb31340e32b,0xf452ded9b1e38c73,0xb9b2de0f453c54d0,0x3b71001ebcc2bbc9,0x2cd1dccbc5c9c73b,0xf262ff0f6241234b,0xc326419b01f3243,0xb9bb58f3d39bb11f,0xac58f9931f21f892,0x4d1cf3394e3890e3,0xf51f904c41f0c72f,0x3261b5d905b61f82,0x981f71f0c5bfd92f,0x1fa1f5b90010191f,0x1f96d5bc1f00f0cb,0x8c01ecb2f5b0901d,0x3d2b05ff4f0e33d3,0x163f53f5b5b6d91f,0x15f73b3b78558144,0x5b45f35f25f7bb2f,0x263f62621b92653f,0x65f155f9968f0c06,0xb2f83f29673f905b,0x4dac5c9c5b5b4545,0x55fac2b5d51f4deb,0x273b3b710073f011,0x3f75f292620124b9,0x7bd2fc2f026015b9,0xa3fa5f95f1a3f85f,0x2f1b5f2b78fa4b10,0xf088f7b2bc5ff2fe,0xe5fb3fd5f10a4bd5,0xb27bd3fc3f1b698f,0xf4b4b95f0c21f1b1,0x27bd3f3b0b0b3bb3,0x6fe3f1bf5f21f1b,0x7b7b267b7bf3f16f,0x67b7b11f31f1c30f,0xf76b6b7e5faaa5f,0xa8f46f36f26f31f3,0x6fd3f11f1c66f56f,0x1ea1e21e71ea1e27,0x7a1e75e20e704f77,0xa6f96f86f76f1bdc,0xfc6f03f93b6f7b2b,0x5e926ff5f338d9b8,0x1b39ad3d6f14fc6f,0x300124fc6f7e336f,0xf6f7be6fd2fa2c10,0x4f07f2ba4b90f34f,0x17f54ff2f10107b4,0xa74fbd64fa4b102b,0x261b13fc3f262662,0x37f7b2b27fa1b00f,0xb84fe2fa4b100110,0xba4f92f7b47f94f2,0x7fa10f109001a4b2,0x15b3d3323f2bc2f5,0xb0b3be3f78558144,0xf303f3d304f746f3,0xc23f87f2b2b77f67,0x622bb7fa7f97f260,0xfc7f45451b1b2626,0x15bacdbbc2b2b23,0x766f3b0b3bf3f710,0x4f34f24f14facbca,0x4f2c8f22624b4b26,0x7f133f03262bd7fb,0xe8f8bf7fd8fa4b4e,0x8f2cf33133f0e393,0xaa3309f4b334433f,0x6f934cf3cf0e3933,0x1e09a9a94941e038,0x47e0a3a344319f43,0x9f29fab1333f301e,0xf39349f5cf08f8b3,0x33abab33111e3033,0x393369f1b3359f1b,0x6f939191337cf6cf,0x11391b979f919139,0xb31b3ab131137e13,0x3f8fe7f1e3931e11,0xb330b0b3388b3113,0x8f8cf0e393389f6,0x90b1e591913a6f93,0xb3855855131390b,0x931e51e11e5150b3,0x59f29f3309f4b1e3,0x21b33b3b330b0b33,0xb39399f9cf0e3933,0x369f39f33aa1e361,0xe3933773389f6b3,0xa3b6f931e2a9facf,0x73a3a39e297979a9,0x7a3e73b9f]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1 : List (List Nat) := [[w11,w8,w0,w2,w3,w19,w60],[w9,w11,w0,w2,w3,w19,w60],[w11,w163,w0,w2,w3,w19,w60],[w11,w0,w2,w3,w14,w19,w60],[w5,w11,w0,w2,w3,w19,w60],[w11,w0,w2,w3,w88,w60],[w45,w11,w0,w2,w3,w60],[w11,w0,w2,w192,w3,w19,w60],[w179,w11,w0,w2,w3,w19,w60],[w0,w2,w12,w3,w19,w60],[w20,w0,w2,w3,w19,w60],[w124,w0,w2,w3,w19],[w8,w0,w2,w17,w19,w60],[w8,w0,w2,w14,w19,w60],[w45,w8,w0,w2,w60],[w179,w8,w0,w2,w19,w60],[w0,w195,w2,w3,w19,w60],[w109,w0,w2,w3,w19,w60],[w0,w2,w3,w17,w88,w60],[w126,w0,w2,w3,w60],[w0,w2,w3,w112,w19],[w0,w2,w127,w3,w19,w60],[w0,w6,w2,w3,w19,w60],[w0,w2,w3,w128,w60],[w9,w18,w0,w2,w19,w60],[w9,w5,w0,w2,w19,w60],[w9,w0,w2,w3,w88,w60],[w45,w9,w0,w2,w60],[w0,w2,w15,w3,w19,w60],[w37,w0,w2,w3,w19,w60],[w0,w2,w130,w3,w19,w60],[w158,w0,w2,w3,w19,w60],[w163,w0,w2,w3,w88,w60],[w0,w2,w170,w3,w19,w60],[w196,w0,w2,w3,w19,w60],[w191,w0,w2,w3,w88,w60],[w0,w2,w40,w3,w19,w60],[w28,w0,w2,w3,w19,w60],[w0,w2,w3,w29,w60],[w140,w0,w2,w3,w19],[w0,w1,w2,w14,w19,w60],[w97,w0,w2,w3,w19,w60],[w115,w0,w2,w3,w19,w60],[w0,w2,w3,w14,w88,w60],[w132,w0,w2,w3,w60],[w0,w2,w3,w98,w19],[w0,w172,w2,w3,w19,w60],[w7,w0,w2,w3,w19,w60],[w0,w2,w3,w142,w60],[w4,w5,w0,w2,w19,w60],[w4,w0,w2,w3,w88,w60],[w0,w16,w2,w3,w19,w60],[w13,w0,w2,w3,w19,w60],[w51,w0,w2,w3,w60],[w116,w0,w2,w3,w88,w60],[w143,w0,w2,w3,w88,w60],[w0,w62,w2,w3,w88,w60],[w144,w0,w2,w3,w88,w60],[w0,w2,w110,w3,w60],[w179,w0,w2,w3,w88,w60],[w0,w2,w177,w3,w19,w60],[w178,w0,w2,w3,w19,w60],[w0,w2,w99,w19,w60],[w145,w0,w2,w19,w60],[w0,w2,w3,w146,w60],[w0,w197,w2,w3,w19,w60],[w198,w0,w2,w3,w19,w60],[w0,w2,w47,w3,w60],[w0,w2,w3,w135,w19,w60],[w136,w0,w2,w3,w19,w60],[w0,w2,w3,w199,w19,w60],[w200,w0,w2,w3,w19,w60],[w0,w118,w2,w3,w19,w60],[w180,w0,w2,w3,w19,w60],[w0,w2,w119,w3,w19,w60],[w0,w201,w2,w3,w19,w60],[w0,w2,w3,w138,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 249) (nx := s37_x_5) (decHints s37_P 2113 [0xfc9f1ba2c411082f,0x4b41108bd9f72f18,0x2670b79fa0c28fa,0x9f8b38fa4b41c0f1,0x10c4f8b42f1bf9fe,0x19f41e35b3a10f41,0x30b3b33dbdb31133,0x3338f303f33b9f73,0xbcf45c4f0af1b38b,0xb8bc4f1af4508f54,0xe0f7f1dbcc5b4d8,0xf3b0b3b99f71149f,0x8f24f14f4dcca7a9,0x9264110234b228f1,0x108b3af32ccf22af,0x5e13090d2ffc2641,0x11266285589001ab,0xe538113001e30390,0x10e3e6f326628830,0xf41f0dde21133113,0x771e11e71e1c9ff6,0x9114af0100714e71,0xafa0140e0415af00,0x11a2fa101331e06,0x7afa0140e041019,0xf414414418418410,0xd7e10e041414118a,0xfa0fa18f34f51f1,0xaf0910aa0fa0faaa,0x10e610010e014009,0x932b9344a2c41a2c,0x26628830e5383e03,0x843e03992b003300,0xaf992662855dcf58,0x410e41004aaf0e05,0xe4baf12e4aaf343,0x44caf7445545ecf1,0xe581e543e540b3b,0xe010907f970f1e58,0xe01e0b1e090b90b1,0x1e06af0944f922f1,0xf441e21e094941e2,0x2f1e23e01e20e4ca,0xa4daf1e03191f2f3,0x628840e5fcf81e0a,0x34e054f331930026,0x230e6328830e5380,0x61f80f00a1e30e02,0x1e0b1e51e0d9f17f,0x855851e0b42e51e0,0xe0904af901e51e05,0x101041a9949eaf1,0xd4f414400990a003,0x51e434daf31441a1,0x44743b48f0df140e,0x4041d4f12e41441,0xd5e01002e4d4f5e4,0x3995ea28f64f5dc,0x1ab0e199eaf102b,0xdf6229f0df855810,0xe32b00311266af0,0x926628830e538100,0x3696c3fdd1133133,0x85581001227faf22,0x1003226396a72662,0x30e266328830e538,0xa2a722323321b13f,0x7144737faf33b727,0xcb70b2e70b770b55,0x262b639970b0b70b,0x127b2270bf227b,0xaa7267b60e285581,0xe5381003222b6632,0xa7220e3926628830,0x5571447370bf33b7,0xbcb0b1e70b1e70b,0x2b090911e30b770b,0x1266285589001ab1,0x8558100102b90331,0x1ab111bf11332662,0xb1e51441327ffd31,0xb385585513431e0,0x21e541411e5150b3,0x1e71e1337f71f3de,0xbf3713e731731313,0x3a2fa0e32bf03001,0x81e031133e03300e,0xf00e2f81f2662855,0x8092e039131e043b,0xf0e0984f92662855,0x3bf4138f91f0044b,0x4330e4143434bf44,0x8554588410e45bf1,0x43e540b3b446bf74,0xa1f6c1e580e581e5,0x1e0b1e010e9f94f,0xfb1f52f1e01e0b1e,0x41e21e07af0f9f47,0xe46bf441e21e01e,0xa0033001e23e03e2,0x66285581e032b939,0x1e032b931e047bf2,0x22a0e6401df28558,0x49bf8bf0aa0033,0xb1e51e03a4fc1f3,0xb30b38558551e01e,0xf101e51e05855850,0x140e0a00308bf02b,0x1340e39bf37bf0e3,0xe4341e36d733b3ab,0xdf910e91957f0e90,0x8930901193003701,0xb126696229855958,0xe518100330031e1a,0x1c2fd1f266288ab0,0x1ab1901df801df1e,0xb2f2d1e515543e51,0xb1d4f4411c4f23f,0x5541411e0b14411e,0xb3b75e4f14413883,0x9be4f0e567ff4f73,0x1df138830e50b515,0x5e4f0e14c01df4b0,0xf7d01df3b0b3b0b7,0xe5e4f77f05fe01d,0x53f3bbfabf35158b,0x31133cbf41e370b3,0xbcb337373733b3b,0x73b71b71b770b0b7,0xb71b63f338558144,0xb770b0bcb7373770,0x42e10af87f15fed0,0x11cb0b0bcb114baf,0xbcb1145bf418448,0xdbf4145e10e5cb0b,0xe4340cf3fbf4ebf4,0xb4174611df140e51,0x72e4dbf1470b4470,0x7abf2b6961e23371,0x22a7266285589001,0x7b28558100162b96,0x7bbf227b2330e266,0x97f25f327a2a727b,0xe2a2f221e41e03,0x2a2f22443cbf431e,0xe240e201e23e00e,0x31e2711e731131e1,0x1731e21e73a7f35f,0xe13b7f45f35e2773,0x5585513131e21e51,0x91b97e21e5751e28,0x9011936632922a,0x26960e2855958899,0x36630e2aa71b271b,0x1b1b266285581001,0xf83fe0fa771b22aa,0xf1e48af2e41afc7,0xf3e40e5b0f0b0bb,0xe480e484b0f0b0bb,0x93291e299199f0f7,0x606964b271711df3,0xe285595889211790,0x34b811df30e26960,0xf62f266285586006,0x11dfa1177122112a,0x227122114b294b99,0x5580e2117060624b,0x11df393264b60e28,0x28830e538600622a,0xe092217223313266,0x606093b11df93220,0x4ebf2662855806,0x6603b4fc11df322,0xc2000e2662c28558,0x24020022c4fbf222,0x2209af9b4f9d11df,0x1df806602240cf00,0x220026628840e5e1,0x6600e21b3f11df93,0xe266328830e5380,0x1f24020022323300,0x51e0103afd7f93f0,0x51e242e51e01e21e,0x5e258558]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6 : List (List Nat) := (s37_d_6_0 ++ s37_d_6_1)
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append s37_l_6_0 s37_l_6_1)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 157 = s37_d_6.length := by decide +kernel
def s37_d_7 : List (List Nat) := [[w10,w0,w2,w3,w19,w60],[w0,w2,w52,w3,w19,w60],[w25,w0,w2,w3,w19,w60],[w11,w0,w2,w3,w19,w60],[w8,w0,w2,w3,w19,w60],[w0,w2,w3,w17,w19,w60],[w9,w0,w2,w3,w19,w60],[w18,w0,w2,w3,w19,w60],[w163,w0,w2,w3,w19,w60],[w191,w0,w2,w3,w19,w60],[w0,w1,w2,w3,w19,w60],[w0,w2,w3,w14,w19,w60],[w4,w0,w2,w3,w19,w60],[w5,w0,w2,w3,w19,w60],[w0,w2,w3,w88,w60],[w0,w62,w2,w3,w19,w60],[w144,w0,w2,w3,w19,w60],[w45,w0,w2,w3,w60],[w0,w2,w192,w3,w19,w60],[w179,w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 157) (nx := s37_x_6) (decHints s37_P 1304 [0x30f13ebbb32bfb1c,0xf1f5ccdb831bc030,0xb6361b2388db9b53,0xbb3fb1c3c7d02f21,0xbdb9bdc50f12f40f,0x38d360f1b1b8c9bd,0x31b3db9b39cdb34c,0x1bad9b9d0edb9b1b,0xd02fdb1b1b9bec1b,0xd0deb90d9fc5c3c7,0xc970f95b95b9bd91,0xf32f22ffc2b5c90,0xdd0e5b90f5b5bcd8,0x52f0916c42f0c0c,0x2c0f8955b5985b19,0xd5b2d1e5b2960c69,0xfb1c1e5bd0f0c0ce,0xf0f1e0f5bfc5cdb,0x2b52b82b143f062f,0xb6611f7b201f82b5,0xcfb1c31f221f3d67,0x51f41f72f4dacfc5,0x7b7b5d1e2b61f82f,0x2b91f81f71ffd92f,0x7b7bb1f0e2ba1f2b,0x7b6d2bc1f1e2b00f,0xb35b0d91e2bd1f7b,0x305f0f4fb2f13dbb,0xfeb8315f163f53f0,0x2388eb8b5335f525,0xf268f1b636645f1b,0xf72f4dac0d9bb355,0x83f9eb98b973f965,0xfeb393f375f391b9,0xb8b1b31b3eb8b3c2,0xf1b1b85f8bd2f0ee,0xe10e0eb1b1b8ba3,0x51840e1a5f0e195f,0xf211616611218451,0x5f065f41f1d40f78,0xa2c2ca4114110e0b,0xaab40e14110e2f01,0xf2f1141014a2c2c,0x912f1414c5f01011,0x494013e0b5f0951f,0x5f2e088f2e09a9a9,0x8ce01ea0e4b3f44d,0x8f20080e5f500508,0x1001e4206600609,0x81e0d3f0e0c3f0e,0x6020880050f5f50,0xe073f82fbd50f206,0x6f2e01ea1e40e3f2,0x43e01ea0e416f440,0x90e01e41e0a00f3f,0x890e136f11926f11,0xdc21696129845951,0x940e3f0e011961f9,0xe141001974f9a91,0x14014a74f74faab4,0xf0e20e6141401010,0x10e200e2a8f0e246,0x70f8c62680e25282,0xa23e61e71ea83f5d,0xe722e60e756f771e,0xf0e20e626e6267a1,0x10e200e276f0e266,0xf960f62680e25282,0x2e62697979a9a992,0x1e6260e704f771ea,0xf1131e622e67a1e7,0x13fd22f31396f186,0xe0a1b1ba4114100,0x81453a6f511830e1,0xb6f211636611238,0x3ab43113110e003f,0x140101014014a31b,0x2f075f71f32f8d14,0x1e414f2e0b8f2e0e,0x6f44013e003f01ea,0x880e0aae01ea0e4d,0xe6f2008024f50050,0x6f0e01e420660060,0x81e010034f0e0f,0x60602088005007f5,0x1e41e0381f80f320,0x354f43044f2e01ea,0xf0e11e47e0a3a344,0x140e10e064f0e117,0x61218413f5115188,0x1193f91fcd4c2161,0xf10fa4114106f00,0x40e14044f0e011a1,0x14014a10f10faab,0xf9c141401110f01,0xf116fb3f1c2fa1f9,0x4f0b0b56f37f5527,0xb84f0e8154fd6f10,0x113f5547f194f0b0,0xe250b50ba4f10b1,0x3b1fdd32223f257f,0x1e20e622e61e71ea,0x5228277f11e267f0,0x3a3a3626881e287f,0x7a1e723e677384f7,0x7f0e297f1e26e626,0x528210e200e20e6a,0xb00f42f1b62680e2,0x71ea1e6261e71ea1,0xa1e72e6260e794f7,0x7f4545451e622e67,0xd9d45450e8413f5b,0xf3f00f2f1d2fc1f2,0xb0ba1001a0b0ba1,0xe285f6dedad0101a,0x1a001122c8f2c7f0,0x2b4f0e21e6264774,0x6747174100122d7f,0x462680e252824e62,0xf0e21e623e601407,0xe2d8f0e2e7f0e233,0x2e8f522820e6f7f0,0xfd1fd0fec626881e,0x22e61e41e0c5f0a3,0x22e60e4a4f441e0,0x27e6263e]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7 := toC16 s37_d_7
theorem s37_n_7 : 20 = s37_d_7.length := rfl
def s37_d_8 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := levelStep_fast (nl := 20) (nx := s37_x_7) (decHints s37_P 37 [0xf1fccbc30fbbfb1c,0xf40f3c667d1e802f,0xf0e88c88dc50f12,0xd669c84c1e88d666,0x1e89]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 9 := lowSearch s37_B s37_l_8 (by decide +kernel)

def s38_T : Nat := 0xa8f88888a8f88888
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,20,28),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s38_B s20_B s20_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,7,11,15,19,20,21,22,23,27,29,31],[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x8,0x80,0x800,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def s38_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [0x0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 0xd888d080d888d080
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s39_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s39_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s39_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (0xf0f00000f0f0,3,[0,1,3],false) := mkSlice (w := 4) s39_B s5_B s5_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xf0f00000f0f0,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[7,12,14,15,19,23,27,28,30,31],[0,1,2,3,4,5,6,8,9,10,11,13,16,17,18,20,21,22,24,25,26,29])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x80,0x1000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x10000000,0x40000000,0x80000000]
def s39_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[5,0,1,2,3,6,4]]
def s39_d_3 : List (List Nat) := [[w74,w10,w3,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 1 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w10,w0,w3,w19,w60],[w74,w0,w2,w3,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 1) (nx := s39_x_3) (decHints s39_P 2 [0x0]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 2 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w0,w2,w3,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 2) (nx := s39_x_4) (decHints s39_P 12 [0x123621215340]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def stop_T : Nat := 0x4c6a7f6a48ea6aea
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15),(4,9,25),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xffff0000ffff,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffffffff,7,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,7,[0,2,3,5],false) := mkSlice (w := 18) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xf0f00000f0f0,7,[0,1,3,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xcccc0000cccc,7,[0,2,3,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xffff000000000000,7,[0,1,2,3],false) := mkSlice (w := 48) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],true) := mkSlice (w := 1) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xf0f0f0f000000000,6,[0,1,3,4],false) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x5555555555555555,5,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[0,1,3,5],false) := mkSlice (w := 20) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xff000000ff,5,[0,1,2,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xff000000ff00,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xf000f000f000f000,5,[0,1,4,5],false) := mkSlice (w := 12) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xf0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xff000000ff0000,5,[0,1,2,5],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xff000000ff000000,5,[0,1,2,5],false) := mkSlice (w := 24) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xff00ff0000000000,4,[0,1,2,4],true) := mkSlice (w := 40) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[0,1,3,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x5500550055005500,4,[1,2,4,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x303030303030303,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true) := mkSlice (w := 5) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x5555555500000000,4,[1,2,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[1,2,3,4],true) := mkSlice (w := 33) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf000f000,4,[0,1,4],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xcc000000cc000000,4,[0,2,5],false) := mkSlice (w := 26) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xcccc,4,[0,2,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xff00,4,[0,1,2],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xff000000,4,[0,1,2],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xff00000000,4,[0,1,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xf0f000000000,4,[0,1,3],false) := mkSlice (w := 36) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xf0000000f0,4,[0,1,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xcc000000cc,4,[0,2,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xcccc00000000,4,[0,2,3],false) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xf0000000f000,4,[0,1,5],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xcc000000cc00,4,[0,2,5],false) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xf0f0,4,[0,1,3],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0xf0f0000000000000,4,[0,1,3],false) := mkSlice (w := 52) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0xcccc000000000000,4,[0,2,3],false) := mkSlice (w := 50) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0xf0000000f00000,4,[0,1,5],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (0xf0f000000000000,3,[0,1,3],false) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffff0000ffff0000,9,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0xffffffff00000000,8,[0,1,2,3,4],false),(0xffff0000ffff,8,[0,1,2,3,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xffffffff,7,[0,1,2,3,4],false),(0xcccc0000cccc0000,7,[0,2,3,5],false),(0xf0f00000f0f0,7,[0,1,3,5],false),(0xcccc0000cccc,7,[0,2,3,5],false),(0xffff000000000000,7,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4,5],true),(0xffff0000,6,[0,1,2,3],false),(0xff00ff00,6,[0,1,2,4],false),(0xf0f0f0f000000000,6,[0,1,3,4],false),(0x5555555555555555,5,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4,5],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0xff000000ff,5,[0,1,2,5],false),(0xff000000ff00,5,[0,1,2,5],false),(0xf000f000f000f000,5,[0,1,4,5],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff,5,[0,1,2,3],false),(0xff000000ff0000,5,[0,1,2,5],false),(0xff000000ff000000,5,[0,1,2,5],false),(0xff00ff0000000000,4,[0,1,2,4],true),(0xf0f0f0f00000000,4,[0,1,3,4],false),(0x5500550055005500,4,[1,2,4,5],false),(0xaaaaaaaa,4,[1,2,3,4],true),(0x303030303030303,4,[0,3,4,5],false),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0x3030303030303030,4,[0,3,4,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true),(0x5555555500000000,4,[1,2,3,4],false),(0xaaaaaaaa00000000,4,[1,2,3,4],true),(0xcc000000cc0000,4,[0,2,5],false),(0xf000f000,4,[0,1,4],false),(0xcc000000cc000000,4,[0,2,5],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false),(0xff000000,4,[0,1,2],false),(0xcccc0000,4,[0,2,3],false),(0xff00000000,4,[0,1,2],false),(0xf0f000000000,4,[0,1,3],false),(0xf0000000f0,4,[0,1,5],false),(0xcc000000cc,4,[0,2,5],false),(0xcccc00000000,4,[0,2,3],false),(0xf0000000f000,4,[0,1,5],false),(0xcc000000cc00,4,[0,2,5],false),(0xf0f0,4,[0,1,3],false),(0xff000000000000,4,[0,1,2],false),(0xf0f0000000000000,4,[0,1,3],false),(0xcccc000000000000,4,[0,2,3],false),(0xf0000000f00000,4,[0,1,5],false),(0xf0f000000000000,3,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(1,[(0,0,1)]),(2,[(0,0,1)]),(2,[(0,0,1),(1,5,3)]),(3,[(0,0,1),(3,5,2)]),(12,[(0,0,1)]),(1,[(0,0,2),(0,0,1)]),(1,[(1,0,2),(0,0,1)]),(1,[(2,0,2),(0,0,1)]),(1,[(3,0,2),(0,0,1)]),(1,[(0,0,4),(0,0,1)]),(1,[(3,0,4),(0,0,1)]),(1,[(0,2,4),(0,0,1)]),(1,[(0,2,4),(1,5,0),(0,0,1)]),(1,[(3,2,4),(0,0,1)]),(1,[(3,0,1)]),(3,[(3,0,1),(3,5,2)]),(12,[(3,0,1)]),(2,[(3,0,1)]),(1,[(0,0,2),(3,0,1)]),(1,[(2,0,2),(3,0,1)]),(1,[(0,0,4),(3,0,1)]),(1,[(0,2,4),(3,0,1)]),(1,[(3,2,4),(3,0,1)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,2)]),(0,[(3,0,3)]),(34,[(0,0,2)]),(1,[(0,0,2),(3,5,4)]),(2,[(0,1,2),(0,0,3)]),(2,[(3,1,4),(0,1,2),(0,0,3)]),(4,[(3,1,3),(3,0,4),(0,1,2)]),(41,[(0,1,2)]),(12,[(0,1,2)]),(12,[(3,1,3),(0,1,2)]),(1,[(0,0,2),(1,0,2)]),(52,[(0,0,2)]),(0,[(0,0,3),(1,0,3)]),(1,[(1,0,2),(0,5,4),(0,0,2)]),(0,[(1,0,3),(0,5,4),(0,0,3)]),(0,[(0,1,2),(1,5,0),(0,1,2)]),(2,[(0,1,2)]),(18,[(0,1,2),(1,0,3)]),(13,[(1,1,2)]),(34,[(0,1,2)]),(37,[(0,0,2)]),(10,[(0,0,1)]),(1,[(2,2,3),(1,5,1),(0,0,2)]),(10,[(3,0,3),(0,0,1)]),(52,[(0,1,2)]),(2,[(3,1,4),(0,1,2)]),(0,[(0,0,3)]),(1,[(3,2,4),(0,0,2)]),(1,[(1,0,2)]),(6,[(0,0,1)]),(7,[(0,0,1)]),(2,[(0,1,2),(1,0,3)]),(2,[(1,0,3),(0,5,1),(0,1,2)]),(7,[(2,0,1)]),(6,[(2,0,1)]),(1,[(1,0,2),(1,1,3)]),(1,[(1,0,2),(0,5,1)]),(0,[(1,0,3)]),(1,[(1,0,2),(0,5,4)]),(1,[(2,0,2),(3,5,1)]),(3,[(0,1,2),(1,5,0),(0,1,2)]),(2,[(2,0,3),(3,5,1),(0,1,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,0,2)]),(0,[(2,0,3),(3,0,3)]),(35,[(1,1,2)]),(6,[(0,0,1),(1,0,1)]),(7,[(0,0,1),(1,0,1)]),(7,[(1,0,1)]),(2,[(2,0,3),(0,1,2)]),(6,[(3,0,1)]),(7,[(3,0,1)]),(1,[(3,1,2),(2,5,3),(2,0,2)]),(1,[(2,0,2),(1,1,3)]),(0,[(2,0,3)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,0,2)]),(1,[(0,0,4),(3,5,1)]),(1,[(0,0,4)]),(1,[(0,0,4),(1,1,3)]),(1,[(3,0,4),(3,5,1)]),(1,[(3,0,4)]),(1,[(3,0,4),(1,1,3)]),(1,[(2,0,1),(3,0,1)]),(6,[(2,0,1),(0,0,1)]),(8,[(2,0,1),(0,0,1)]),(6,[(3,0,1),(0,0,1)]),(8,[(3,0,1),(0,0,1)]),(8,[(0,0,1),(1,0,1)]),(8,[(0,0,1)]),(1,[(0,0,1),(1,0,1),(1,1,3)]),(1,[(1,0,1),(3,0,1)]),(1,[(1,1,2),(3,0,1)]),(1,[(2,2,3),(1,5,1),(0,0,1)]),(1,[(3,1,2),(3,0,1)]),(1,[(3,1,2),(2,5,3),(0,0,1)]),(1,[(0,0,1),(1,1,3)]),(6,[(2,0,1),(1,0,1)]),(8,[(2,0,1),(1,0,1)]),(1,[(2,0,1),(1,0,1),(1,1,3)]),(1,[(1,0,1),(0,0,1)]),(6,[(3,0,1),(1,0,1)]),(8,[(3,0,1),(1,0,1)]),(6,[(1,0,1)]),(1,[(1,0,1),(2,1,2)]),(1,[(1,0,1),(1,1,2),(1,1,3)]),(1,[(2,2,3),(1,5,1),(1,0,1)]),(1,[(1,0,1),(0,1,2)]),(1,[(2,1,2),(1,0,1),(1,1,3)]),(1,[(3,1,2),(2,5,3),(1,0,1)]),(8,[(1,0,1)]),(1,[(1,0,1),(2,1,4)]),(1,[(0,1,4),(1,0,1),(1,1,3)]),(1,[(1,0,1),(0,1,4)]),(1,[(3,1,4),(1,0,1),(1,1,3)]),(1,[(1,0,1),(1,1,3)]),(13,[(0,1,2)]),(1,[(2,0,1),(0,1,2)]),(1,[(2,0,1),(0,1,4)]),(1,[(2,0,1),(1,5,4),(2,0,1)]),(1,[(2,0,1),(3,5,4)]),(1,[(2,0,1),(0,0,1)]),(6,[(2,0,1),(3,0,1)]),(8,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(3,0,1),(1,1,3)]),(1,[(2,0,1),(2,1,2)]),(1,[(2,2,3),(1,5,1),(2,0,1)]),(1,[(3,1,2),(2,5,3),(2,0,1)]),(8,[(2,0,1)]),(1,[(2,0,1),(2,1,4)]),(1,[(2,0,1),(1,1,3)]),(8,[(3,0,1)]),(38,[(0,1,2)]),(39,[(0,1,2)]),(1,[(1,1,2),(0,0,1)]),(1,[(3,0,1),(1,1,2),(1,1,3)]),(1,[(2,2,3),(1,5,1),(3,0,1)]),(1,[(3,1,2),(0,0,1)]),(1,[(3,1,2),(2,5,3),(3,0,1)]),(1,[(3,0,1),(1,1,3)]),(1,[(2,1,2)]),(1,[(1,1,2),(1,1,3)]),(1,[(2,2,3),(1,5,1)]),(1,[(0,1,2)]),(1,[(2,1,2),(1,1,3)]),(1,[(3,1,2),(2,5,3)]),(1,[(0,1,4),(1,1,3)]),(1,[(3,1,4),(1,1,3)]),(1,[(1,1,3)]),(1,[(3,2,4),(1,1,3)]),(1,[(0,1,2),(1,5,0)]),(1,[(0,1,2),(3,5,0)]),(1,[(2,1,2),(1,5,0)]),(1,[(2,1,2),(3,5,0)]),(10,[(3,0,3)]),(1,[(0,1,4),(1,5,0)]),(1,[(0,1,4),(3,5,0)]),(1,[(0,1,4)]),(1,[(0,2,4)]),(1,[(0,2,4),(1,5,0)]),(2,[(1,0,3)]),(1,[(0,2,4),(3,5,0)]),(1,[(0,2,4),(3,5,1)]),(1,[(3,2,4),(1,5,0)]),(1,[(3,2,4),(3,5,0)]),(1,[(3,2,4),(3,5,1)]),(1,[(3,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,6,7,9,11,13,14,17,19,21,22,23,27,30,33,35,37,38,40,41,42,43,44,45,46,49,51,53,54,58,59,62],[0,2,4,8,10,12,15,16,18,20,24,25,26,28,29,31,32,34,36,39,47,48,50,52,55,56,57,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x2,0x8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x40000000,0x200000000,0x800000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x4000000000000000]
def stop_QM : List Nat := [0x1,0x4,0x10,0x100,0x400,0x1000,0x8000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x8000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 225 225 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[34,36,28,37,17,6,4,10,15,12,5,19,14,11,20,13],[18,85,26,2,25,53,9,42,29,7,87,3,35,27,1,101],[0,99,111,43,86,124,22,32,41,8,38,107,112,128,30,93],[21,23,126,52,45,46,40,24,16,31,44,50,33,54,94,68],[103,161,47,118,180,238,242,250,225,227,231,234,239,253,309,226],[236,237,248,280,301,328,387,155,240,269,310,108,55,230,235,241],[251,255,256,257,259,260,263,274,277,292,307,311,326,329,375,383],[388,82,129,80,228,232,125,288,294,302,306,316,317,324,325,48],[373,384,420,229,243,244,245,246,258,261,266,270,271,273,278,279],[281,283,284,285,287,290,295,296,298,299,300,308,314,332,345,346],[353,360,362,382,389,393,396,401,233,249,252,254,262,265,267,275],[276,282,291,305,315,319,321,322,323,327,330,331,333,337,338,342],[350,356,358,361,374,379,386,391,408,417,421,422,146,247,264,286],[289,293,297,303,318,320,335,336,340,343,349,357,359,366,367,371],[372,381,385,392,394,398,400,410,412,418,419,423,427,478,487,78],[83,268,272,304,312,347,351,352,363,364,365,369,370,376,377,378],[380,390,395,397,399,405,406,407,409,411,413]]
def stop_d_3 : List (List Nat) := [[w0,w1,w202,w203],[w204,w205,w40,w19],[w204,w40,w19,w206],[w0,w207,w1,w206],[w208,w0,w209,w19],[w210,w0,w211,w19],[w204,w40,w19,w212],[w213,w204,w40,w19],[w208,w214,w19,w215],[w208,w209,w40,w19],[w210,w211,w40,w19],[w208,w216,w211,w19],[w0,w1,w217,w218],[w0,w1,w219,w220],[w0,w1,w221,w222],[w208,w0,w223,w19],[w0,w224,w225,w226],[w0,w227,w228,w229]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 18 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w144,w230,w231,w40,w19],[w230,w0,w204,w1,w19],[w230,w232,w0,w1,w19],[w0,w204,w233,w19,w215],[w231,w0,w217,w233,w215],[w28,w0,w217,w233,w215],[w231,w22,w217,w40,w215],[w234,w0,w1,w217,w215],[w0,w1,w235,w40,w19],[w144,w0,w1,w236,w19],[w28,w0,w1,w235,w19],[w0,w1,w217,w237,w215],[w0,w1,w235,w29],[w144,w0,w1,w203],[w0,w204,w1,w19,w238],[w239,w0,w1,w240,w215],[w0,w1,w240,w238],[w231,w0,w241,w217,w215],[w28,w0,w241,w217,w215],[w242,w231,w40,w19,w215],[w144,w0,w243,w244,w19],[w144,w0,w1,w245,w19],[w246,w0,w1,w244,w19],[w144,w231,w205,w40,w19],[w0,w204,w1,w205,w19],[w28,w204,w40,w19,w215],[w28,w204,w1,w205,w19],[w0,w247,w1,w206,w60],[w204,w40,w19,w248,w215],[w231,w217,w40,w248,w215],[w231,w249,w40,w19,w215],[w144,w231,w40,w19,w206],[w0,w207,w1,w248,w215],[w0,w204,w1,w19,w206],[w250,w231,w40,w19,w215],[w251,w231,w217,w40,w215],[w208,w0,w225,w19,w215],[w208,w0,w204,w19,w215],[w144,w208,w0,w19,w252],[w144,w208,w213,w0,w19],[w253,w208,w0,w19,w215],[w254,w208,w0,w19,w215],[w144,w210,w0,w19,w215],[w144,w208,w198,w19,w215],[w208,w0,w217,w19,w215],[w144,w208,w0,w19,w255],[w144,w208,w0,w211,w19],[w208,w0,w256,w19,w215],[w144,w208,w213,w1,w19],[w254,w208,w1,w19,w215],[w144,w208,w225,w19,w215],[w208,w1,w217,w19,w215],[w144,w208,w1,w211,w19],[w204,w40,w19,w29,w215],[w231,w257,w40,w19,w215],[w144,w231,w40,w19,w212],[w41,w231,w217,w40,w215],[w144,w231,w213,w40,w19],[w208,w204,w40,w19,w215],[w144,w208,w231,w213,w19],[w254,w208,w231,w19,w215],[w144,w208,w204,w19,w215],[w208,w231,w217,w19,w215],[w144,w208,w231,w211,w19],[w144,w208,w40,w19,w252],[w144,w208,w213,w40,w19],[w253,w208,w40,w19,w215],[w254,w208,w40,w19,w215],[w144,w210,w40,w19,w215],[w144,w208,w216,w19,w215],[w208,w217,w40,w19,w215],[w144,w208,w40,w19,w255],[w144,w208,w211,w40,w19],[w208,w256,w40,w19,w215],[w231,w207,w40,w19,w215],[w231,w217,w258,w40,w215],[w259,w231,w217,w40,w215],[w260,w144,w231,w40,w19],[w261,w231,w40,w19,w215],[w262,w144,w231,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 18) (nx := stop_x_3) (decHints stop_P 36 [0xf6bab6b6bf50df00,0x1e41ffbfb0e83fd0,0x3fe0f93fe0fe0fac,0xff0fac22f22f84f9,0x1fabd6fa3fa3ff0,0xac51f32f51f32f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w263,w231,w40,w19,w215],[w264,w0,w1,w19,w215],[w265,w0,w1,w217,w215],[w0,w204,w1,w19,w212],[w266,w0,w1,w19,w215],[w0,w267,w1,w217,w215],[w0,w204,w1,w268,w215],[w0,w204,w1,w269,w215],[w0,w204,w1,w270,w19],[w271,w204,w1,w19,w215],[w272,w0,w204,w1,w19],[w0,w204,w1,w19,w273],[w204,w1,w19,w274,w215],[w275,w204,w1,w19,w215],[w0,w204,w19,w276,w215],[w144,w231,w277,w19,w215],[w0,w1,w223,w40,w19],[w0,w205,w40,w225,w19],[w28,w0,w223,w40,w19],[w232,w278,w1,w40,w19],[w279,w40,w225,w19,w215],[w279,w1,w217,w40,w215],[w0,w40,w225,w19,w212],[w280,w1,w40,w19,w215],[w281,w1,w217,w40,w215],[w0,w40,w225,w282,w215],[w0,w1,w283,w40,w19],[w28,w280,w1,w19,w215],[w28,w281,w1,w217,w215],[w28,w0,w1,w284,w19],[w144,w0,w1,w285,w215],[w144,w0,w1,w19,w218],[w286,w0,w1,w217,w205],[w254,w0,w1,w222,w220],[w0,w1,w287,w19,w220],[w0,w1,w223,w19,w222],[w28,w0,w1,w219,w215],[w28,w279,w1,w217,w215],[w288,w0,w1,w217,w220],[w288,w0,w1,w223,w19],[w254,w0,w1,w289,w205],[w144,w0,w1,w290,w19],[w291,w0,w1,w223,w19],[w0,w1,w223,w205,w19],[w144,w208,w0,w19,w220],[w28,w292,w0,w223,w19],[w28,w10,w1,w223,w19],[w28,w11,w1,w223,w19],[w28,w0,w1,w223,w19],[w28,w0,w1,w221,w19],[w293,w0,w1,w223,w19],[w28,w197,w1,w223,w19],[w28,w198,w1,w223,w19],[w0,w1,w294,w223,w19],[w28,w0,w1,w295,w19],[w144,w208,w0,w205,w19],[w144,w208,w1,w205,w19],[w28,w232,w1,w205,w19],[w293,w0,w205,w225,w19],[w144,w0,w1,w205,w269],[w28,w197,w1,w296,w19],[w28,w198,w1,w294,w19],[w144,w0,w227,w1,w205],[w232,w0,w1,w205,w19],[w292,w0,w205,w225,w19],[w28,w232,w278,w1,w19],[w144,w0,w1,w19,w297],[w28,w298,w1,w19,w215],[w299,w0,w1,w226,w215],[w0,w227,w1,w300,w215],[w254,w0,w1,w226,w301],[w0,w1,w217,w226,w301],[w0,w1,w300,w19,w301],[w302,w0,w1,w226,w215],[w292,w0,w229,w226,w215],[w303,w0,w1,w226,w215],[w144,w0,w225,w226,w301],[w0,w1,w300,w226,w301],[w144,w0,w1,w224,w226],[w232,w0,w1,w211,w226]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 18) (nx := stop_x_3) (decHints stop_P 27 [0xf61f6babcb6bf0f,0xffba0f11fa0f61f0,0xd1fd1f00fcb61fa0,0xf00fcb6b11fcb,0x42f42f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w232,w278,w0,w1,w226],[w292,w0,w211,w225,w226],[w254,w0,w227,w228,w1],[w299,w0,w228,w1,w19],[w0,w227,w228,w1,w217],[w302,w0,w227,w1,w215],[w292,w0,w227,w229,w215],[w299,w0,w227,w228,w1],[w144,w278,w0,w227,w1],[w144,w0,w227,w228,w225],[w232,w0,w227,w1,w211],[w232,w278,w0,w227,w1],[w292,w0,w227,w211,w225],[w302,w0,w1,w19,w301],[w292,w0,w229,w19,w301],[w232,w0,w1,w224,w19],[w232,w278,w0,w1,w19],[w292,w0,w224,w225,w19],[w302,w0,w228,w1,w19],[w292,w0,w228,w229,w19],[w303,w0,w228,w1,w19],[w292,w278,w0,w225,w19],[w232,w0,w1,w19,w212],[w292,w0,w225,w19,w212],[w232,w304,w0,w1,w19],[w303,w278,w0,w1,w19],[w232,w0,w1,w19,w305],[w299,w278,w0,w1,w19],[w275,w232,w1,w19,w215],[w306,w307,w0,w1,w215],[w308,w0,w1,w240,w215],[w0,w1,w240,w212],[w309,w0,w1,w310,w19],[w311,w298,w0,w1,w19],[w312,w0,w1,w313,w19],[w312,w144,w0,w1,w314],[w312,w144,w315,w1,w19],[w0,w1,w313,w282],[w144,w315,w0,w1,w282]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 18) (nx := stop_x_3) (decHints stop_P 19 [0x6b6bb0f6b0b0f42f,0xb6b3cbb0f6b42fcb,0x6bf50dfabab6]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ stop_d_4_2)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) stop_l_4_2)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 199 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w20,w230,w0,w1,w19,w60],[w230,w231,w2,w40,w19,w60],[w144,w230,w231,w0,w1,w19],[w144,w230,w0,w1,w40,w19],[w28,w144,w230,w0,w1,w19],[w230,w37,w0,w1,w19,w60],[w144,w292,w230,w0,w1,w19],[w316,w71,w0,w1,w2,w60],[w316,w4,w71,w0,w2,w60],[w144,w71,w0,w1,w215],[w144,w239,w22,w0,w1,w215],[w22,w0,w1,w317,w215],[w144,w22,w0,w1,w238],[w144,w231,w0,w233,w19,w215],[w28,w144,w0,w233,w19,w215],[w0,w1,w217,w233,w215],[w28,w144,w318,w0,w19,w215],[w144,w231,w22,w40,w19,w215],[w22,w0,w204,w1,w19,w215],[w231,w22,w0,w1,w217,w215],[w144,w234,w0,w1,w19,w215],[w144,w0,w1,w40,w19,w319],[w22,w0,w1,w217,w40,w215],[w0,w1,w2,w236,w19,w60],[w28,w144,w0,w1,w19,w319],[w28,w22,w0,w1,w217,w215],[w144,w0,w1,w237,w19,w215],[w232,w22,w0,w1,w19,w215],[w292,w22,w0,w1,w217,w215],[w144,w0,w1,w29,w319],[w0,w1,w2,w203,w60],[w144,w22,w0,w1,w212],[w144,w320,w0,w1,w19,w215],[w0,w204,w1,w19,w34,w215],[w231,w0,w1,w317,w19,w215],[w144,w231,w0,w1,w19,w238],[w144,w0,w1,w321,w19,w215],[w28,w0,w1,w317,w19,w215],[w28,w144,w0,w1,w19,w238],[w322,w28,w144,w0,w1,w19],[w0,w1,w323,w19,w215],[w324,w239,w0,w1,w19,w215],[w239,w0,w1,w225,w19,w215],[w0,w1,w225,w19,w238],[w23,w144,w0,w1,w325,w215],[w144,w231,w0,w241,w19,w215],[w28,w144,w0,w241,w19,w215],[w0,w1,w241,w225,w19,w215],[w0,w1,w241,w326,w19,w215],[w0,w1,w241,w217,w215],[w28,w144,w0,w327,w19,w215],[w0,w1,w328,w19,w215],[w23,w144,w231,w40,w19,w215],[w242,w231,w0,w1,w19,w215],[w23,w0,w204,w1,w19,w215],[w23,w231,w0,w1,w217,w215],[w242,w0,w1,w40,w19,w215],[w23,w0,w1,w217,w40,w215],[w28,w242,w0,w1,w19,w215],[w23,w28,w0,w1,w217,w215],[w242,w292,w0,w1,w19,w215],[w23,w232,w0,w1,w19,w215],[w23,w292,w0,w1,w217,w215],[w242,w41,w0,w1,w215],[w144,w0,w1,w329,w325,w19],[w74,w0,w204,w1,w19,w215],[w144,w231,w0,w330,w19,w215],[w28,w144,w0,w330,w19,w215],[w0,w1,w330,w225,w19,w215],[w28,w144,w331,w0,w19,w215],[w332,w0,w1,w19,w215],[w144,w231,w333,w40,w19,w215],[w333,w0,w204,w1,w19,w215],[w144,w0,w1,w334,w19,w215],[w232,w333,w0,w1,w19,w215],[w0,w243,w2,w244,w19,w60],[w0,w1,w2,w245,w19,w60],[w335,w144,w0,w1,w244,w19],[w336,w144,w0,w1,w244,w19],[w0,w1,w244,w225,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 254 [0x3abd0fd0f41fd0f3,0x6b0450df35bfe0f3,0x100108d6bfb008d0,0x83f1e1950df0e18d,0x4f22f5284f93f83f,0xfabf0f1e01122f8,0xf0101041fab293fd,0xbd6f2a3f58df0f84,0xf01fcb01ff0fa3fa,0xb251f22ffb6b1032,0xb6b0151fe0fab03c,0x61fab0e0fb08d0f,0x1c9bababa0fabfb0,0xfabab6b060df9b9b,0xab260dfa0fab160d,0xa0ffb6b1e1660df1,0xb11f8d8d08d56bab,0xb6bcb34c11f4c8da,0x15dddd55cbfb36bf,0xe1950dfd1fdd5d1f,0xffb1142f1950df0,0xb0f515dd94ffb52b,0xfb11fbfb1e10094f,0xfb70dfabdddd2255,0x11e0a4f01dd0aca4,0x1fb6b51fa4f01b0f,0xfb6b018dfb6b94f0,0x10fb6b01a3f08d8d,0x3ab3ab00553520cb,0x4fc4fb4f1c2ab322,0x3329fc4fb]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w0,w337,w1,w19,w215],[w144,w0,w1,w338,w19,w215],[w339,w0,w204,w1,w19,w215],[w20,w0,w1,w205,w19,w60],[w231,w2,w205,w40,w19,w60],[w144,w231,w0,w1,w205,w19],[w28,w144,w231,w40,w19,w215],[w28,w0,w204,w1,w19,w215],[w28,w20,w1,w205,w19,w60],[w28,w144,w231,w1,w205,w19],[w28,w204,w1,w19,w215],[w28,w231,w1,w217,w19,w215],[w292,w231,w0,w217,w19,w215],[w0,w247,w1,w248,w60,w215],[w231,w247,w40,w19,w60,w215],[w20,w0,w1,w19,w206,w60],[w144,w231,w40,w19,w248,w215],[w231,w2,w40,w19,w206,w60],[w0,w204,w1,w19,w248,w215],[w231,w0,w1,w217,w248,w215],[w231,w0,w1,w249,w19,w215],[w144,w231,w0,w1,w19,w206],[w144,w251,w231,w40,w19,w215],[w250,w231,w0,w1,w19,w215],[w251,w0,w204,w1,w19,w215],[w251,w231,w0,w1,w217,w215],[w208,w0,w2,w19,w340,w215],[w140,w208,w0,w2,w19,w215],[w144,w208,w0,w1,w19,w215],[w0,w204,w1,w40,w19,w215],[w208,w0,w2,w19,w341,w215],[w208,w342,w0,w2,w19,w215],[w144,w208,w231,w0,w19,w215],[w208,w0,w2,w19,w60,w252],[w208,w213,w0,w2,w19,w60],[w208,w0,w343,w19,w60,w215],[w89,w208,w0,w19,w60,w215],[w208,w0,w62,w19,w60,w215],[w208,w0,w2,w19,w344,w215],[w144,w208,w0,w2,w19,w215],[w144,w208,w0,w19,w60,w215],[w144,w208,w0,w19,w215],[w208,w0,w2,w345,w19,w215],[w346,w208,w0,w2,w19,w215],[w231,w0,w204,w40,w19,w215],[w231,w0,w217,w40,w19,w215],[w208,w2,w40,w19,w340,w215],[w140,w208,w2,w40,w19,w215],[w144,w208,w1,w40,w19,w215],[w208,w213,w1,w2,w19,w60],[w89,w208,w1,w19,w60,w215],[w144,w208,w1,w19,w215],[w208,w1,w2,w345,w19,w215],[w144,w231,w40,w19,w29,w215],[w231,w2,w40,w19,w212,w60],[w144,w41,w231,w40,w19,w215],[w204,w1,w40,w19,w215],[w231,w1,w217,w40,w19,w215],[w231,w213,w2,w40,w19,w60],[w208,w2,w40,w19,w341,w215],[w208,w342,w2,w40,w19,w215],[w144,w208,w231,w40,w19,w215],[w208,w231,w213,w2,w19,w60],[w89,w208,w231,w19,w60,w215],[w144,w208,w231,w19,w215],[w208,w231,w2,w345,w19,w215],[w208,w2,w40,w19,w60,w252],[w208,w213,w2,w40,w19,w60],[w208,w343,w40,w19,w60,w215],[w89,w208,w40,w19,w60,w215],[w208,w62,w40,w19,w60,w215],[w208,w2,w40,w19,w344,w215],[w144,w208,w2,w40,w19,w215],[w144,w208,w40,w19,w60,w215],[w144,w208,w40,w19,w215],[w208,w2,w40,w345,w19,w215],[w346,w208,w2,w40,w19,w215],[w231,w204,w40,w19,w215],[w231,w217,w40,w19,w215],[w144,w231,w258,w40,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 196 [0xb71fe6f71f330055,0x3c0fe6fabc0f71fa,0x552fab2c0f52f71f,0xf3f6fb3ff6fac5ac,0xfab72f62fac07f21,0xabd4f00d82f21f72,0xac72fd4f62f007f0,0x2f100592f1a2f92f,0xf24c23cbe4f4c4ca,0x39fb2f217f4c4cc0,0x37f4c24c4cf4f27f,0x5f05fe1ff4f6bf4c,0x7bff4f39fb2f24c1,0x4c4cf0fe1f17fc0f,0x7fc2f247fc2f25f2,0x2f25fab24cd2fab5,0x1fab81f45fac35fc,0x35fc0f2ac255fac8,0x67f55f45f57fab22,0xf75f67fab65f4c4c,0x3fab95f85f249f85,0xf59f85f75fab24cc,0x4c224c4ce2f77fa5,0x5fb5fe2fd3f4c69f,0xfe2fa5f59f2279fc,0xab2221f65f2ac2d5,0xf95f92f62f92fe5f,0xff5facaca2f07fb5,0xe3fabf5f91]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w259,w144,w231,w40,w19,w215],[w144,w231,w347,w40,w19,w215],[w144,w231,w40,w348,w19,w215],[w349,w144,w231,w40,w19,w215],[w260,w231,w2,w40,w19,w60],[w262,w231,w2,w19,w60,w215],[w144,w265,w0,w1,w19,w215],[w0,w204,w1,w19,w29,w215],[w231,w0,w1,w217,w29,w215],[w144,w231,w0,w1,w19,w212],[w20,w0,w1,w19,w212,w60],[w144,w0,w267,w1,w19,w215],[w41,w0,w204,w1,w19,w215],[w41,w231,w0,w1,w217,w215],[w231,w0,w207,w1,w19,w215],[w350,w0,w204,w1,w19,w215],[w0,w207,w204,w1,w19,w215],[w0,w204,w1,w19,w351,w215],[w352,w0,w204,w1,w19,w215],[w250,w0,w204,w1,w19,w215],[w0,w353,w204,w1,w19,w215],[w354,w0,w204,w1,w19,w215],[w0,w204,w1,w348,w19,w215],[w349,w0,w204,w1,w19,w215],[w144,w0,w1,w19,w355,w215],[w144,w231,w1,w19,w274,w215],[w275,w144,w231,w1,w19,w215],[w144,w231,w0,w19,w276,w215],[w263,w231,w0,w1,w19,w215],[w231,w277,w2,w19,w60,w215],[w275,w20,w1,w19,w60,w215],[w144,w0,w1,w40,w19,w220],[w144,w0,w1,w205,w40,w19],[w28,w144,w0,w40,w19,w220],[w28,w144,w0,w205,w40,w19],[w28,w0,w217,w40,w19,w215],[w232,w1,w40,w19,w215],[w292,w1,w217,w40,w19,w215],[w356,w144,w0,w1,w19,w215],[w144,w0,w1,w40,w19,w357],[w144,w358,w0,w1,w40,w19],[w0,w1,w40,w359,w19,w215],[w144,w279,w1,w40,w19,w215],[w0,w1,w217,w40,w29,w215],[w144,w0,w1,w40,w19,w212],[w360,w144,w0,w1,w40,w19],[w144,w0,w1,w361,w19,w215],[w362,w0,w1,w40,w19,w215],[w144,w281,w1,w40,w19,w215],[w41,w0,w1,w217,w40,w215],[w363,w144,w0,w1,w19,w215],[w144,w0,w1,w40,w282,w215],[w144,w364,w0,w1,w40,w215],[w0,w1,w40,w365,w19,w215],[w144,w366,w1,w40,w19,w215],[w144,w0,w1,w367,w19,w215],[w246,w0,w1,w40,w19,w215],[w0,w1,w217,w258,w40,w215],[w259,w0,w1,w217,w40,w215],[w144,w0,w1,w40,w19,w368],[w260,w144,w0,w1,w40,w19],[w261,w0,w1,w40,w19,w215],[w262,w144,w0,w1,w19,w215],[w0,w1,w369,w40,w19,w215],[w144,w370,w1,w40,w19,w215],[w144,w0,w371,w40,w19,w215],[w144,w372,w0,w40,w19,w215],[w144,w0,w1,w373,w19,w215],[w263,w0,w1,w40,w19,w215],[w28,w144,w281,w1,w19,w215],[w28,w144,w0,w1,w19,w374],[w28,w144,w0,w1,w375,w19],[w0,w1,w2,w285,w60,w215],[w286,w144,w0,w1,w222,w215],[w0,w1,w2,w19,w218,w60],[w286,w144,w0,w1,w205,w19],[w286,w28,w0,w1,w217,w215],[w89,w0,w1,w222,w60,w220],[w144,w0,w1,w19,w222,w220],[w0,w1,w2,w345,w222,w220]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 179 [0x87f8bf4c91fac89f,0x2f2ff3f58bfe3fac,0x2fab06ff3f0d035f,0x1f31f536b81f06ff,0xd55ff1f0dd5cb32f,0xbf03face5f082f50,0x20d16f0d931dfab9,0x4f00ab04f0097fab,0xf106b6b2a7f099f1,0x4ca7f99fa9f04c14,0xbb7fa9f87f3cb16b,0x1fd7fcbab71fc7fa,0x5ac4c224fab5ac37,0x7f1013f213f34f22,0xa1f23cbab16b81fe,0xf7f355f1023f223f,0x5f3cbcb23cb23ab2,0x9fe3fab08f91f01f,0xf01ab223cbab8bf8,0x18f26f6b53cb1087,0x9fb9f3cbe41df3cb,0x18f128fc9fc9f8db,0xcb38f38f28f6b22f,0x38fd9f351df]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w28,w254,w0,w1,w222,w215],[w28,w0,w1,w287,w19,w215],[w28,w144,w279,w1,w19,w215],[w28,w144,w0,w1,w19,w376],[w28,w144,w0,w1,w19,w377],[w288,w144,w0,w1,w289,w215],[w288,w144,w0,w1,w19,w220],[w28,w378,w0,w1,w19,w215],[w288,w28,w0,w1,w217,w215],[w89,w0,w1,w289,w205,w60],[w144,w0,w1,w289,w205,w19],[w0,w1,w2,w289,w205,w345],[w28,w254,w0,w1,w289,w215],[w28,w144,w0,w1,w205,w19],[w0,w1,w2,w290,w19,w60],[w291,w144,w0,w1,w19,w220],[w144,w0,w1,w205,w19,w220],[w28,w0,w1,w223,w19,w215],[w208,w0,w2,w19,w60,w220],[w28,w144,w292,w0,w19,w220],[w28,w144,w10,w1,w19,w220],[w28,w144,w11,w1,w19,w220],[w28,w144,w0,w1,w19,w220],[w28,w253,w0,w1,w19,w220],[w28,w254,w0,w1,w19,w220],[w28,w379,w0,w2,w19,w220],[w28,w0,w2,w225,w19,w220],[w28,w0,w1,w2,w223,w19],[w28,w0,w1,w223,w19,w60],[w144,w293,w0,w1,w19,w220],[w28,w144,w197,w1,w19,w220],[w28,w144,w198,w1,w19,w220],[w28,w144,w0,w225,w19,w220],[w28,w0,w1,w225,w19,w220],[w28,w0,w1,w217,w19,w220],[w28,w380,w0,w1,w19,w220],[w28,w144,w0,w1,w19,w381],[w28,w144,w0,w1,w223,w19],[w28,w0,w1,w223,w19,w220],[w28,w0,w1,w223,w19],[w28,w382,w0,w1,w19,w220],[w383,w28,w0,w1,w384,w19],[w28,w0,w1,w256,w19,w220],[w28,w0,w1,w385,w19,w220],[w28,w144,w366,w1,w19,w215],[w28,w144,w0,w386,w19,w215],[w387,w144,w0,w1,w205,w19],[w208,w0,w2,w205,w19,w60],[w28,w144,w292,w0,w205,w19],[w208,w1,w2,w205,w19,w60],[w28,w37,w1,w205,w19,w60],[w28,w144,w292,w1,w205,w19],[w28,w144,w10,w1,w205,w19],[w28,w144,w11,w1,w205,w19],[w28,w253,w0,w1,w205,w19],[w28,w254,w0,w1,w205,w19],[w28,w379,w0,w2,w205,w19],[w28,w0,w2,w205,w225,w19],[w144,w293,w0,w1,w205,w19],[w350,w144,w0,w1,w205,w19],[w28,w144,w197,w1,w205,w19],[w28,w144,w198,w1,w205,w19],[w28,w144,w0,w205,w225,w19],[w28,w0,w1,w205,w225,w19],[w28,w144,w0,w1,w296,w19],[w28,w144,w0,w1,w294,w19],[w28,w0,w1,w217,w205,w19],[w28,w0,w1,w256,w205,w19],[w37,w0,w1,w205,w19,w60],[w0,w227,w1,w2,w205,w60],[w144,w292,w0,w1,w205,w19],[w0,w1,w205,w225,w19],[w28,w144,w0,w1,w226,w215],[w28,w144,w0,w227,w1,w215],[w28,w144,w0,w1,w19,w301],[w28,w144,w0,w228,w1,w19],[w28,w232,w0,w1,w19,w215],[w28,w144,w208,w0,w19,w215],[w28,w292,w0,w217,w19,w215],[w28,w144,w208,w1,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 199 [0xdf18d551dffb38f0,0x3cb3cb48f5fb351,0xdfe9fc9fcb00fb9f,0xf94f48f0fb00f851,0xb10e36ffbe9f551d,0x3abf46f46fcb36f6,0x51dfcbcbabfc51df,0xfbbfcb58ff9ff9fc,0x1df36b38f356f3cb,0xbfcb9d9dcb3cb326,0xfcb00f00fcbcbfb,0xafcb68f3cb361df0,0xf33e9f6b33cb00f0,0xf361dfcb56f356,0xc51df0af68f3cbcb,0xbcb00fb7fd7fabab,0x6b851dfd9f6b78fc,0xf56f3bab58fd7fab,0xf46f5556f31af356,0xb376f88f88f66f66,0xcb44f3cb36ffbcbc,0xebffbcb3cb00fdbf,0xcb3dbf2af3fbf00f,0xfbf3cb300fcbc7f3,0xfb28fcb2afcb00f3,0x4f0cf071df3af39d,0xf330cfc7f3affb3c,0xfabfbabb70dfb70d,0x71dfab3abc4fcb3a,0xb4ce1f66ff9f24c0,0x88fa]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w28,w232,w1,w19,w215],[w28,w292,w1,w217,w19,w215],[w28,w0,w1,w313,w19,w215],[w28,w144,w0,w1,w314,w215],[w388,w28,w144,w0,w1,w215],[w28,w144,w0,w243,w19,w215],[w28,w144,w0,w1,w19,w357],[w28,w144,w358,w0,w1,w19],[w28,w0,w1,w359,w19,w215],[w28,w144,w308,w1,w19,w215],[w28,w0,w1,w217,w29,w215],[w28,w144,w0,w1,w19,w212],[w360,w28,w144,w0,w1,w19],[w0,w1,w2,w19,w297,w60],[w28,w362,w0,w1,w19,w215],[w28,w144,w389,w1,w19,w215],[w28,w41,w0,w1,w217,w215],[w28,w144,w0,w1,w282,w215],[w28,w144,w364,w0,w1,w215],[w28,w0,w1,w365,w19,w215],[w28,w144,w315,w1,w19,w215],[w28,w246,w0,w1,w19,w215],[w144,w0,w1,w19,w390,w215],[w391,w144,w0,w1,w19,w215],[w28,w144,w0,w19,w276,w215],[w392,w28,w144,w0,w19,w215],[w393,w144,w0,w1,w19,w215],[w144,w0,w1,w394,w19,w215],[w28,w0,w1,w369,w19,w215],[w28,w144,w370,w1,w19,w215],[w28,w144,w395,w1,w19,w215],[w28,w263,w0,w1,w19,w215],[w396,w0,w1,w226,w60,w215],[w37,w0,w1,w345,w226,w215],[w397,w0,w1,w226,w60,w215],[w37,w0,w1,w398,w226,w215],[w37,w0,w227,w1,w345,w215],[w37,w0,w399,w227,w1,w215],[w37,w0,w1,w345,w19,w301],[w396,w0,w228,w1,w19,w60],[w37,w0,w228,w1,w345,w19],[w144,w0,w227,w1,w226,w215],[w89,w0,w1,w226,w60,w301],[w144,w0,w1,w19,w226,w301],[w0,w1,w2,w345,w226,w301],[w254,w292,w0,w1,w226,w215],[w232,w0,w1,w19,w226,w215],[w292,w0,w1,w217,w226,w215],[w292,w0,w1,w300,w19,w215],[w144,w0,w1,w226,w301],[w0,w1,w2,w398,w226,w301],[w144,w232,w0,w1,w226,w215],[w232,w0,w1,w226,w215],[w144,w292,w0,w225,w226,w215],[w292,w0,w1,w300,w226,w215],[w144,w292,w0,w1,w211,w226],[w0,w1,w225,w226,w215],[w89,w0,w227,w228,w1,w60],[w144,w0,w227,w228,w1,w19],[w0,w227,w228,w1,w2,w345],[w397,w0,w227,w1,w60,w215],[w254,w292,w0,w227,w1,w215],[w232,w0,w227,w1,w19,w215],[w292,w299,w0,w1,w19,w215],[w292,w0,w227,w1,w217,w215],[w0,w227,w1,w2,w400,w215],[w0,w399,w227,w228,w1,w2],[w144,w0,w227,w228,w1],[w144,w232,w0,w227,w1,w215],[w232,w0,w227,w1,w215],[w292,w299,w0,w227,w1,w215],[w144,w292,w0,w227,w225,w215],[w144,w292,w0,w227,w1,w211],[w397,w0,w1,w19,w60,w301],[w254,w292,w0,w1,w19,w301],[w144,w232,w0,w1,w19,w301],[w232,w0,w1,w19,w301],[w144,w292,w0,w225,w19,w301],[w292,w0,w1,w217,w19,w301],[w144,w292,w0,w1,w224,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 231 [0x57f1cfab76fab24c,0xbcbcbfbcbfbcb3cb,0xb6b10b70dfab3abf,0xb4afcbfb34af48ff,0x8ffb6b105af6bfba,0x53cbcb3cb3ab3ab1,0x23cb330301cbcb8d,0x133cb001ead3cbcb,0x2cf33f33f98f054f,0xf0a8f4cf33f3cfcb,0x4f102d54f5cffb33,0xb3cf98f10fb2cf05,0x43fab86f33f26aff,0xfbab164fab33f4c2,0xf227afab54f4cf22,0x8f54feb0df6af0b8,0xb43fb8f64ffb86f9,0xb1f53f3b1f0e120f,0xb1c8f6cf8cb1f96f,0xf6b054f10e05b1f6,0xb1f096f6b098f153,0xe29afa6fab8afb1f,0x2200a6fab07cfab0,0xf6b54f98f22b6fab,0xcf7cf9af6b18cf8a,0xf9cfaafcba6f6b18,0x23cbcbbafab36b33,0x91df22c6fab6b6b2,0xb2cf6b3cf36b6af2,0x6b43f3291dfbaf36]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w1,w2,w19,w400,w301],[w397,w0,w228,w1,w19,w60],[w254,w292,w0,w228,w1,w19],[w144,w232,w0,w228,w1,w19],[w232,w0,w228,w1,w19],[w144,w292,w278,w0,w1,w19],[w144,w292,w0,w228,w225,w19],[w292,w0,w228,w1,w217,w19],[w0,w228,w1,w225,w19],[w0,w1,w2,w19,w401,w60],[w232,w0,w1,w19,w29,w215],[w292,w0,w1,w217,w29,w215],[w144,w292,w0,w1,w19,w212],[w37,w0,w1,w19,w212,w60],[w41,w232,w0,w1,w19,w215],[w41,w292,w0,w1,w217,w215],[w292,w303,w0,w1,w19,w215],[w292,w232,w278,w0,w1,w19],[w303,w232,w0,w1,w19,w215],[w232,w0,w1,w19,w402,w215],[w403,w232,w0,w1,w19,w215],[w232,w299,w0,w1,w19,w215],[w404,w232,w0,w1,w19,w215],[w232,w0,w1,w19,w405],[w232,w278,w0,w1,w19,w215],[w232,w278,w0,w1,w19],[w232,w0,w1,w348,w19,w215],[w349,w232,w0,w1,w19,w215],[w144,w0,w1,w19,w406,w215],[w275,w144,w292,w1,w19,w215],[w263,w292,w0,w1,w19,w215],[w275,w37,w1,w19,w60,w215],[w407,w144,w0,w1,w29,w215],[w144,w307,w0,w1,w215],[w144,w0,w1,w29,w357],[w0,w1,w359,w29,w215],[w279,w0,w1,w225,w19,w215],[w279,w0,w1,w217,w215],[w308,w0,w1,w225,w19,w215],[w0,w1,w225,w19,w212],[w0,w408,w1,w225,w19,w215],[w144,w309,w0,w1,w19,w409],[w144,w41,w309,w0,w1,w215],[w309,w0,w1,w225,w19,w215],[w298,w0,w1,w19,w215],[w281,w0,w280,w1,w19,w215],[w0,w280,w1,w19,w215],[w281,w0,w1,w217,w215],[w0,w1,w410,w225,w19,w215],[w312,w144,w0,w1,w19,w411],[w312,w0,w1,w2,w314,w60],[w312,w315,w1,w2,w19,w60],[w312,w144,w0,w1,w19,w412],[w312,w0,w1,w225,w19,w215],[w144,w0,w1,w282,w411],[w315,w0,w1,w2,w282,w60],[w144,w0,w1,w282,w412],[w0,w1,w225,w282,w215],[w413,w0,w1,w19,w215],[w0,w1,w414,w19,w215],[w144,w415,w0,w1,w19,w215],[w144,w0,w1,w277,w19,w215],[w144,w416,w0,w1,w19,w215],[w144,w417,w0,w1,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 199) (nx := stop_x_4) (decHints stop_P 295 [0xbcb491df391df3cb,0xfab33cbc6fabb1ff,0xfc6f2253facf22c6,0xdfcbbcfa6ffbcbbc,0xffb53ffbcb9afeb0,0x6bb70dfb70df3296,0xf1f01abccf31f2d0,0x36b6b1d8fccffb6b,0x2dfb6b01f2f0dd53,0xbaf32dacf6b05cf5,0x2d4cbcfb6f7af24f,0xfab00caf6b0dcfab,0xbcbcbc6fdaf6b0ec,0xcaf1e33eabc6f6b6,0x6bfcf4c1cf24fdaf,0xcb0116b30fcf226b,0xabfb0020e91df03,0x1002abfb0200fb02,0x3f11001134f01100,0xfe7ff91df21148f1,0x1660df0e1660dfd8,0x2ab3e8f30e10a1df,0x4c6beaf00dddd3cb,0xddd26fa1f54c05af,0x18f23f00111e0d,0x8f74f74ffaf36b6b,0xfb3ab3232f8fc4ff,0xfbabab3309fab0e3,0xb3230bfababa0fab,0x7fabfb320bfab33f,0x113ab1122123ab2f,0xdf4c0eab300dddd,0xb34c03abab3ab3eb,0x5006b3006b3dddd6,0x3cb0a9fcb0dd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2) ++ stop_d_5_3) ++ stop_d_5_4) ++ stop_d_5_5)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4) stop_l_5_5)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 464 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w418,w0,w2,w3,w60,w215],[w190,w0,w2,w3,w19,w419,w60],[w230,w190,w0,w2,w3,w19,w60],[w190,w0,w2,w3,w19,w238,w60],[w231,w2,w3,w19,w274,w60,w215],[w190,w2,w3,w19,w274,w60,w215],[w275,w190,w2,w3,w19,w60,w215],[w230,w0,w59,w2,w3,w19,w60],[w275,w59,w2,w3,w19,w60,w215],[w71,w0,w2,w3,w60,w319],[w22,w0,w2,w3,w420,w60],[w230,w231,w0,w1,w2,w19,w60],[w230,w0,w1,w2,w40,w19,w60],[w28,w230,w0,w1,w2,w19,w60],[w292,w230,w0,w1,w2,w19,w60],[w144,w230,w0,w1,w19],[w421,w71,w0,w2,w3,w60,w215],[w422,w71,w0,w2,w3,w60,w215],[w316,w71,w0,w2,w3,w60],[w71,w0,w1,w2,w3,w60,w215],[w71,w0,w1,w2,w60,w215],[w4,w71,w0,w2,w60,w215],[w71,w0,w2,w3,w344,w215],[w144,w71,w0,w2,w3,w215],[w239,w22,w0,w1,w2,w60,w215],[w144,w22,w0,w1,w34,w215],[w22,w0,w1,w2,w238,w60],[w22,w0,w317,w2,w3,w215],[w144,w22,w0,w2,w3,w238],[w231,w0,w2,w233,w19,w60,w215],[w28,w0,w2,w233,w19,w60,w215],[w144,w0,w1,w233,w19,w215],[w28,w318,w0,w2,w19,w60,w215],[w144,w318,w0,w1,w19,w215],[w231,w22,w2,w40,w19,w60,w215],[w144,w231,w22,w0,w1,w19,w215],[w234,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w40,w19,w60,w319],[w144,w22,w0,w1,w40,w19,w215],[w28,w0,w1,w2,w19,w60,w319],[w28,w144,w22,w0,w1,w19,w215],[w0,w1,w2,w237,w19,w60,w215],[w144,w292,w22,w0,w1,w19,w215],[w0,w1,w2,w29,w60,w319],[w144,w22,w0,w1,w29,w215],[w22,w0,w1,w2,w212,w60],[w22,w0,w1,w217,w215],[w320,w0,w1,w2,w19,w60,w215],[w144,w231,w0,w1,w19,w34,w215],[w231,w0,w1,w2,w19,w238,w60],[w0,w1,w2,w321,w19,w60,w215],[w28,w0,w1,w26,w19,w60,w215],[w28,w144,w0,w1,w19,w34,w215],[w28,w0,w1,w2,w19,w238,w60],[w322,w28,w0,w1,w2,w19,w60],[w144,w0,w423,w1,w19,w215],[w144,w239,w0,w1,w19,w215],[w0,w1,w317,w19,w215],[w144,w0,w1,w19,w238],[w0,w1,w27,w40,w19,w60,w215],[w28,w0,w1,w27,w19,w60,w215],[w41,w0,w1,w27,w60,w215],[w23,w0,w1,w2,w325,w60,w215],[w23,w144,w74,w0,w1,w215],[w231,w0,w241,w2,w19,w60,w215],[w28,w0,w241,w2,w19,w60,w215],[w144,w0,w1,w241,w19,w215],[w28,w0,w327,w2,w19,w60,w215],[w144,w0,w327,w1,w19,w215],[w23,w231,w2,w40,w19,w60,w215],[w23,w144,w231,w0,w1,w19,w215],[w23,w144,w0,w1,w40,w19,w215],[w23,w28,w144,w0,w1,w19,w215],[w23,w144,w292,w0,w1,w19,w215],[w23,w144,w41,w0,w1,w215],[w242,w0,w1,w19,w215],[w23,w0,w1,w217,w215],[w144,w0,w1,w325,w19,w215],[w0,w1,w2,w329,w325,w19,w60],[w424,w0,w1,w2,w325,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 808 [0x44bc001e91e21e7b,0xffc7b997b83f99bc,0xf10fdc130df83f83,0x41fe0f41f30d0f10,0xf3b63f84f3b9b93f,0x8d9e0f0f3001c22,0x4f93fe0f1e05e33e,0xcccc994bc5e0f0f8,0x4bcdc130dfd6fa3f,0xfd00b0ba3f9c8c0b,0xf1c0b0b00b01f1e0,0x130df720df00d6,0xdcfc1e4bc4bcbc44,0xe08d032f0001f8c0,0xe001f1010e051f10,0xb0b1161f6b132f11,0x170f10b0b83f83f0,0xc05b5b445b461f1e,0xdc3e5b6d5b0051f8,0x3ca0f81161fad1fc,0xf2e05dd58d8d011f,0x214d111fa0f00d1,0xd2042f3cbcb3023e,0x1e2124d21e08d208,0xe242f232cb200220,0xa4f94fb0f41f9b00,0xfe0fab2a0f010212,0xc4f9bb4feb5825b0,0x1b0f93fc4fb4f29f,0xf012110e6f71f4b0,0xe6f42f11fc0ffb5b,0x1ff6f3b4b852f84f,0xf0fabfb5bf0152f2,0xf2e09c9b9b09b09b,0x62f9b9c0fd9b9b07,0xdf10e08d0e01e9b,0x7fab0102210e046,0xb1172f6b1004c100,0xc9b62f9c160df0b0,0x72f1e170f10b0b9,0x4e05052e0d1f0010,0xb3e021fc0f29fa4f,0xe6b0e0460df001e6,0xdd4f82f5eb521e01,0xedaba2f4c82f92f0,0xdf4b3be4fa2f6c31,0x7cfb6be4f7c1ce60,0x3bd60df39fb2f17f,0x127f2139f4b1cb2f,0x211e24c27c021e12,0xfdd515152132cb20,0x7c1e137f0e1ddf4,0x4c3cbcb321101120,0x17f4c92f0e132f4c,0xfb00e151f0e0114c,0xb0110dd2e1fb6b6b,0x3e1501150fb6b6bf,0xca2f9e16bf4e1010,0x1e31e161f14cb2f4,0xdf80f21e11e31e1,0xf1e2000b0b7c1c77,0x8d4e001f01011ce1,0xc05f86b00e1f10e0,0xfdd57bf0e115f1c3,0xf11c2f2e1515dd25,0xbfb1e1204d015f05,0x47f1c3cbcb30112f,0x2204d21e12157f21,0xbcb22022111e247f,0xb2acab0e2123322c,0x21020d35fd2fb3fd,0xfd2f0181f45f205f,0x1d2f67f52f80f55,0x147f15f7c65f0201,0xb4f2d85f75ffb6b0,0x3f01fb6b0195f49f,0xf1e01ab220e0100c,0x1004c008d0e0280d,0x500e1dd1100116b0,0x65f55f35f1e15011,0xfb6b6bfb011085f,0xfb6b6bfbc3f00e1,0x1f7e1c2f110e0101,0x110095f75f67f8,0xdf00e10fb6b6bfb,0xd01010fb6b6bfb28,0x7c124c4c2e05dd58,0x2006b6b1e0e1f01,0x9f3cbcb6bcb3359f,0x6b3b4b5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w144,w425,w0,w1,w19,w215],[w144,w74,w231,w0,w1,w19,w215],[w28,w144,w74,w0,w1,w19,w215],[w231,w0,w2,w330,w19,w60,w215],[w28,w0,w2,w330,w19,w60,w215],[w144,w0,w1,w330,w19,w215],[w28,w331,w0,w2,w19,w60,w215],[w144,w331,w0,w1,w19,w215],[w231,w333,w2,w40,w19,w60,w215],[w144,w231,w333,w0,w1,w19,w215],[w144,w333,w0,w1,w40,w19,w215],[w28,w144,w333,w0,w1,w19,w215],[w0,w1,w2,w334,w19,w60,w215],[w333,w0,w227,w1,w2,w60,w215],[w144,w292,w333,w0,w1,w19,w215],[w335,w0,w1,w2,w244,w19,w60],[w336,w0,w1,w2,w244,w19,w60],[w144,w0,w1,w244,w19,w215],[w144,w426,w0,w1,w19,w215],[w0,w1,w2,w338,w19,w60,w215],[w144,w339,w231,w0,w1,w19,w215],[w28,w144,w339,w0,w1,w19,w215],[w231,w0,w1,w2,w205,w19,w60],[w28,w231,w2,w40,w19,w60,w215],[w28,w144,w231,w0,w1,w19,w215],[w28,w231,w1,w2,w205,w19,w60],[w28,w144,w231,w1,w19,w215],[w144,w292,w231,w0,w19,w215],[w231,w0,w247,w1,w19,w60,w215],[w20,w0,w1,w19,w248,w60,w215],[w20,w251,w0,w1,w19,w60,w215],[w20,w231,w40,w19,w60,w215],[w231,w2,w40,w19,w248,w60,w215],[w144,w231,w0,w1,w19,w248,w215],[w231,w0,w1,w2,w19,w206,w60],[w251,w231,w2,w40,w19,w60,w215],[w144,w251,w231,w0,w1,w19,w215],[w208,w0,w1,w2,w19,w60,w215],[w144,w231,w0,w1,w40,w19,w215],[w208,w231,w0,w2,w19,w60,w215],[w208,w0,w2,w19,w60,w215],[w231,w0,w343,w40,w19,w60,w215],[w144,w231,w0,w40,w19,w215],[w208,w1,w2,w40,w19,w60,w215],[w208,w1,w2,w19,w60,w215],[w231,w2,w40,w19,w29,w60,w215],[w41,w231,w2,w40,w19,w60,w215],[w144,w231,w1,w40,w19,w215],[w208,w231,w2,w40,w19,w60,w215],[w208,w231,w2,w19,w60,w215],[w208,w2,w40,w19,w60,w215],[w231,w343,w40,w19,w60,w215],[w144,w231,w40,w19,w215],[w231,w2,w258,w40,w19,w60,w215],[w259,w231,w2,w40,w19,w60,w215],[w231,w2,w347,w40,w19,w60,w215],[w231,w2,w40,w348,w19,w60,w215],[w349,w231,w2,w40,w19,w60,w215],[w265,w0,w1,w2,w19,w60,w215],[w144,w231,w0,w1,w19,w29,w215],[w231,w0,w1,w2,w19,w212,w60],[w0,w267,w1,w2,w19,w60,w215],[w144,w41,w231,w0,w1,w19,w215],[w231,w0,w204,w1,w19,w215],[w0,w204,w1,w19,w215],[w231,w0,w1,w217,w19,w215],[w144,w231,w0,w1,w348,w19,w215],[w349,w144,w231,w0,w1,w19,w215],[w0,w1,w2,w19,w355,w60,w215],[w231,w1,w2,w19,w274,w60,w215],[w275,w231,w1,w2,w19,w60,w215],[w231,w0,w2,w19,w276,w60,w215],[w0,w1,w2,w40,w19,w60,w220],[w0,w1,w2,w205,w40,w19,w60],[w28,w144,w0,w1,w40,w19,w215],[w28,w0,w2,w40,w19,w60,w220],[w28,w0,w2,w205,w40,w19,w60],[w28,w0,w343,w40,w19,w60,w215],[w28,w144,w0,w40,w19,w215],[w144,w292,w1,w40,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 799 [0xe27c2121e0208d20,0xab0224c32cb20200,0xfb6b82f4ce4fa5f2,0xdd569f3e2f3c77f8,0xdcbe2f77f33fb335,0xb323301101e32cb4,0x33fb323b5f23d3f3,0x23220210e2cb24d2,0xb330e23abd3f2332,0xf3cb32cb279fc5fa,0xb33cbc5fabc5f277,0xd5fd3fe2f3cb2cbc,0xcb6bfbd5fe5f6b4b,0x9f3b3be3f91ff5f3,0xc33fb335dd58bf38,0x33e3f3cb7ccb24c4,0xe30110389f33fbfb,0x2387f233fb3289f1,0x210e27c2cb233fb3,0xf3f322fb24c32320,0xbab4ccb3f3ff2f3b,0x9bf1f31f3bd06f3c,0xff1fab4c03fed31f,0x1df31f3b203f4c9b,0xbac203f527c16f93,0xdf97f2e80df16fa,0xdfab04fe80df2e8,0x2090df2090df22e8,0x2090dfab14f090df,0xf50d4c2e2ac4c252,0x299f02fa7f8c0099,0x529ba9fdb73fad0d,0xe2a7f282db73f8c0,0xdb19f88ed8b3fdb0,0xbc7fdbb3fb7fac22,0xf02234f0d24fd7f9,0xfc7f31a9fab13fb7,0xde7f2dbb3fac213,0xbe7f221f7f23fa1f,0x8f26f08fed6c83b4,0x3f18f490dfe41df1,0x6c28fc9fb9fed820,0xd9f22351df38f228,0x851dfe9f48f551df,0x9fc51dfabf46f36f,0xc4c4cacf9facb3fd,0x3facac58facac4ca,0xb0f2246f4c28f4c0,0x4cababc5f4cd2f4c,0xf9b86c56fcbfbbf8,0xe2361df28828261d,0x8fac2db0af68fdb0,0xb3fac9b1afdbb3f7,0xc2ac88f2ac66f2db,0x8f56f0e2acab76fa,0xab266f278f203f26,0xfbfebfeddbf9bab2,0x288283af9b86c2af,0x1cf0cfdb0e2071df,0x4f225af4af8822db,0x4cf3cf2cf33f98f5,0x254f0e26af5cfa8f,0xc19fb3fac0e2ac2e,0x3eac4c4cac86f0ea,0xfacacabacabac43f,0xe7f2b7f2a8f0cf2a,0x4c7af4c64fab2ab2,0xababb1f4cababb8f,0xdb2ac96f9b64f53f,0xcf6cb1fb8f7afb3f,0xb85253fb3fdb2ac6,0xdf0da6f8afc8f25e,0xab9af78fc8f22790,0xeb8529af1af317cf,0x990df0db6f24b3b5,0xf266f22b6faaf8cf,0x2d7f0e250d297f9b,0x86f2f9fab2ab223f,0xd0da1f9cf0e20d22,0xf88fe41df20dbaf0,0xf45fd4f94f297f9b,0x50d2f2fabab79fa5,0x1df291df0c6f250d,0xfababacf0491df39,0xab2ab28cf28af2bc,0xf7c04fd8fababccf,0xe0a1f0e134f02d14,0xbcb300f7f0e124f0,0x4f04f43f76f58f3c,0x90df790df81fa4f1,0xf2ccf0d0daafa6f9,0xecfcafb1fcb302dc,0x8f216b20dfcf2daf,0x6ced0bdcf53f3cbd,0xff91dfe91df3bcaf,0x1f0a1df9bdaf6cec,0xdfe8f0a1df2e8f3,0xfeaf4b9b24c03fd9,0x4cc90df52faf3b31,0xf54d7cac4c03fc1f,0xfc1f4cc1f4cfafea,0xf4c4cc1fc1f74fc1,0xdf2f90dff8f2f90d,0xc22f90dfab09ff90,0x4c2e254d2a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w335,w144,w0,w1,w40,w19,w215],[w356,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w40,w19,w60,w357],[w358,w0,w1,w2,w40,w19,w60],[w144,w0,w427,w1,w40,w19,w215],[w279,w1,w2,w40,w19,w60,w215],[w0,w1,w343,w40,w29,w60,w215],[w144,w0,w1,w40,w19,w29,w215],[w0,w1,w2,w40,w19,w212,w60],[w360,w0,w1,w2,w40,w19,w60],[w0,w1,w2,w361,w19,w60,w215],[w428,w144,w0,w1,w40,w19,w215],[w281,w1,w2,w40,w19,w60,w215],[w41,w0,w1,w343,w40,w60,w215],[w144,w41,w0,w1,w40,w19,w215],[w363,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w40,w282,w60,w215],[w364,w0,w1,w2,w40,w60,w215],[w144,w0,w429,w1,w40,w19,w215],[w366,w1,w2,w40,w19,w60,w215],[w144,w0,w1,w40,w19,w215,w412],[w0,w1,w2,w367,w19,w60,w215],[w336,w144,w0,w1,w40,w19,w215],[w144,w430,w0,w1,w40,w19,w215],[w0,w1,w217,w40,w19,w215],[w144,w0,w1,w258,w40,w19,w215],[w259,w144,w0,w1,w40,w19,w215],[w144,w0,w1,w347,w40,w19,w215],[w431,w144,w0,w1,w40,w19,w215],[w144,w0,w1,w40,w348,w19,w215],[w144,w0,w1,w40,w19,w215,w432],[w433,w144,w0,w1,w40,w19,w215],[w349,w144,w0,w1,w40,w19,w215],[w0,w1,w2,w40,w19,w60,w368],[w260,w0,w1,w2,w40,w19,w60],[w262,w0,w1,w2,w19,w60,w215],[w370,w1,w2,w40,w19,w60,w215],[w0,w371,w2,w40,w19,w60,w215],[w372,w0,w2,w40,w19,w60,w215],[w0,w1,w434,w40,w19,w60,w215],[w0,w1,w2,w373,w19,w60,w215],[w0,w1,w435,w40,w19,w60,w215],[w28,w281,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w374],[w28,w0,w1,w2,w375,w19,w60],[w286,w0,w1,w2,w222,w60,w215],[w286,w0,w1,w2,w205,w19,w60],[w286,w28,w144,w0,w1,w19,w215],[w0,w1,w2,w19,w222,w60,w220],[w28,w89,w0,w1,w222,w60,w215],[w28,w144,w0,w1,w19,w222,w215],[w28,w0,w1,w2,w345,w222,w215],[w28,w279,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w376],[w28,w0,w1,w2,w19,w377,w60],[w288,w0,w1,w2,w289,w60,w215],[w288,w0,w1,w2,w19,w60,w220],[w288,w28,w144,w0,w1,w19,w215],[w0,w1,w2,w289,w205,w19,w60],[w28,w89,w0,w1,w289,w60,w215],[w28,w144,w0,w1,w289,w19,w215],[w28,w0,w1,w2,w289,w345,w215],[w28,w0,w1,w2,w205,w19,w60],[w291,w0,w1,w2,w19,w60,w220],[w291,w28,w144,w0,w1,w19,w215],[w0,w1,w2,w205,w19,w60,w220],[w28,w144,w0,w1,w19,w215,w220],[w28,w292,w0,w2,w19,w60,w220],[w28,w10,w1,w2,w19,w60,w220],[w28,w11,w1,w2,w19,w60,w220],[w28,w0,w1,w2,w19,w340,w220],[w28,w140,w0,w1,w2,w19,w220],[w28,w0,w1,w343,w19,w60,w220],[w28,w89,w0,w1,w19,w60,w220],[w28,w0,w1,w62,w19,w60,w220],[w28,w0,w1,w2,w19,w344,w220],[w28,w144,w0,w1,w2,w19,w220],[w28,w144,w0,w1,w19,w60,w220],[w28,w144,w0,w1,w19,w220],[w28,w0,w1,w384,w19,w60,w220]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 405 [0xa1df80bf3cbabd5f,0xbf2aa1df9a1df88,0xdf1bf89a1df8a1df,0x4a0df80fca1df3a0,0xdf0110104c1bf78f,0xda1df1afea1dfda1,0xdfea1df9b0b160df,0xa1df0b1df3b4bfa1,0xf21b1df2826a0dff,0xdf4c2b1df7a0df80,0xdf3b1066f10101b1,0xdf83b9b4b1df83b1,0xdf2aa0df6b1df5b1,0x3cb5b1df4b1df3b1,0x34c7b1dfab7b1df8,0xf4b8b1df3cbcb3cb,0xdf3cb28b1df9b1d,0xb3abcb3cb3ababca,0x9f74f43f76f58fc,0x4a0df67f29f09f2d,0xfca1df74f7c7a0df,0xdf80f80f10102b1d,0xb3011bb1df100ab1,0x1df164fab1df3cbc,0xfeb1df04cdb1dfcb,0x8f4c17afbb1df080,0xb1f4ccbab334ccbb,0xfcb3100fb1df4c0,0xf4c1c1dfab0c1df8,0xc1df3cb3c1df2c1d,0xcb3abfb0fb04c114,0x3f6b16b180f5c1df,0x96fcb1df9b3cb105,0xdf8fb1df6cfdb1df,0x1df4b9b2c1df81c1,0x4c1df1c4b80f9b3c,0xf26b3c3b9d80f24b,0xb4b7c1df3b4b6c1d,0xac1df9c1df8c1df3,0x6c1df1cc1dfbc1df,0x1df8c1df7c1df11f,0xfdc1dfcc1df6b0ac,0xfc1df9dea0dfec1d,0xec1df000fcb0d1df,0xdf01ac1df1d1df1c,0xd1df7c1d1dffbfc1,0x3c1d1df1c0d1df02,0x4b4d1df3b4b3d1df,0xf8c9c1df05d1df3b,0x1dfcb00f4b9d6d1d,0xf7c8d1df07d1dfbc,0xd1df4d1df15f3d1d,0xdffb7d1df6d1df15,0x1dfbd1dfad1df9d1,0xdd1dfad1df6b0bcd,0xdfbd1df6b6d1df01,0xd1dfcd1df6b0bdd1,0x1dffd1df2b0df4bd,0xe1df2bfe2fabcb0e,0x1dfbd333b1e1df30,0xe1df7c31e1dfcb0e,0x1df4b4e1df3e1df2,0xc3bf33bf36e1df5e,0xf1c6bec1df8e1df1,0xbfae1df33bf39e1d,0xfbe1df3cb9d9dcb3,0xcb6e1df5e1dfce1d,0xcbde1df3cb00f00f,0xafababcb00fee1df,0x1dffc1df6b0a1dfe,0x1df31e1df2bf6b7d,0xf1df1f1df0f1dffe,0x4f1df3f1df9e1df2,0xf7f1df6f1df5f1df,0xab4e1dfeafab8f1d,0xaf1df9f1df3b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w28,w436,w0,w1,w19,w60,w220],[w28,w0,w1,w2,w345,w19,w220],[w346,w28,w0,w1,w2,w19,w220],[w28,w0,w1,w2,w19,w437,w220],[w383,w28,w0,w1,w2,w19,w220],[w28,w366,w1,w2,w19,w60,w215],[w28,w0,w386,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w220],[w387,w0,w1,w2,w205,w19,w60],[w387,w28,w144,w0,w1,w19,w215],[w28,w144,w0,w1,w205,w19,w215],[w28,w292,w0,w2,w205,w19,w60],[w28,w292,w1,w2,w205,w19,w60],[w28,w10,w1,w2,w205,w19,w60],[w28,w11,w1,w2,w205,w19,w60],[w28,w0,w1,w2,w205,w19,w340],[w28,w140,w0,w1,w2,w205,w19],[w28,w0,w1,w343,w205,w19,w60],[w28,w89,w0,w1,w205,w19,w60],[w28,w0,w1,w62,w205,w19,w60],[w28,w0,w1,w2,w205,w19,w344],[w28,w144,w0,w1,w2,w205,w19],[w28,w144,w0,w1,w205,w19,w60],[w28,w144,w0,w1,w205,w19],[w28,w0,w1,w2,w205,w345,w19],[w346,w28,w0,w1,w2,w205,w19],[w292,w0,w1,w2,w205,w19,w60],[w144,w0,w1,w205,w19],[w28,w0,w1,w2,w226,w60,w215],[w28,w0,w227,w1,w2,w60,w215],[w28,w0,w1,w2,w19,w60,w301],[w28,w0,w228,w1,w2,w19,w60],[w28,w144,w292,w0,w1,w19,w215],[w28,w208,w0,w2,w19,w60,w215],[w28,w292,w0,w343,w19,w60,w215],[w28,w144,w292,w0,w19,w215],[w28,w208,w1,w2,w19,w60,w215],[w28,w144,w292,w1,w19,w215],[w28,w144,w0,w1,w19,w215,w411],[w28,w0,w1,w438,w19,w60,w215],[w28,w0,w1,w2,w314,w60,w215],[w388,w28,w0,w1,w2,w60,w215],[w28,w0,w243,w2,w19,w60,w215],[w335,w28,w144,w0,w1,w19,w215],[w28,w0,w1,w2,w19,w60,w357],[w28,w358,w0,w1,w2,w19,w60],[w28,w144,w0,w427,w1,w19,w215],[w0,w1,w2,w19,w29,w60,w220],[w28,w308,w1,w2,w19,w60,w215],[w28,w0,w1,w343,w29,w60,w215],[w28,w144,w0,w1,w19,w29,w215],[w28,w0,w1,w2,w19,w212,w60],[w360,w28,w0,w1,w2,w19,w60],[w428,w28,w144,w0,w1,w19,w215],[w28,w389,w1,w2,w19,w60,w215],[w28,w41,w0,w1,w343,w60,w215],[w28,w144,w41,w0,w1,w19,w215],[w28,w0,w1,w2,w282,w60,w215],[w28,w364,w0,w1,w2,w60,w215],[w28,w144,w0,w429,w1,w19,w215],[w28,w315,w1,w2,w19,w60,w215],[w28,w144,w0,w1,w19,w215,w412],[w336,w28,w144,w0,w1,w19,w215],[w28,w144,w430,w0,w1,w19,w215],[w28,w0,w1,w217,w19,w215],[w28,w144,w0,w1,w348,w19,w215],[w28,w144,w0,w1,w19,w215,w432],[w433,w28,w144,w0,w1,w19,w215],[w349,w28,w144,w0,w1,w19,w215],[w0,w1,w2,w19,w390,w60,w215],[w391,w0,w1,w2,w19,w60,w215],[w28,w0,w2,w19,w276,w60,w215],[w392,w28,w0,w2,w19,w60,w215],[w393,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w394,w19,w60,w215],[w28,w370,w1,w2,w19,w60,w215],[w28,w395,w1,w2,w19,w60,w215],[w28,w0,w1,w434,w19,w60,w215],[w28,w0,w1,w435,w19,w60,w215],[w37,w0,w1,w19,w226,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 429 [0xf1c6b0d1df4f1df3,0xf1df31cbf1df9e1d,0xf3caf1dfbdcf1df4,0x3bf3bef1df3cdf1d,0xdf1df3ff1dffd1df,0xbff1dfcb3bfef1df,0x2dfff1df1e1df3c,0x302df202df102df0,0x2df502df3b402df,0x2df9d2bf9b2bf9b6,0x802dfad1df1c9d70,0xf2bf902df9d2bfcb,0xdfa02dfcb44f3344,0x3bdbd3cb602df502,0xf16f3c02dfb02df3,0x1e1df3bfe8ffaff1,0xbd1dffbfbcc1dfcb,0xff02dfe02dfd02df,0xdf212df112df012d,0xdffaf16f312df802,0xd1df1ccb402df102,0x2df9d412df802dfc,0xbd612df1c3b91f51,0xe3812df3e3712df3,0x12df2bfe8ff1ffb8,0x31efb1e31efb1e37,0x2df9b912df1c9b1e,0x12df91f4ba12df61,0xfab18fc12df3b9bb,0xdf6b0dfd12df712d,0x2dfb12dfa12df912,0x2df3e1df84c2c1,0xf4c5b0dfd9fe12df,0xdf2246f4ce12df90,0xf4c4c90f102df4e1,0x90f90ff12df90f90,0x2df202df9b6c3e4c,0xab24c68f2022df02,0xf122df290f402df,0x290fab222df90f29,0xf322df7cf3f3cb3e,0x4b7c34b522df422d,0x522df1c4b422df9c,0xf1df323cb622df4b,0x2df9c4b3cb622dfe,0xfa1df822df3b9b72,0xdf722df922dffbab,0xfcb6b9d4b6b822,0x1c6ba22df4b160df,0xcb22dffb6b011001,0xa22df3d1df8b0df7,0xbe22dfd22dfc22df,0xfd22df4b1cc22df3,0xdf26bfbabf22df0b,0xb6b0101109c6b032,0x2df132df9b0df7cf,0x232df3b9b6c1df03,0xcb8b1df332df3b9b,0x332df232df432df3,0x3cbcb33cb532df4b,0xf3b1df532dfdf1df,0x3cb3cbcb33cb632d,0x107d74f0d04fabab,0x19d1df100dc1df01,0xdfcb6bcb3f1df301,0x12df74f04ffb3312,0xb0df75fc0f222dff,0x132dfb22df9b0df8,0x832df732df07c7c,0x3cba32df932df3cb,0xdf7cc32df11b32df,0xfb0f32dfe32dfd32,0x42df6b16b13cbfb0,0xeb732df53b3cb7c0,0xdf3b832df0b4b4b5,0xdf3b4ba32df3b932,0x32df4b3bc32dfb32,0x9d7c1c4bf32df4be,0xfad2d2142df27c3b,0xdb02fdb242d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w37,w0,w1,w226,w60,w215],[w37,w0,w227,w1,w19,w60,w215],[w37,w0,w227,w1,w60,w215],[w37,w0,w1,w19,w60,w301],[w37,w0,w228,w1,w19,w60],[w292,w396,w0,w1,w19,w60,w215],[w0,w227,w1,w2,w226,w60,w215],[w0,w1,w2,w19,w226,w60,w301],[w89,w292,w0,w1,w226,w60,w215],[w144,w292,w0,w1,w19,w226,w215],[w292,w0,w1,w2,w345,w226,w215],[w0,w1,w2,w226,w60,w301],[w144,w292,w0,w1,w226,w215],[w292,w0,w1,w2,w398,w226,w215],[w144,w0,w1,w226,w215],[w0,w227,w228,w1,w2,w19,w60],[w89,w292,w0,w227,w1,w60,w215],[w144,w292,w0,w227,w1,w19,w215],[w292,w0,w227,w1,w2,w345,w215],[w0,w227,w1,w2,w60,w301],[w0,w227,w228,w1,w2,w60],[w292,w0,w399,w227,w1,w2,w215],[w144,w292,w0,w227,w1,w215],[w144,w0,w227,w1,w215],[w89,w292,w0,w1,w19,w60,w301],[w144,w292,w0,w1,w19,w301],[w292,w0,w1,w2,w345,w19,w301],[w89,w292,w0,w228,w1,w19,w60],[w144,w292,w0,w228,w1,w19],[w292,w0,w228,w1,w2,w345,w19],[w144,w0,w228,w1,w19],[w0,w1,w2,w19,w29,w60,w301],[w144,w292,w0,w1,w19,w29,w215],[w292,w0,w1,w2,w19,w212,w60],[w144,w41,w292,w0,w1,w19,w215],[w292,w232,w0,w1,w19,w215],[w232,w0,w1,w19,w215],[w292,w0,w1,w217,w19,w215],[w144,w292,w0,w1,w348,w19,w215],[w349,w144,w292,w0,w1,w19,w215],[w0,w1,w2,w19,w406,w60,w215],[w275,w292,w1,w2,w19,w60,w215],[w144,w0,w1,w439,w19,w215],[w407,w0,w1,w2,w29,w60,w215],[w407,w144,w0,w1,w19,w215],[w144,w358,w0,w1,w19],[w307,w0,w1,w2,w60,w215],[w0,w1,w2,w29,w60,w357],[w144,w0,w427,w1,w29,w215],[w0,w1,w359,w19,w215],[w144,w279,w0,w1,w19,w215],[w144,w308,w0,w1,w19,w215],[w0,w1,w217,w29,w215],[w144,w0,w1,w19,w212],[w144,w0,w408,w1,w19,w215],[w309,w0,w1,w2,w19,w60,w409],[w41,w309,w0,w1,w2,w60,w215],[w144,w309,w0,w1,w19,w215],[w428,w144,w41,w0,w1,w215],[w362,w0,w1,w19,w215],[w144,w0,w389,w1,w19,w215],[w440,w281,w0,w1,w19,w60,w215],[w144,w281,w0,w1,w19,w215],[w41,w0,w1,w217,w215],[w41,w370,w0,w1,w2,w60,w215],[w41,w0,w1,w434,w60,w215],[w144,w0,w1,w410,w19,w215],[w312,w0,w1,w2,w19,w60,w411],[w312,w0,w1,w2,w19,w60,w412],[w312,w144,w0,w1,w19,w215],[w0,w1,w2,w282,w60,w411],[w0,w1,w2,w282,w60,w412],[w144,w0,w1,w282,w215],[w144,w364,w0,w1,w215],[w0,w1,w365,w19,w215],[w144,w0,w441,w1,w19,w215],[w144,w442,w0,w1,w19,w215],[w144,w0,w1,w19,w274,w215],[w275,w144,w0,w1,w19,w215],[w144,w0,w1,w19,w276,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 1451 [0x8addb0e2342df288,0xf8c0252db442df1e,0x28802db542dfdb02,0x8db642df888cdb0e,0x8cbdb0e26b24b4b8,0x42df288db742df1e,0xb942df1e83db0e28,0xf6b8c00142df52dd,0x2dbad0b273f842d,0x2b42df2db8ca42df,0xcbdbd42dfc42df9d,0xad10e42df342dfdb,0x42dff42df1cb42df,0xf22152df2d052dfe,0x42dffbc42df0a42d,0x42df1cd42df0ad12,0xe2b42df288286c8e,0xfdb352df252dfdb0,0x2652df552df2452d,0x52dfab752dfe42df,0xb220a42df0e24c28,0x4c22fbab22252dfa,0x352df8cad1442df2,0x1952df3e1e42df1c,0xfb1e12912df4c29e,0xab2ab21212fbabab,0xfa52df2db31c21e1,0xd52dfdbc52dfb52d,0x52df6b8c00be52df,0x2df062df2df52dfa,0xb2a42df21162dfe5,0x2df542df0bb52df6,0x2e52dfc52df6b026,0xbdb0e28828db6b6b,0xdb362dfa52df2886,0xdf462dfdb0e28828,0x62df6b642dfad262,0x62df2562dfe52df3,0x862df762dfe52df6,0x42df24c2962dfab2,0x2dfab226bab1e21a,0x27e08d9e024c2246,0x6babab6b2a12df4c,0x2dfab2ab21e02002,0xdf6bb42dfb62dfa6,0x2df2c62df1c9d330,0x2dfb62df2e62dfd6,0xf1e24c2072dfabf6,0x26b6b22252dfc42d,0x2df742df24c223ab,0x2df1c6bd42dfcb17,0x1c9d372df272dfb6,0xdf2472df3bda52df,0x2772df672dfab572,0xab24c2872df372df,0xb52df22fbfb1e2cb,0x42dfcb24c22462df,0xdfc52df1c3fb0df9,0xfb2e3972df9e3372,0x1efb2c12df4c21e3,0x4b2fb2fb21e32332,0xf4ba72dfdbcb6b9d,0x2dc72df1c0dfb72d,0xdffb6bb6f012c0df,0x60df0be72dfabd72,0xdd72df313ba72df1,0x82dff72df4c0df2,0x4c252d2fb6b01c8f,0x552dff42df1e2f8f,0xab22662dff52df22,0x2d572dfab22d62df,0xfab062df182df0e2,0xd4c4c2d24c22282d,0xf0382df252d52d22,0xf0682df582df482d,0x2dfab882dfab782d,0x2dff8f4c2a82df98,0x49f4cf6f2122dfd1,0x72df24cababe5f4c,0x2dfab2ab2f72df2b,0x7d09fc82dfababb8,0xdf0e1152df00d14f,0xdf0e1052df0e0062,0xb6bcbf62df300162,0xf09f14ffb3872dfc,0xf95f21f222dff12d,0xdfc72df4c0df2c0d,0x2df2b82df2d2d082,0xe82df4c3cb0102d8,0x82df216b22df82df,0xdf4b8d82df3cb01c,0x8d0e0e82df3b0092,0xc24d2001e22e0505,0x5192df3cbcb31e07,0xb31e027c4d0e2500,0x221e08d0e03cbc,0x1e33e08dae0192df,0x2df9a1df21e02332,0xbfd00b02021e0282,0xfdb0e2880b89b9cd,0xb0e202880828292d,0x209b9cdbfd392dfd,0x92df2001020492df,0x2dfab2292df10e21,0xdfaa1df21100e239,0x26babab6b5e02922,0x2002492df0250250,0x5157e0dd2e0ab2ab,0x1692df1e1592df11,0x3cbcb3021020021e,0xf11515113d1df1bf,0x20e1020023e1792d,0xa22df4c3cbcb304c,0x2dfca1dfa6f0e14c,0x92df10110c72dfb2,0x110fb6b6bfb1e16,0x100e1fb6b6bfb1e,0xdf9af9e1892dfae1,0x2f1d72dfc22dfda1,0x1e11e31e11e31e17,0xe1992df115150e13,0x27c4d2fbfb111e21,0x92df3b3cbcb30110,0xdf1e1515b92df9ba,0x1027c4d0e21e1c92,0x33fb0ecba92df301,0x2b92df1fbfb1122,0x2b92df2292df028d,0x21e120e020e02ab2,0xf21e150115025051,0xfb01102f22df0b1d,0xab28d02112fbabab,0xc050505001010ab2,0xdf4c3e08d0d92df4,0x21126b6b04c00032,0xb6bcb334c204c1e0,0x92df05fd08c53cbc,0xe08d1e0505f92dfe,0xe0221121e00a2df1,0xc1df1b1df3cbcb30,0xa2df2e06b6b006,0x1dfaaf2e05050010,0xb1e0082df132df2b,0xb9b1e01e6b3e01e6,0x9b9c9b9b0e00b0b6,0x35351a2df0e3221e,0x7c24d2331e233fb3,0xdf2a2df3b1e30110,0x5a2df4a2df91f3a2,0x11027c4d0e25335,0xb36a2df5e32a2df3,0x2df332a2df32233f,0x9c1e9b1e3bfb335a,0xcbd39b9b7a2df2e3,0x88a2df2e9b62f9b9,0xdfdb0e2323b0e83b,0x2df3e19b9cdb39a2,0x232df4b1df29e1aa,0x120e37a2df331e12,0x3e13329a2df3212,0xf21e020027e08d9e,0x2321e32332df5b1d,0x1e32432df6b1df23,0xe300f336bfbfb6b,0xf326b2fb2532532,0xf7e300e300e320,0xb3ba2dfab3535353,0x3fbfbabab1e3fb3a,0xb100ab2cbcb23ab3,0xabab323ab1e3011a,0xb21e3fb3ab335353,0xabab0e3201102cbc,0x505008d0e033fbfb,0xccaf00ca2df4c050,0x4c236b330e0fb004,0xfb3e06b3da2df2,0xf2005005136b3113,0x3311e02832dfea2d,0x82dfecf1e08d0e01,0xe05dd5008d03300e,0xa2dffb0932dfdaf0,0x1e06b34c832df4cf,0x113003020e036b33,0x126b3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w392,w144,w0,w1,w19,w215],[w263,w0,w1,w19,w215],[w415,w0,w1,w2,w19,w60,w215],[w0,w1,w443,w19,w60,w215],[w0,w1,w277,w2,w19,w60,w215],[w416,w0,w1,w2,w19,w60,w215],[w335,w0,w1,w2,w19,w276,w60],[w336,w0,w1,w2,w19,w276,w60],[w417,w0,w1,w2,w19,w60,w215],[w444,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w445,w19,w60,w215],[w446,w0,w1,w2,w19,w60,w215],[w447,w0,w1,w2,w19,w60,w215],[w0,w414,w2,w3,w19,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 464) (nx := stop_x_5) (decHints stop_P 133 [0xe20b2df24c28d02,0x2df21e0201232020,0x500e1dd3e13202a3,0x1dffcf0e00e15011,0x16b0f82df042df5c,0x3301100e36b3300e,0x53c3b1001000e36b,0xe23c3cda2df4b5eb,0x91df00ebeb22eb00,0x2dffa2dfea2df3be,0xdf3b4b6b0b3b6ba7,0xeb5256b6b3b4b0b2,0xc5cdc5dfc46b4b6b,0xca2df8c0dc5d445,0x44dc5d05d0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 414 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w448,w10,w0,w3,w19,w60,w215],[w449,w10,w0,w2,w3,w19,w60],[w450,w0,w2,w3,w31,w60,w215],[w190,w0,w2,w3,w19,w31,w60,w215],[w10,w0,w2,w3,w19,w419,w60],[w10,w0,w27,w3,w19,w60,w215],[w32,w33,w0,w2,w3,w60,w215],[w190,w33,w0,w2,w3,w19,w60,w215],[w23,w33,w0,w2,w3,w60,w215],[w451,w10,w0,w3,w19,w60,w215],[w10,w0,w2,w3,w452,w60,w215],[w453,w10,w0,w2,w3,w60,w215],[w190,w454,w0,w2,w3,w19,w60,w215],[w230,w10,w0,w2,w3,w19,w60],[w10,w0,w2,w3,w19,w238,w60],[w10,w0,w2,w3,w19,w455,w60,w215],[w0,w2,w3,w19,w455,w60,w215],[w456,w0,w2,w3,w19,w60,w215],[w10,w2,w3,w19,w274,w60,w215],[w275,w10,w2,w3,w19,w60,w215],[w0,w59,w2,w3,w19,w35,w60,w215],[w0,w59,w58,w2,w3,w19,w60,w215],[w0,w59,w457,w2,w3,w19,w60,w215],[w11,w230,w0,w2,w3,w19,w60],[w0,w2,w3,w19,w458,w60,w215],[w275,w11,w2,w3,w19,w60,w215],[w22,w0,w2,w3,w34,w60,w319],[w230,w0,w1,w2,w19,w60],[w144,w230,w0,w2,w3,w19],[w71,w22,w0,w2,w3,w60,w215],[w71,w0,w2,w3,w60,w215],[w22,w0,w1,w2,w34,w60,w215],[w144,w22,w0,w2,w3,w34,w215],[w22,w0,w2,w3,w238,w60],[w0,w1,w2,w233,w19,w60,w215],[w318,w0,w1,w2,w19,w60,w215],[w231,w22,w0,w1,w2,w19,w60,w215],[w22,w0,w1,w2,w40,w19,w60,w215],[w28,w22,w0,w1,w2,w19,w60,w215],[w292,w22,w0,w1,w2,w19,w60,w215],[w22,w0,w1,w2,w29,w60,w215],[w144,w22,w0,w1,w19,w215],[w349,w22,w0,w1,w2,w60,w215],[w22,w0,w217,w2,w3,w215],[w231,w0,w1,w2,w19,w34,w60,w215],[w28,w0,w1,w2,w19,w34,w60,w215],[w0,w423,w1,w2,w19,w60,w215],[w239,w0,w1,w2,w19,w60,w215],[w0,w1,w26,w19,w60,w215],[w144,w0,w1,w19,w34,w215],[w0,w1,w2,w19,w238,w60],[w0,w317,w2,w3,w19,w215],[w144,w0,w2,w3,w19,w238],[w0,w1,w27,w19,w60,w215],[w23,w74,w0,w1,w2,w60,w215],[w23,w144,w74,w0,w2,w3,w215],[w0,w1,w241,w2,w19,w60,w215],[w0,w327,w1,w2,w19,w60,w215],[w23,w231,w0,w1,w2,w19,w60,w215],[w23,w0,w1,w2,w40,w19,w60,w215],[w23,w28,w0,w1,w2,w19,w60,w215],[w23,w292,w0,w1,w2,w19,w60,w215],[w23,w41,w0,w1,w2,w60,w215],[w23,w144,w0,w1,w19,w215],[w242,w0,w2,w3,w19,w215],[w23,w0,w217,w2,w3,w215],[w0,w1,w2,w325,w19,w60,w215],[w425,w0,w1,w2,w19,w60,w215],[w74,w231,w0,w1,w2,w19,w60,w215],[w28,w74,w0,w1,w2,w19,w60,w215],[w144,w74,w0,w1,w19,w215],[w0,w1,w2,w330,w19,w60,w215],[w331,w0,w1,w2,w19,w60,w215],[w231,w333,w0,w1,w2,w19,w60,w215],[w333,w0,w1,w2,w40,w19,w60,w215],[w28,w333,w0,w1,w2,w19,w60,w215],[w292,w333,w0,w1,w2,w19,w60,w215],[w144,w333,w0,w1,w19,w215],[w0,w1,w2,w244,w19,w60,w215],[w426,w0,w1,w2,w19,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 414) (nx := stop_x_6) (decHints stop_P 2333 [0x1b221b5521b55c54,0xbacca7b7b1b1b42e,0x991b21b3b1b2c1e1,0x21b441b0e2b1b1b4,0x20e1b7b7b1e21b1b,0xcd0e1bd0f7b1b21b,0x1e7b1e21b1b830df,0x30df3d83d63c83d6,0x7b2c0e7b9b41fdb9,0xcda7b667b41f0b0b,0xb5b7b0e2b7b5bacd,0x7b1e17b31e7b17b5,0x565c651b1b7b7bcc,0xb25990e1b661b21b,0xbd0f7b1b7b7b2251,0xb1bcc1b1b21b20e1,0xb47b3c67b81e27b7,0xe1b41bdb930df87,0x44661bcc1b1b21b2,0x552a55c5a4bc0099,0x1ba1b1ba1e1b221b,0xb1b2c0e1b1e7b1b,0xe2b1b1b7b661b21b,0x30dfcd1ba5b5b1b0,0xe21e1b21baa1b1b8,0x1b7b7b9491b1e7b1,0xb1b1b21b3b1b2c0e,0x21ba1bcca441b0e2,0x3d3c8b3da1e21b1b,0x1b2c1e1bacca83da,0x1b1b4991be0f1b3b,0x1b1b01b441b0e2b,0xf0b0b7b0e70e7b1e,0x5bacdcda7b667b93,0x7b775b5b7b0e2b7b,0xb30a7b7b1e17b1e7,0xba5a5cdcc7b57cd7,0xc8cd0e0a7a700cd7,0xecd68b68bcd33c83,0xd8b66cd0c5c5c0c3,0x3c3c1b2c0e1b68bc,0xb0e5c1b0c8b668b8,0xcd1e268b8b60c0c1,0x44240df240df77cd,0xe05500a7ba7b3070,0x77b7b0077240df31,0xc1b1b551ba5a5a1e,0xaa1b1b41bf0f1b2,0x83d63c83d67b7b1e,0xd3c63d8db540df3d,0xb3dadb540df83d43,0xca2c2ca83da3d3c8,0xa3f3b3b2c1b1b2c2,0xb442c0e2b2c44994,0x2c005a5a4e01b2c1,0x3c83c8cd2c00a1ba,0x5c5c0ccdcd68b68b,0x1b552c2c68b8b60c,0xaa2c2c44d6f2c1b,0x41b01f91b1b0993e,0xfcc0e94bc0091b99,0x33b33b33bbc49932,0xb03b03b03b03b33b,0x1fa0f61f51f03b03,0xfbe036e00e3b9e01,0xe40e2b42b2b3e0d1,0xc1e0de2b9e40e2b1,0x2e0d1f8c001e41e8,0x1b6697b0e93e65e4,0xb41b8c1b0b1b01b0,0xbc001e901f91b941,0xbb0f7b07b42f1e64,0x4f1e94bcbc47b0b0,0xf0b0bb4fa4fde799,0x971f4bc29fbc40c4,0xb0b5e94bc0b41e,0xe6f10b0b1e0b4f1,0x2f9c101c0f2e01fd,0xe4f6f5b2e4bc4115,0xf8c01e471f5b45b0,0x65b5b21ffc5b00c0,0xb0b7b83f7b17b0e,0xd5b0e932f99950df,0x52fb50dfde75b6d6,0xd5b1e91b50df0b0b,0x1e921f5b6dc50df6,0x2f07f1e95b6d0b5b,0x3cfd3e08c80b4d16,0xb080b072f3e053c5,0x8003b4b4b3beb55e,0x880b888c20e8184d,0x4b8ebeb80e58eb00,0x8800e82882f83b4b,0x818db0d4fdb0e202,0xb807f8c001840df0,0x17fe4fa2f92f51f9,0x80b1001b2f92f61f,0x39f82f62f9c63f01,0x1b30dff4f27fa0f,0x37f11f9b9c63f8c0,0x6bf9b01022880b0b,0x1fd0e00b0b6c109b,0x1105f9c101e1f2e0,0x5f5e08d5e050e050,0x4f0e072f0e015e01,0xd1f31e050fcb4e0d,0xc0f037f27fb2fa2f,0xf006b5bf5bf6b2e0,0x6b5bf5bf6b0e0e1,0x101016b16b016b2e,0xc63f00e4b00b0b00,0x1e09c63ffd00b0b9,0xe40c40c445b446b,0xcfc1e8c1e0ee4545,0x15f8c009e4fcdcd,0x7bfedfcdcdcfc6e,0xfdb02f25f0d26cfd,0x7f1cd60df47f9bc2,0x45f35f1d7cd2f1d5,0xb80b0b1e86c87c08,0xb8ebeb80e58eb080,0x2120e80b0b83b4b4,0xb8007cdb181fdb0e,0xb03c55153c3c0e0,0xeb5515ebeb70f80b,0x1e6f6c6c3b4b4b3b,0x1155f3e170f11e0b,0xb0b02012257f6c2,0xc221c9c9c1c10010,0x10200b0b23c0b0b3,0xb0b521c29c270f12,0x2ebeb11210eb2500,0xb00b100b101c21,0xdf1e101100101c0b,0x11515010e010170,0x25f11011067f0e15,0xe0110c0f04cd2f4c,0x1f10110fb6b6bfb2,0x1fb6b6bfb55f2e18,0xb1e165f30e10100e,0x6c35f6cc2f1150fc,0x333b110b0b52f2e1,0xb10b0b10e0b1e13b,0x10b0b1132e13b333,0xb3b65f5e13b113b1,0x13b0b110b110b1c0,0xcad1001445b5b13b,0xfc40e5bf6f4ad8c8,0x2e5b5c5b5c5b5b1e,0x113e5b0c45b5b0c4,0x45b5b41011067fad,0xb41efc45b5b40101,0x2b9e5b0e2b2e5b45,0xb1ead1e10e2b5b2b,0xad111e2b1e5b21f5,0x5b1e2b1e5b2e165f,0x2285f75f25e2b1e,0x9c1c100100b0b021,0xb23c0b0b3c221c9c,0x70f1210249f00b10,0xb2500b0b521c29c2,0x1c212ebeb11210e,0x1c0b00b00b100b1,0xb0b1010e0b4f0101,0xfd00b0b1c0095f0,0xe471f45b45bc3f1e,0x3f8c0fc45b2e4bc4,0xb804d0a5f59f00c,0xe513c1c1c70f13e,0x51eb00b0b83c3c0b,0xb4b4b3bebeb70f0e,0xf8804d81177f3e13,0x8810b880b0b0e8e2,0x4b88ebeb80e58eb0,0xb2e80b80b833b80e,0x8db169fdb0e2129,0xf02fdb20d859f80b,0xb5fd3ffd000b940d,0xfd3f7d4df4f75fac,0xe2fa5f0800b00bc5,0x70df00b7c1d85f1d,0x3fdb22de4f79f1cf,0x70dffd000bd30df7,0x2102880e01d5f1cf,0xe0b06c9b9b1049f,0xf1e0fd00b0b1c1e0,0x551011f5f0e150e5,0x169f0e177f0e10e0,0xf1e1011030e1cb3e,0x91f11001010380d,0x5f79fc5fb5f11011,0x6b6bfb0c3f01100d,0x6b6bfbe5f00e10fb,0xb445b5b1101fb0fb,0xc42e5b5c5b5c5b5,0xd10011e5b0c45b5b,0xefc45b5b4ad8c8ca,0x5b410110f5fad111,0xefc45b5b4010145b,0xb52e5b0e45b45b41,0x1445b5b446e5b55,0xb41efcad8c8cad10,0x5b45b45b45b45b45,0x1011011091fad11,0xf017c0b86c6c1efc,0x53c6b6bfd3e08c95,0xeb080b0e3f3e053c,0xb8bf4b33b89feb55,0x20e87c818003b4b4,0xeb80e58eb080b88c,0x82886c3b4b4b8eb,0x87fdb0e20289b88,0xff3f6c8c0ed47fdb,0x50e050f2f9c6b7b,0xe0e3f0e01be08d5e,0xf3f30e0cb3e087f0,0x6b0c3f2e04cf2f4c,0xf06f1e01e6b1e01e,0x3bd1e3b84b4d4b31,0xf2e39c53c53c3b3b,0x3beb55eb00b0b0f1,0x4b84d4bbd33b4b4b,0x58eb080b83b3b0e8,0x3b84b4b88ebeb80e,0x3b2e83b839b03f83,0x9b3db39bfdb0e232,0xb3bda40df3b4b4b8,0xb16f931df806f3b4,0xb3b3b4b97f931df9,0x4f03f31f3b4b84b4,0xbd99f1cf30df14f0,0xe350e353a7f3b4b3,0xcb5e3fb2e3980df5,0x13039bf0e3f1f0e3,0x4f97f16f0e30313,0x350f36bfbfb6ba7f,0x350f336bfbfb6b2e,0x4b7c4b86c6c3fb4e,0x33bd1c1c1e3ba9f3,0x39c53c53c3bb7f3b,0x5eb00b0b033c7f2e,0x3b4bb7f4b33b3eb5,0xe87c4b4b839cbd3,0x80e58eb080b83b3b,0xb886c3b4b4b8ebeb,0xfdb0e2323b1e81c3,0xdb3d7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w339,w231,w0,w1,w2,w19,w60,w215],[w28,w339,w0,w1,w2,w19,w60,w215],[w144,w339,w0,w1,w19,w215],[w28,w231,w0,w1,w2,w19,w60,w215],[w28,w231,w1,w2,w19,w60,w215],[w292,w231,w0,w2,w19,w60,w215],[w20,w231,w0,w1,w19,w60,w215],[w231,w0,w1,w2,w19,w248,w60,w215],[w251,w231,w0,w1,w2,w19,w60,w215],[w231,w0,w1,w2,w40,w19,w60,w215],[w231,w0,w2,w40,w19,w60,w215],[w231,w1,w2,w40,w19,w60,w215],[w231,w2,w40,w19,w60,w215],[w231,w0,w1,w2,w19,w29,w60,w215],[w41,w231,w0,w1,w2,w19,w60,w215],[w231,w0,w1,w343,w19,w60,w215],[w144,w231,w0,w1,w19,w215],[w231,w0,w1,w2,w348,w19,w60,w215],[w349,w231,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w40,w19,w60,w215],[w28,w0,w2,w40,w19,w60,w215],[w292,w1,w2,w40,w19,w60,w215],[w335,w0,w1,w2,w40,w19,w60,w215],[w0,w427,w1,w2,w40,w19,w60,w215],[w0,w1,w2,w40,w19,w29,w60,w215],[w428,w0,w1,w2,w40,w19,w60,w215],[w41,w0,w1,w2,w40,w19,w60,w215],[w0,w429,w1,w2,w40,w19,w60,w215],[w0,w1,w2,w40,w19,w60,w215,w412],[w336,w0,w1,w2,w40,w19,w60,w215],[w430,w0,w1,w2,w40,w19,w60,w215],[w0,w1,w343,w40,w19,w60,w215],[w144,w0,w1,w40,w19,w215],[w0,w1,w2,w258,w40,w19,w60,w215],[w259,w0,w1,w2,w40,w19,w60,w215],[w0,w1,w2,w347,w40,w19,w60,w215],[w431,w0,w1,w2,w40,w19,w60,w215],[w0,w1,w2,w40,w348,w19,w60,w215],[w0,w1,w2,w40,w19,w60,w215,w432],[w433,w0,w1,w2,w40,w19,w60,w215],[w349,w0,w1,w2,w40,w19,w60,w215],[w286,w28,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w222,w60,w215],[w288,w28,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w289,w19,w60,w215],[w291,w28,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w215,w220],[w28,w0,w1,w2,w19,w60,w220],[w387,w28,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w205,w19,w60,w215],[w28,w0,w1,w2,w205,w19,w60],[w0,w1,w2,w205,w19,w60],[w28,w292,w0,w1,w2,w19,w60,w215],[w28,w292,w0,w2,w19,w60,w215],[w28,w292,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w215,w411],[w335,w28,w0,w1,w2,w19,w60,w215],[w28,w0,w427,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w29,w60,w215],[w428,w28,w0,w1,w2,w19,w60,w215],[w28,w41,w0,w1,w2,w19,w60,w215],[w28,w0,w429,w1,w2,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w215,w412],[w336,w28,w0,w1,w2,w19,w60,w215],[w28,w430,w0,w1,w2,w19,w60,w215],[w28,w0,w1,w343,w19,w60,w215],[w28,w144,w0,w1,w19,w215],[w28,w0,w1,w2,w348,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w215,w432],[w433,w28,w0,w1,w2,w19,w60,w215],[w349,w28,w0,w1,w2,w19,w60,w215],[w292,w37,w0,w1,w19,w60,w215],[w292,w0,w1,w2,w19,w226,w60,w215],[w292,w0,w1,w2,w226,w60,w215],[w0,w1,w2,w226,w60,w215],[w292,w0,w227,w1,w2,w19,w60,w215],[w292,w0,w227,w1,w2,w60,w215],[w0,w227,w1,w2,w60,w215],[w292,w0,w1,w2,w19,w60,w301],[w292,w0,w228,w1,w2,w19,w60]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 414) (nx := stop_x_6) (decHints stop_P 1737 [0x4f6c4b3b3bded24f,0x50e35313f3b4b9b3,0x5e3fb2e3c80df5e3,0x3d7f0e3c7f0e3cb,0x3f4c34f0e3031313,0xf2e36bfbfb6b4c1,0x50f1e36bfbfb6b35,0xce7f9b6c0e3fb0e3,0x3f8a1f7c1dd80df6,0x7f9bac8a1f3c87c2,0x8820e8d80df20e8f,0xdf08fdb0e2e80df2,0x28ac6c83c88dbf80,0x2090df288286c4e8,0x82db190df26fdb0e,0xfdb0e218f282883c,0xe8d80dfd80df802,0x80ddb88b9f8e41df,0xf8ed9b89b873fdb8,0x41dfdb390df1e8c9,0x8f0d2228fad1088e,0x20b9b351dfdb02f3,0xf8c088b9fdb02f0d,0xd4d48fed551df2d9,0xfe9f19faced8a1f7,0xf6c851dfeded6ca1,0xf882ac6c219fac36,0xcdbdbac6cd3f6c92,0x6f226c9b9b931df6,0xe8ac19fabf2eac4,0x8f9fc51df8590df2,0x8bbf858f8a1f820e,0x89b819fdb88acdb8,0x19fcbfdb0e2ac29b,0x261df56facc9f2db,0xdb8d9f828f8361df,0xc29b89b819fdb8ac,0x2acac2ac68f2ac26,0xb20af0eac2acdbac,0xc6c1af6c78fac9b9,0x6c9b9b66f6cdbdba,0x88facacdbdb19fac,0xfdb9b9bab76f9b9b,0x258ffd0dbf88690d,0x9bfbfdb02febf0d2,0x890dfdb02f0d22af,0x21d23af2bbf8c088,0x20b10b220220b12e,0x9d2ecec20e52ec00,0x20d6e268f246f1c2,0xe0d390df02f0d0e,0x90df3e0d0cf071df,0xab0dab0d1cf2e0da,0x26f27c08f23f0d0d,0x551df12138f022d,0xfe9f3abcb2cbab32,0xf208f23f0afcbfab,0x6ff3fb5f25fa2f26,0x3af2ebf234fabab1,0x5afabab4afab2ab2,0x3b303b854f8b40df,0xf82cf33f98f88f4b,0x2fdb20d80b6b84a,0xaf76f3b4b30c40df,0xed86ca1f4cf3cf85,0x6ca1fa8fc90dfc1f,0xf5cf3c4d7c6cedac,0x86f6c7c0e6cc1f6a,0xc1fc90df43f2ec1f,0x3c4d8e90df28ac88,0x2f90df2886c824e8,0x4fdb0a0df64fdb0e,0xf2a0df834b7af9b1,0xf96f53fb1f7d4db8,0xafac7dc8f6c6cf58,0x6f4d7d00b0b00b08,0x7d4d7cf5a0df9afa,0xb0aced8cf6cb6f8,0x9cfaafbbf4d7d10,0x1dfc6fbaf9a0df81,0xb3b4b391df7d4d29,0xb34b3acf6c491df9,0xd4dbcfba0df3b4b4,0x4b3b9b9b34bccf87,0x46f4b3bd8f9b4b3b,0x1ded7d0e286f68f2,0xa0df60faafc8f86f,0x60f80facac10b128,0xb0b07d80f8a0df,0xdf1c9d9d1cec55ec,0xd4c7d4c80f60f8a0,0x7d4c580fda0df1e7,0xf7d7d80f7d7d54c,0x80f7d7d80fdcf7d8,0xafcbfabfe9f7d7d,0xf2d4c64f4c43fa8f,0xc97f4cc5f4cb2f64,0x6f43f7ca8f4c7af4,0xf391df9cfb6f8af9,0xf14c0cafd8fccfac,0xcfcb4c3daf04c1ec,0xf91dfe91df34ccbf,0xbcaf78fe8f0a1df,0x5a0dfac06cfafeaf,0xf6c0becf1af7d4d0,0xf9b3b3b6c4bdaf66,0x3be91df88f6c4bfc,0x9b4b3b1c03b74f6c,0xf91df0bf09f6cf8f,0x9a1df1c4bac8a1df,0x4b1c4b4d7d6c4b4b,0xfac4b1c0a1df9b1c,0x7d4d6b0b6b0baa1d,0xf0b3b4b0b0e8f76f,0xfda1dfca1df62f1b,0xb1dffa1df6b0ea1d,0x1c1b1df00bea1df0,0xb1df1dfa0df2b1df,0x5b1df01d7c4b1df3,0x6b1df7c1d7c1da5f,0xb1df8b1df0b7b1df,0x8b1df00bab1df1c9,0xb1dfcb1dfbb1df6b,0xdf31f9b4beb1dfd,0xdf1c1df3b0c1df2b,0xc1df3b2c1df4b0c1,0x9b9b1d7c1d0b0df3,0x6b4b9d9d4b3cf5cf,0xfcb6b9b1df1b1df,0x2c1df2b0dfcb00f0,0x1df9b4c1df5cf9b3,0xb0df1b0df6c1df5c,0x9c1df8c1df7c1df1,0xfcc1dfbc1dfac1df,0xdffc1dfec1dfdc1d,0x1df2d1df1d1df0d1,0xdf3b5d1df4d1df3d,0xf4b8d1df7d1df6d1,0x1df3b4bad1df9d1d,0xff7fbd1df9d1df2c,0xb0df333b4cf6afe7,0x1df4b2c1df8d1df2,0xbdbd3bb1df1c1cfa,0xd1dfcd1df6aff7f3,0xdf2b0dffd1df2bfd,0x1df1e1df0e1df2b0,0xe1df4e1df3e1df2e,0xdf8e1df3bf6e1df5,0xdf4cfe7fae1df9e1,0xb333b1e3be1df2b0,0x1e3b1e39c1c1c9c3,0xbd339c1c1c9c3b33,0x1c1c9c33b333b0e3,0x1c3b1c3bce1df7e3,0xf1cbd31c0e33b33b,0xdf3b0dfbe1df9b48,0xe1df7c1dee1dfde1,0xdf90fed6c80f1dff,0xf6c2f1df1f1df5b0,0xcd1df4c1df228836,0xf223e6c3b0df0e6c,0xdf4f1df2e90f3f1d,0xcf9f85f1df90f5b0,0xdf20e8dd1df9b86,0xb0e290f28824e83b,0x34bdb5b0df6f1dfd,0xf1d8f1df7f1df24f,0x34b1d7caf1df9f1d,0x4bbf1df7d1df3b4b,0xdf9c9b7cfcf1df3,0xef1dfdf1df7c1d7b,0xdf00b0b000bff1df,0xf102df5b1df1c002,0xd7c302df1d7c202d,0xdfb8f502df402df1,0x602df1c9b7c1dfa0,0x702df9c6b0100b10,0x802df1d7c1d7c1bf,0xb0df3b4bbcf902df,0xf7c1db02dfa02dfb,0xdf34b4b3b34bc02d,0xbafe02dfd02df6d1,0x2df34b7c1d0b0df,0xb9b3b4b3b4b4b3bf,0xb60f86f22012df9,0xcec55ec00b0b0211,0xe1df9d6b9d9c1df1,0xc23f1df86f29c1c2,0xf1d802df202df7c7,0xb0df1d7c1d1dab0d,0xc57c1dab0df7c7ca,0xfa8f0d08f23f52e7,0x13b1df00b1df7d43,0xc1df0db1df1ab1df,0xfcbfc1df3c1df31,0x1dfbd1dfcbad1df5,0xb0df5e7cce1df38e,0x3f3e7c112df2e7cc,0xf1f1df43fa8f08f2,0xfd2f27f6f1df4f1d,0x1df7f1df04ff2f79,0xf302dfff1df13fcf,0xdfc02df902df602d,0x2df012dff02dfe02,0x12df412df312df21,0xb3b712df612df3b5,0x2df912df812df3b4,0xf4b4ba12df1c4b21,0xdfd12dfc12dfb12d,0x4b1d7c1de12df312,0xb412df1c4b1c4b1c,0x1df12df1d6b0b6b0,0x83c28512df3b4b7c,0xf022df1e8e90df6c,0x322df222df88122d,0xb8802fdb882ddb88,0x8522df9b88422df9,0x3fdb0e2622df2828,0xfdbdb0df0e86c887,0xfad10722df88022d,0xf2d2922df21c822d,0xdb73fdbb22dfa22d,0x2df8122df20e86c8,0x870fdb881db88072,0x889c9b88c22df9b8,0xe2922df2882886c,0xc8dbe22dfd22dfdb,0xb0b121128de1df6,0xb1c9b9b1c1dbdb11,0xfdb81db8180b80e0,0x110b0b129b89b870,0xb2f22df0e121db12,0x1c0b1db0b111c9b9,0xbdb9b9b1c0b9b0b,0xb8c08722df8222df,0xf2db73f2d2032df6,0xdb332df232df132d,0xdf20e81722df86c8,0x88fddb880db88322,0x532df9b88432df9b,0x632df132df286c88,0x732dfdb0e28828db,0x20028ee1df6c81e0,0x86c9b9b99f0dbdb0,0xe0dbdb0021e02800,0xb80db808c209b9b0,0x20db029b89b8fdd,0x9b009b9b2832df0e,0x422df20e86c8db9b,0x6b88c22df822df88,0x88330dfdb88432df,0x82886c8839b89ddb,0x32dfdb0e2932df28,0x4b9b86c8dbb32dfa,0x89c1c88522df20e8,0xddb88532df032df8,0x2882886c883db88b,0xfd32dfdb0e2c32df,0xdbe32d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w228,w1,w2,w19,w60],[w292,w0,w1,w2,w19,w29,w60,w215],[w41,w292,w0,w1,w2,w19,w60,w215],[w292,w0,w1,w343,w19,w60,w215],[w144,w292,w0,w1,w19,w215],[w292,w0,w1,w2,w348,w19,w60,w215],[w349,w292,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w439,w19,w60,w215],[w407,w0,w1,w2,w19,w60,w215],[w358,w0,w1,w2,w19,w60],[w0,w427,w1,w2,w29,w60,w215],[w144,w0,w427,w1,w19,w215],[w279,w0,w1,w2,w19,w60,w215],[w308,w0,w1,w2,w19,w60,w215],[w0,w1,w343,w29,w60,w215],[w144,w0,w1,w19,w29,w215],[w0,w1,w2,w19,w212,w60],[w0,w408,w1,w2,w19,w60,w215],[w309,w0,w1,w2,w19,w60,w215],[w428,w41,w0,w1,w2,w60,w215],[w428,w144,w0,w1,w19,w215],[w0,w389,w1,w2,w19,w60,w215],[w281,w0,w1,w2,w19,w60,w215],[w41,w0,w1,w343,w60,w215],[w144,w41,w0,w1,w19,w215],[w41,w0,w1,w2,w60,w215,w432],[w0,w1,w2,w410,w19,w60,w215],[w312,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w282,w60,w215],[w364,w0,w1,w2,w60,w215],[w144,w0,w429,w1,w19,w215],[w0,w441,w1,w2,w19,w60,w215],[w442,w0,w1,w2,w19,w60,w215],[w144,w430,w0,w1,w19,w215],[w0,w1,w217,w19,w215],[w144,w0,w1,w348,w19,w215],[w349,w144,w0,w1,w19,w215],[w0,w1,w2,w19,w274,w60,w215],[w275,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w19,w276,w60,w215],[w392,w0,w1,w2,w19,w60,w215],[w0,w459,w1,w2,w19,w60,w215],[w460,w0,w1,w2,w19,w60,w215],[w0,w1,w461,w2,w19,w60,w215],[w0,w462,w1,w2,w19,w60,w215],[w0,w1,w435,w19,w60,w215],[w144,w0,w2,w3,w19,w274,w215],[w275,w144,w0,w2,w3,w19,w215],[w263,w0,w2,w3,w19,w215],[w0,w443,w2,w3,w19,w60,w215],[w0,w463,w2,w3,w19,w60,w215],[w464,w0,w2,w3,w19,w60,w215],[w465,w0,w2,w3,w19,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 414) (nx := stop_x_6) (decHints stop_P 2456 [0xf1df6c83b9b9b3b,0xdb39c1c1c9c23328,0xb3b9b3b83b9b83db,0xb3b9b3b9b3b9b3b9,0xbddb89c81c80e3b9,0xdb323321c9c23db8,0xdbdb33f32df0e323,0x2af00b0c0df1cbd,0x2df2d221c042dffd,0xbf9b242dfdb73f14,0x13c0dfdb73f2d2d,0xf2342df29c6b8c0,0xb10b220220b12e26,0x2ecec20e52ec0020,0x1df229c1c226b9d2,0xf73f2d0e22d5e23f,0x2df442df0e2ddb0d,0xc0df0e2d4c4c2d54,0x2dab2d642df2e2d5,0x6f27d64f4c2d2dab,0x1d22dfa22df020d2,0x32df232df12f22df,0xa32dfab32832df07,0x3d32dfabcb250fcb,0xdf64f4c26f2f32df,0x37f6f1df4f1df1f1,0x4cababa7f4cd5f4c,0x2ab2342df2142df2,0x842dfabab742dfab,0x1c3b8942df8140df,0xdfa42df6c3b4b300,0x3fdb22d80b6b8742,0xf3b4b3000b340df7,0xeded00882288842d,0xe050b52fd07c84d8,0x55eb00b0b0b42df3,0xd0e8003b4b4b3beb,0xb00b0b02550b87c4,0x2883b4b4b3beb55e,0xfd00c42df08c002,0xb3b9b3b00d42df3e,0xb9b3b9b3b83b9b89,0x89b3b9b3b9b3b9b3,0x2e020028ef1df53f,0xdb808080e3b0dbdb,0xdb020020023db80,0xdbdb00e42df0e02,0x180b0b0e8c42df80,0x8052df9b0e8f42df,0xfdb0e20288080b0e,0x2df4e09b1db1152d,0x42df0029e08d0025,0x1df96f202d42df0b,0x26babab6b1e02ff,0xe0250fcb0e020e01,0x20152df0e42df30,0x80b0b1e0ab2ab20e,0x55eb080b02552800,0x1df6cf3b4b4b3beb,0x2df3e170f11e0b5b,0x255280080b0b1135,0xbeb55eb06c810b10,0x6c102df6c3b4b4b3,0xdf3e170f10e0b10b,0x22202dfc8f211452,0xb1c100110b0b1211,0x20e00b0b221c6b6,0x20e11c26b270f121,0x100b111c21210210,0x101c0b11c0b11c0b,0x10107c0df0e10100,0x115150552df1100,0xf1101108c0df0e15,0x142df302df8afeb,0x2e1352df100e1e1f,0xdf0fb6b6bfb452df,0xb6b6bfb2e0110152,0xdf30e1fb01100e1f,0xfbf1150fcb1e1652,0x2e1242df402dfa6f,0x13b333b110b0b05f,0x333b10b0b10e0b1e,0x3b110b0b1132e13b,0xb3b652df5e13b11,0x3b0b110b110b31c1,0xc1c0b0b221e813b1,0xb0b0255287c4d81,0xb3b4b4b3beb55eb0,0x1752df3e170f10b0,0xb0255287c4d0e81,0x852df3beb55eb00b,0xb0b228833b9c0e4b,0x1952df10b0b1c1c0,0xf0811a52df3e170f,0x8c20e8952df8f42d,0xb8db000b80b89b88,0xe1b52dfdb0e2880,0x112752df112c52df,0xcb1120e1002a52df,0xac0df0e10103112,0xfb6f211011010e01,0xbababfb01102602d,0x2ab20b52df01102f,0x702df6c001010ab,0x26c810b86b6b06c0,0xb6c0b0e02550520f,0x6ceb5505ebebfd80,0xded3b4b4b6c4b33b,0x81e0d52df3e0fd0e,0xf2e52df0e50280b1,0xfd0e50eb00b0b840,0xf8cf3b4b4b3bebeb,0xe0fd008c6b6b001b,0x25050215e0f52df3,0x22802dfaaf27e0,0x22020221e6b1e02,0x20026b26b28c020,0xe050e05053e02020,0xdf5e08d3e0bc0df0,0xdf0e0d52df6e0062,0xf30e0cb3e0100f52,0x342df902df9cf3a,0x2df2e01e6b0e5f1e,0xb0e06b001e6b0b5,0x9b9b03b9b3b1e00e,0xe9b0b0b9b162df9c,0x262df9b26b1e0881,0x4b1e3b8822883e9b,0xc54b54b3bd7c4b4d,0xb00b0b0362df2e39,0xbd33b4b4b3beb55e,0x4b554b4b7c4d4b88,0xdf3beb55eb00b0b0,0xb228833b34b4b462,0xdf3bd0e3b3462df3,0xd3662df2e39c3562,0x128a02dfc6f89c3b,0x3b1dbdb110b0b121,0xe0b33b9b762df9b,0x9b83db81db8180b8,0x10b0b1233b8862df,0xb962df0e121db121,0xb1db0b113b9b9b3,0x9b9b3b0b19b0b13b,0x21e0280081e03b,0xf83b9b9b3b00dbdb,0xb020028b02df291d,0xb81e3b9b9b3b0dbd,0xdb023b89b83db80d,0x9b9b3ba62df0e020,0x2df4e33b9b9b3b3b,0xe3fb2e3cc0df33b6,0x2662df3362df3323,0xb6b2c02df391df23,0xb320e350f336bfbf,0x3312962df13302c,0xf36b2fb20e3a62df,0x9b3b3b3fb4e32350,0x4b83b9b3b31c1c9b,0x9b559b520f29b84b,0xb9b9b10b9b0b009b,0xb33b9beb559b5ebe,0x9c1e9b3b3b84b9b4,0x9bbd39b3c62df2e3,0x2559b84b4b83b3b3,0x4b8eb55eb00b0b9b,0x1e3b1c1c9b9b3b4b,0xd3d62df2e39c9b9b,0x3dc0df5e350e353b,0xf0e3c62df6e3fb2e,0x3131303cb33d62d,0xbab012dfd8fab0e3,0xab350f1e36bfbfb6,0xb0e350f2e36babfb,0xf112dfdcf1cf0e3f,0x1f1115f00110642d,0xc0df10fb6b6bfb09,0x1552df10bc0df018,0xe5fb6b6bfb062df0,0x508d3e0101010100,0xfe91df4afbe050e0,0x62df0e0742df212d,0x1e30fb3e0f62df0e,0x72df0072df0e036b,0x12e036b1e33e01,0x11272df0e152e03,0xe16b0e16b0e1551,0x1011e00e16b0e16b,0x11010e010fc0df0e,0xdf512dfe8f5af110,0xe36b3300e16b0842,0x11000e36b3301100,0x3b09c1e06c98f300,0xf86c80e3b6c3b33b,0xc200d60df330372d,0xdf1e050525472df6,0xb4b0b4b04b00e62,0xeb5505ebeb31e09c,0x3b3b0b4b6c4b13b3,0x25528712df572df8,0xbeb55eb4b0b0b4b,0xe0a42df33f3b4b4b,0xf62df3e0301e3b1,0x72df9c0812df2cf0,0x772df36c712df6c6,0xf3b3303b3b003b3b,0xe053c53c003b872d,0x84b0b4b00072df1,0x3b3eb55eb09b9b0e,0x86c80b4b872df4b1,0xb4b3b3b0e8972df,0xb8ebeb80e58eb4b8,0x83b8912df83b4b4,0x72dfdb0e2023b0e8,0xb0b10b6b0b0bdb01,0x25528a72df6b83b3,0xb55eb04b4b14b06b,0x1310b0b3b4b4b3be,0xb72df80b0b116b3e,0x5eb04b4b0255286b,0x3b34b4b63f3beb5,0xb0b3b363f3b0b0b,0xdf1e16b3e1363f31,0x3e0b16b6c6b6bc72,0x3c0b0e513c3b3b31,0xb30e51eb04b4b83c,0x6b3e13b4b4b3bebe,0xb8d72df6c89b9b11,0xb04b4b80b0b0e839,0x4b4b88ebeb80e58e,0x123b3e80b0b803b8,0xdf29b1db16bdb0e2,0xb021122f12dfaa1,0x33b36b33b100100b,0xb0b23c0b0b3c22,0x233b26b33b312102,0xb11210eb2500b0b5,0xb100b103b203bebe,0x3b103b0b000b03b0,0xc40c40c1e42b2b44,0x2b4e72df4d0df40,0xdc1e2b4fc448c8c0,0x525200e62df8c02b,0x4bbdc2beb2eb202b,0xcbb1e2b4fc4bb4bb,0x22b2b0c440c2bbbd,0xbbb44bb2ebeb2255,0x2e42b2b442bbbbb2,0xc02b2b448c8c002b,0x2b2b1e5b00f62df8,0xb0c41e5b2b5c2b5c,0xe2b5b2b2b0c45b5,0xbdc4adcbcbad1001,0x110e2bdc2b2b40e5,0xb5b410110272dfad,0x5e2b45b5b41e2b45,0x83c3c81e7a5a52b4,0xc0c20e5c20c4664,0x1e2472df22a8b8ba,0x83c3c81e1b5a5a00,0xc2c0e5c2c0c4664,0x665001e2a8b8ba0c,0xc4661b83c3c8775,0xb8ba0c0c7b0e5c7b,0xb65567b7b1e277a8,0xc0c766783c3c81b1,0x8b8ba0c0c2c0e5c2,0x12210e22c2c1b1ba,0x12c1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 213 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w11,w10,w0,w3,w19,w60,w215],[w450,w10,w0,w2,w3,w19,w60,w215],[w450,w0,w2,w3,w19,w60,w215],[w10,w0,w2,w3,w19,w31,w60,w215],[w32,w10,w0,w2,w3,w19,w60,w215],[w33,w10,w0,w2,w3,w19,w60,w215],[w33,w0,w2,w3,w19,w60,w215],[w466,w10,w0,w2,w3,w19,w60,w215],[w454,w10,w0,w2,w3,w19,w60,w215],[w10,w22,w0,w2,w3,w19,w60,w215],[w10,w0,w2,w3,w19,w34,w60,w215],[w23,w10,w0,w2,w3,w19,w60,w215],[w74,w10,w0,w2,w3,w19,w60,w215],[w10,w333,w0,w2,w3,w19,w60,w215],[w339,w10,w0,w2,w3,w19,w60,w215],[w10,w0,w2,w3,w348,w19,w60,w215],[w349,w10,w0,w2,w3,w19,w60,w215],[w467,w0,w2,w3,w19,w60,w215],[w11,w0,w2,w3,w19,w35,w60,w215],[w11,w0,w58,w2,w3,w19,w60,w215],[w0,w58,w2,w3,w19,w60,w215],[w11,w0,w457,w2,w3,w19,w60,w215],[w11,w22,w0,w2,w3,w19,w60,w215],[w23,w11,w0,w2,w3,w19,w60,w215],[w11,w333,w0,w2,w3,w19,w60,w215],[w11,w0,w2,w3,w348,w19,w60,w215],[w349,w11,w0,w2,w3,w19,w60,w215],[w448,w0,w2,w3,w19,w60,w215],[w74,w22,w0,w2,w3,w60,w215],[w22,w0,w2,w3,w19,w60,w319],[w230,w22,w0,w2,w3,w19,w60],[w230,w0,w2,w3,w19,w60],[w22,w0,w2,w3,w34,w60,w215],[w22,w0,w1,w2,w19,w60,w215],[w144,w22,w0,w2,w3,w19,w215],[w22,w0,w2,w3,w345,w19,w215],[w22,w0,w2,w3,w348,w60,w215],[w349,w22,w0,w2,w3,w60,w215],[w0,w1,w2,w19,w34,w60,w215],[w0,w26,w2,w3,w19,w60,w215],[w144,w0,w2,w3,w19,w34,w215],[w0,w2,w3,w19,w238,w60],[w0,w27,w2,w3,w19,w60,w215],[w23,w74,w0,w2,w3,w60,w215],[w23,w0,w1,w2,w19,w60,w215],[w23,w144,w0,w2,w3,w19,w215],[w468,w0,w2,w3,w19,w60,w215],[w74,w0,w1,w2,w19,w60,w215],[w144,w74,w0,w2,w3,w19,w215],[w74,w0,w2,w3,w345,w19,w215],[w451,w0,w2,w3,w19,w60,w215],[w333,w0,w1,w2,w19,w60,w215],[w144,w333,w0,w2,w3,w19,w215],[w469,w0,w2,w3,w19,w60,w215],[w339,w0,w1,w2,w19,w60,w215],[w144,w339,w0,w2,w3,w19,w215],[w231,w0,w1,w2,w19,w60,w215],[w0,w1,w2,w40,w19,w60,w215],[w28,w0,w1,w2,w19,w60,w215],[w292,w0,w1,w2,w19,w60,w215],[w0,w427,w1,w2,w19,w60,w215],[w0,w1,w2,w19,w29,w60,w215],[w428,w0,w1,w2,w19,w60,w215],[w41,w0,w1,w2,w19,w60,w215],[w0,w429,w1,w2,w19,w60,w215],[w430,w0,w1,w2,w19,w60,w215],[w0,w1,w343,w19,w60,w215],[w144,w0,w1,w19,w215],[w0,w1,w2,w348,w19,w60,w215],[w349,w0,w1,w2,w19,w60,w215],[w0,w2,w470,w3,w19,w60,w215],[w471,w0,w2,w3,w19,w60,w215],[w0,w472,w2,w3,w19,w60,w215],[w42,w0,w2,w3,w19,w60,w215],[w0,w217,w2,w3,w19,w215],[w144,w0,w2,w3,w348,w19,w215],[w349,w144,w0,w2,w3,w19,w215],[w0,w2,w473,w3,w19,w60,w215],[w474,w0,w2,w3,w19,w60,w215],[w0,w2,w3,w19,w274,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 213) (nx := stop_x_7) (decHints stop_P 6379 [0xec2e55e70e55c0e5,0x7b1b21b21b0e51e7,0xc1bcc1bec2e57b1b,0xd7b7b21e71e55e72,0xe5ec52c23d2c1e53,0x1b1b1e57bcc7b2c1,0xb21bd0f21b11b1b6,0xc1b0e51bec7b1b21,0x1b1b12fcc1b1bece,0x21b21b20e1b41fcc,0xb1b441b1be0f7b1b,0xbcc1b441b1bbcbc1,0xb7b1e21b1b21bcc1,0x1b3c441b044141b7,0x5c440c1b0e48c43c,0x4a1b0c0c445c1b5c,0x1baa448b1b8b8b4,0x41b41b21b3d1b21b,0x2cc1bcc1b41b41b,0x2cc20e4bc3e42022,0xe7bbe43d23d25e40,0xf7b1b93f0b0b7b10,0xd7b5b40e7b661be0,0xb9cdcd95b5b7b0e6,0x1175751b1b7b7b07,0xb7b27b21157527b2,0xc7bcc0e7b1b1b3d7,0x84f37bec557b5ece,0x41b1b7b12fcc7b7b,0x1b21b22f21b01b1b,0xec1b0e51bec7b1b2,0xb20e1bcc1bcc1bec,0x7b1b661b1b21b0b1,0xb1b1b6d6d1b1bf0f,0x1b1b21b91bcd95b5,0xb557577561e7b1e2,0xec7b1b1b7b3d7b27,0x7bcc7b0ec557b5ec,0x441ba3f7b8c7b01e,0xebc7b4f0f7b1b7b,0xba30df7bdc7b447b,0x7b2001b1b7b7b07,0x54646454cc1e7b20,0x3c43c0e404646474,0xc445c40c0c2e48c4,0xa48b48b4a40c45c5,0xe48c7b8c7b07b07b,0xdc7bdc7b2e4d6f1,0xe00e4bc0e401e43e,0x5e41edc2e48c1e41,0xd1b1b8b1b1b4e4dc,0xb1b21b21b01f21b9,0xc51f7b1b1b32f7b1,0xcc1becec1b0e51be,0x91b21b3b1b2c0e1b,0xd5d1b0e2b1b1b7b9,0x1baa1b1b12fcc1b5,0xcccc1e7b1e21e1b2,0x23d3d2255757758b,0xb1bec55eccc7b7b0,0xf3b3bcc2c2ccccc1,0xbcc5da30df99cc61,0xbccaa1b5d5dcc0e2,0xb1b2ccc32c12fcc1,0x1b7b7bbd31e21e31,0x1b51b5661b66541b,0xbb30df1b0b1b771b,0xbc1b1b441b0e61b1,0x1b91bcc9441b1bbc,0xb3d1bd0f21b0e51e,0xcc1b1bec55ec7721,0x1b07a0fcc1b1b12f,0xcc7b7b1e071b7b77,0xdf0b0b7b0e77b7b,0xdbc7b4077b4664c3,0x779cdcd95b47bbc6,0x117b77b2e77b777b,0x7b71b3d772115752,0xf37ec5575ecec77b,0x1b61b6712fcc7711,0xe51e1b41b1b65655,0x7721b3d1b22f21b0,0xc1becec1b0e51bec,0xb0b1b771b1bcc1bc,0x41b0e61b1bd30df1,0x41b1b6dbc1b1bd6f,0x71b71b0791bcd95b,0xb7b1e11bcc1b07b7,0x7b550e717b77bcc7,0x7ec55ec1b77b77b7,0xb0b7b0e77b7b77b,0xebc7b44664e30df,0x77b7797b10f9447b,0x5aa1b7b7b1e07b1e,0xb1baa58b8b1b8b8b,0x1bf30df4b4b1b771,0x5d1b0ebb1b1b7b99,0xe1baa1b0e8b1ba5d,0x1b3d1b01f21b0e51,0x7ec55ec7b1b7b1b2,0xb1e371bcc771b30e,0xd72550e79dcc71e7,0x7ec55eccc77b7273,0xdf4b4bcc0e7cc1b,0xebbcc5ddc99cc04,0x8b1b8baa1b5d5dcc,0xc2e3cc1e7cc77a8b,0xc2c007b7bbd3cc3c,0xb140df4b4b140df2,0xfcd1b42fcdd1faa1,0x30ebb044664aa0b0,0xca8b8b7b8baa7b44,0xf01b94f071b2c002,0x252007b7bcccc7a4,0xcc12f33d23d21e05,0x7b007b7bec55eccc,0xdc7b7b61b67bcccc,0x1b771bdc1b7b67b6,0x7b7b27b3d7b2557b,0x7becec7b0e57bec,0x40df4b4b7b2c0e7b,0xb47b0ebb7b446643,0xb07baa7b0e8b7ba5,0x2e7cc2e7b1e13e7,0xc74778c73c73c0e7,0xc0c775c75c5c770,0x202fe7a78b78b7a7,0xf2c0e4bc3e420220,0x42c23d2c5e42c210,0xe7b4f70b77b0e7be,0xb776d6d774070661,0x50e700e797cd75b5,0x3d3d115250e21157,0xc12c2c11773d23d2,0xf10f2cec5515ece,0x4f78c707600e72c1,0x4477bcbc2e700e7c,0xe75757640df7dc7,0x7723d3d22552770,0xf10f2cec5505ecec,0x3d3d0022002c10,0x7070576457642c2c,0x747477477478c78c,0xe4046460e47dc7dc,0xc440e78c43c43c0,0xa40c45c5c445c40c,0x401e43e0a48b48b4,0xe48c441e00e4bc0e,0xe71e4dc8e41edc4,0x79729f73b7378b2c,0xd5d772b2b77640df,0x30e75751e72caa75,0x2c22c3d2c2552c77,0x77ec55ec10f2c10f,0xf2cbd32c3d22c1e3,0xdf70b71b0e710710,0x477bcbc774667840,0xd3d225527097cc74,0x10f02cec55ec7723,0xe771f2c010f740df,0x702c2c3e0707700,0xec7723d3d2255270,0xf10f2cecec10e51,0x40df70b71b0e72c1,0x5b4776dbc7746679,0xf701e7000e797cd7,0x9d2c72c2c3e1640d,0x97a40df74b71b0e7,0xba5d5d70ebb77dc7,0x3d2c2552c72ca8b8,0x5ec10f2c10f2c22c,0xd2e372c7732e7ec5,0xb4b2c00e2c10f2cb,0xe6fcd2caa7b40df4,0x2c0e62c4aa2c7cd7,0x2ca442c0ebb2c0e4,0x72c00e2caa2c0e8b,0x1e2c7c0f2c2c72c,0x23d2c02c005252c0,0xec10f2c740df2c2c,0x60e2c0e02c2cec55,0x772c62c6dc2c2c67,0xc3d2c2552c2c772c,0x2c0e52cec10f2c22,0x4b2c7b7b1e2cecec,0x42c0e62c4c40df4b,0xba5b42c0ebb2c4dc,0x11e2c07b2c7ba8b8,0x5250622c02c2c3e,0x3c23c2d40df20e46,0xbc0c0e462607402,0xa20c0c045cbc5c5c,0x20e0d0f2a08b28b0,0x4bcbc4400423d3d2,0x2640dfdcdc640df,0xbc0bc0e420442022,0xbcbc4423d4020204,0x4044044043d23d24,0x70e65c0e6bc4bc40,0xb41b41b41b0e69ee,0x7491b44941b41b41,0xe4bc4400eded00de,0x9cced91e49cccc90,0x441b0441b1e9449,0xe48c44b1b4b441b,0xa0e944bb1bbb441b,0xf98c1b8c1b01b01b,0xc1b41b41b440e952,0xe4bc0e49943e099c,0xcdc2e49940cccc00,0x94944944944dcccc,0x7fe98b499bc2e4dc,0xb441b0441b0441b0,0x2b441b9498c441b3,0x1c1b01b01b442b1b,0xe041b41b43e98c1b,0xe41e90e4bc441e93,0x1f00a0f02fea3e91,0x9150df3b3b150df7,0x3bf6f150df1e2b1e,0xf2e2b1e90150df3b,0xe61e2b92e2b1e921,0x68c1b0b1b01b01b0,0xf9941b41b62f607f,0xdf5e76765e70e952,0x850df0b0b72f850,0x2f4bca50dfbc41e6,0x1e94bc0b41e61e98,0x1001e92e6d4f95e6,0x50e0a2f0e092f0e0,0xe0eb05050eb3e050,0xff6f3004b030f4b1,0x2f2e039fb2f17fe4,0xc09c63f63f9c6e07,0x3f9cfd5e027f0e08,0xfce0f4fbe09c63f6,0x5e40c0e40c41e037,0xe45b5e46bfbe4bc,0x8c4eb4eb0e404545,0x44bb4bbbb442b1e4,0x82f41e8c1e021f2b,0xf8c00fcdcdcfc2e4,0xfc1e41e01e42e0f4,0xe40e6dc2e4fcdcdc,0xc4eb4eb0e4045450,0x6460c45c45c40c48,0x2b99bb9bbbb492b9,0x48c0b0b7b07b07b9,0xb0b001e943e63e,0x1e41e91e60e40440,0xe6961e96461e91e6,0x798b98b8b4995e44,0xccc998b98b4991e4,0x7992ccc2ccc2ccc2,0x3e09dc1e91e471e9,0xe901e90e4bc441e9,0x90e62e9dc1e91e42,0x6901fe6766dc661e,0x91e4dc40b404040e,0x2c7b998b98b8bdc9,0xcbc42c0b0b7b2c7b,0x7f960df0e9dc994b,0xdfbc40960df0b0b3,0xbc0b41e9dc4bc130,0x16c05f6ce1f5e94,0x12e010b072f010,0xb00e0b1c9c9c1c1,0xbf110b10b15f100b,0xc9c9c1c70f101017,0xb25f1e100b0b101,0x11001010515010b5,0xb10110b0101cc2f,0xebeb110b00b00b10,0xf311ceb0b551050b,0xb30f4b11c4b0b47,0x72775077520101c1,0xd75b1e670b727707,0xb270df20e6797976,0xc5b5e6123c0b3c0,0xc15b5c6d5c5c16d,0xdf12a98b98b9a90c,0x3e61210b0b25f270,0x1e61e915b6d16d5b,0xe97e61e95b6d0b5b,0x5b46d1e5b45b5b41,0x45b0e45b45b5b45b,0xe5b0c45b5b0c5b0c,0x15b5b45b5b457f0,0xb482f4ad8c8cad10,0x2fad111efc2e45b5,0xb15b45b5b410110c,0x5b5b4010150e5b55,0xceb0e5beb5bad5b4,0xb0e5b45b40e5b1ef,0xbbbb5b5bbb5bd2f2,0x7470df71711f2b5b,0x72b1ea1e6d4f670b,0xf0b0b47f470df72b,0xf2e2b1ea1e61470d,0xa7e61e2b1ea1e6d2,0x22f2521150421e,0xd6d5b1e620b0b221,0xb570df20e61e95b6,0xc5b5e6123c0b3c0,0xc15b5c6d5c5c16d,0xdf12a98b98b9a90c,0x3e61210b0b35f570,0x1e63e915b6d16d5b,0xe97e61e95b6d0b5b,0x703fe676662f7661,0xb45f970dfde79ee,0xa70dfbc40970df0b,0x94bc0b41e981f4bc,0x110b55f110b0e05e,0xe150b551010b67f,0xb5510eb0b110b35f,0xb4b1c10bebeb1150,0xf85f75f65f31c4b0,0x45f010b00100149,0xe0b1c9c9c1c1001,0xf1010195f00b10b0,0xb0b101c9c9c1c70,0x1cc3f1100101010,0xb9c00b100b1001,0xf0e5b0c40101c10b,0xe40c0c5b45b5b59,0xb0e5b15b55b50e5b,0xb2b1e5bad5beb5be,0x5b5b42b5bbb5bbb5,0xb5b45b5b46d1e5b4,0xa5f5b5b445b45b45,0xad10015b5b45b5b4,0x81f45b5b44ad8c8c,0x110c3fad111efc4,0x5b5b4010145b5b41,0xb5b5b45bfc41efc4,0xdf7b0e757b676757,0x7b44023c7b3c2580,0x5c5c0bc0c0e467b6,0x8b0a7b0c0c045cbc,0x7b777b777ba08b7b,0x7b7bc7477b7477b7,0x7b7b4420220277b7,0xb4020204bc0bc0e4,0x3d23d24bcbc447b7,0x4bc47b47b4404404,0x2f0e077f0e0100bc,0x5050eb3e05050e0e,0x69f304b04b0e0eb0,0x2e045f6e06cd3f6c,0xfd7e08c09c6b6b9c,0xe0b5fbe09c6b6b9c,0xbc5e40c0e40c400f,0x4045450e45b02fe4,0x42b1e48c4eb4eb0e,0x41e8c1e02b4bb4bb,0xfcdcdcfc481f2e,0xe41e01e42e0b5f8c,0x40e61e4fcdcdcfc1,0x4eb4eb0e4045450e,0x460c45c45c40c48c,0x7b2b9bb9bb92b96,0x463e48c0b0b7b07b,0x44000b0b001e92e6,0x61e41e91e6460e40,0x1e61e96461e91e64,0x8b10f52510f8b269,0xc3b3c3b780df20ea,0xb0c2b996960e9323,0xc32b5c2b5c5c2b2,0x1f2aa8ba8b0ea0c,0xb1e923b3b223310f,0xb320ea740dfaa1e2,0x3ea32e2b1e9233b3,0xe2b92b1ea1e2b1e9,0x333b0e4b2ea91ea1,0xb5333b79f333bc5f,0x1c13b11c03b3353,0x333beb353b53eb3b,0xc1e391ff5fe5fd5f,0xb30f4b1e39c1c1c9,0x1c1c9c0e4b33b0e4,0x30f4b3b0e3bd339c,0xf7e31c1c9c333b4b,0xd31c333b4b4b3be3,0x3b3b9c4b4b33b1cb,0x2b5d2b0c2b3b4b4b,0x5d0ebb1e5d2b2b0c,0x2b0ebb2b2ebbfc8e,0xbeb0e2b32b52b50e,0x2b5b0e2b44f2beb2,0xb44f1e3bb2bbb40e,0x2b3ebb1efc44fcbc,0xc1ebb6e3e3f44f33,0x7521ebb2b2ebb1ef,0x80df20ea5cc8b78b,0x960e9323c3b3c3ba,0xb5c5c2b2b0c2b996,0xa8b0ea0c0c32b5c2,0x73b7277cc772aa8b,0xb321ea72b72b7979,0x3ea32e2b1e9233b3,0xe2b92b1ea1e2b1e9,0xb89f333b0e4b5ea1,0x3353b5333b8bf333,0xeb3b01c13b11c03b,0xc87f333beb353b53,0xc1c1c9c1e36cf3f6,0x4b30f0e4b33b1e39,0xe3bd339c1c1c9c1e,0x9c33b30f4b4b33b0,0xb4b33bf2f7e31c1c,0xb3b1cbd31c333b34,0x3b4b4b3b33b4b9c4,0x2b2b0c2b5d2b0c2b,0xbbfc8e5d0ebb1e5d,0x52b50e2b0ebb2b2e,0xf2beb2beb0e2b32b,0xbbb40e2b5b0e2b44,0x44fcbcb44f1e3bb2,0x4f332ebb2bbb1efc,0xc1ebb2bbb6e3f2f4,0x6f2b6ebb2bbb1ef,0x3f240ff1f81d31f,0xdf1819bf0840f40f,0xb58550ddbeb80931,0x4b9b38ebeb390dfd,0xf04f97f16f39b4b8,0xd0d2f1f831f06f14,0xd69f65fe1fe4f20,0x87f9b9bd5f0ddbdb,0x8a7f899f820f20f2,0x89b8390dfdb80ddb,0xd20d0d20da9f29b,0xb9b2b7f0e0d20ddb,0xddbdb390df0d0d9,0x9babd7f9b9bc7f0d,0x14f04f97f16fdb9b,0xf60f13f6c34f24f,0xf40f6c60f6cac6c6,0x4d7d6c75f6c17f13,0x7d6ce7f6ce5f6c4d,0x23fa1f34f1d24f0e,0xd4d60f4d7d08ff7f,0x41df18f26f8a0df7,0x3c6c56c3c60fb9fe,0xac60facc9f60f5ac,0xac4d60f4d7dac60f,0x60fac60f28f7d60f,0xc1351df16c038fac,0xeb6c54d54deb7d06,0xc4b551df4b6c3d9f,0x60f4d4d8a0df7d36,0x36f851dfe9f48f7d,0xf31f06f4d7d4d7d,0x1d3c7c60f34f24f2,0x1abf046f3c1d51d5,0x1deb7c0f9f1c51df,0xfbbf358feb7c51d5,0x61df4b56f30f4bcb,0x31f06f68f3361df2,0xd1af78f0af34f24f,0xcd3f85f05fb2f3e1,0x88f66ff5f7c1d1d7,0xebfdbf76f0e7cf3f,0xab0df7c0e1d7cfbf,0x1d0cf071df3af2af,0xc0e1d7c7c1e1d1cf,0xdf7c1e1d4af7c1d7,0xf54f5af7c0e1dab0,0xf6c1d7c1d7c33f98,0x2cf220ff1f860f13,0xf14cf3cf0820f20f,0xb886f06af5cf18a8,0xdb0dfdb58552ddbe,0x30f4b43f9b38ebeb,0xf1f87af364f9b4b8,0xc21af78f0af13f6c,0x2d6c49f6c39f22d6,0x26c9b9b91f6cdbdb,0xb8b1f8b8f840f40f,0xb89b8db0dfdb82dd,0xb2d22d2d22d53f29,0x9b9b296f0e2d22dd,0xd2ddbdbdb0df2d2d,0xb9babc8f9b9b6cf2,0x808a6f08af008db9,0xdb2e02002876fa1f,0x21089c9b9b9c0db,0x50dbeb80e06c0df0,0xb09b08ebeb0db585,0xc29af309b4b830f4,0x80db80e0807cf008,0x20029b89b8fddb,0xb9b2b6f0e020db02,0x9b9b0e0dbdb0e09,0xdbf23f99fdb9b9b0,0x10b0b27f01001b8f,0x1aaf110b10b8cf10,0xe0b1c9c9c1c100,0xf101012e010b07cf,0x9cf1101c9c9c1c70,0x50b3c13c11010b0b,0x1100101051503c0b,0xb10110b0101cbaf,0xb110b9c010b00b10,0x1ceb0b551050bebe,0xf4b11c4b0bc6f31,0x91df1180101c10b3,0xf112008391df1182,0x551dbeb8110b9c0d,0x84b9b18ebeb1db58,0x28ebff7f839b4b,0xb1c1dbdb100b0b02,0xf010b080e0b1c9b9,0x870fdb81db80491d,0xb12100b0b129b89b,0x9b9b2acf11021d,0xc0b9b0b00b1db0b1,0xe0bcf0e0db9b9b1,0x503c3c00100ccf,0x50ebeb2e03c055,0xf304b04b0e0eb055,0x5f5e0b1ffbf08fa7,0x8c09c6b6b9c2e09,0x6b9cfd3e0491df3e,0xdcfae0d8f0e09c6b,0x3ecf3384e0caf9e0,0x33282af26f838daf,0xb3dbdb39c1c1c9c2,0x84e4b33b4b30f4b3,0xdf031c18fcf131c0,0x3db58553dbeb8e91,0x81c80e4b333bebeb,0x30f4b3db8bddb89c,0x23321c9c233b0e4b,0xb3bf91df0e323db3,0xb1cbddbdb333b4b4,0x4b4b3b3b9c4b4b33,0xb33b0a1df9b33b3b,0x53b54b3c1e4be8f9,0x9b13b19b03b3c9b,0x3beb9b53b59beb3b,0xc1e39b0cfb9f9b33,0xb4b33b1e39c1c1c9,0x9b1c9b0e4b3b30f4,0x4b33b339bbd39b9c,0xe31c1c9c34b30f0e,0x333b34b4b33beaf7,0xb4b9c4b3b1cbd31c,0xc9fa9f3b4b4b3b33,0xe50110011053f1cf,0xc013c109c6b6b9c1,0xec2e5d8f019cf103,0xeb5ec6e59c6b6b9c,0xe510101e5ec51010,0xf3e5faf2e5ec0df7,0x2ff4f96f4af28fb7,0x50f50fe3fb5fc3fc,0xfdcfacfbafb6ff2f,0x74feaf50f50ff91d,0xf48fc7ff8f50f50f,0x9f003b1e06cf5a,0x33b2e09c2e03b0bf,0x3b0e4b3b30f4b4b,0xe03b9a1df08a1df0,0x3b3b30f4b4b33b37,0x3b74fbe053b00500,0xeb3b0e4b3b04b4b0,0xb3e0103beb053b50,0xb4b4b3b03b0e4b04,0xbf110baa1df110b3,0xdf110bca1df110b1,0xe150b551010bda1,0x510eb0b0e4bea1df,0x7f003bebeb1150b5,0xf01001c8f33f36fd,0x4b3b1001010b0b37,0xb0b00e4b33b4b30f,0xb30f4b3b31010100,0x1010100b0b1033b4,0x3b4b4b3bf8f1100,0xb00e4b03b0b100b1,0x749e7173b4b4b3b4,0x1eded115767576ae,0xf2c14bc1bc440040,0x3c70d0df72c10f10,0xc757676750e73c7,0xb78b7a70c75c75c7,0x2c4bcbc441ed4a78,0xf44144142c10fed,0x1b441bbc4bc42c41,0x1b3c111b6151b506,0x1b67b51b1d0df13c,0x45c1b5cbc0c1b546,0xacc8b1b8bcca1b0c,0xdf1b8c1b111b011b,0xbc1b441b7b41b1d0,0x11011cc1bcc1b41b,0x114bc1bc447b7b40,0xbcbc447b7b40cccc,0x44148ccccc1d0df4,0xe6bc4bc47b47b441,0x75706e73e65e7070,0x73c73c72d0df0e75,0xc75c75c70c75e67,0xb0b00a78b78b7a7,0x905b6d06d5b1e600,0x1e95b6d0b5b1e61e,0x1b5041b0e61e97e6,0xf03c1b3c0b01b005,0xb5c6d0c1b5e63d0d,0x98b8b09a90c5b5c1,0x1b001b001baa998b,0x6d1b3e63d0df1b0b,0x6000b0b001e95b1b,0x61e905b6d06d5b1e,0x7e61e95b6d0b5b1e,0x1eeb1e545b5b41e9,0xdcfc4a5f5b5b6bf4,0x1eeb55c55c55fcdc,0xafeb555b45b40e0c,0xe45b45b45eebce5f,0xb42b0c2b3e40ebb1,0x2b2ebb3e42b2b0c2,0xf0e2b8ccbcb8c1e0,0x42b2b0b1df2bfa1d,0xc001ebb2bbb4fc1e,0xb02b50e2b2e074f8,0xe2b1ebb2bbb1e452,0xbb1e4eb2b8c2beb0,0x2b2b4ebb2b5ebb2b,0xe2b1b1df5b2b2b0c,0xc0e2bdc0e2b0c0c1,0xe2b12b52b50e2bd,0x2b1ebbdc2beb2beb,0xb5b40ebb5b45b4bb,0xbb5b0e45b45b5b45,0xadcbcbad10012b2e,0x112b2ebb40e5bdc4,0x45b5b410110f8fad,0x2b2ebb45b5b41ebb,0x9e70ea1e79d72ebb,0xd9d578b7578b73ea,0xd2e2b1e939d3b3b9,0x3c73c75d0df71ea9,0x5c70c0e7676790e7,0xaa8ba8b0ea0c75c7,0xe2b92b1ea1e2b1e9,0x2c51b52c8b1b8ea1,0x2c3c1b3c3b9d1b8b,0xc2b996960e96d0df,0xea0c2b5c2b5c2b0,0x2c9d1b1ea8ba8b9d,0xe92c1b3b1b9d2c1b,0xd9d1ea9d0ea1e2b1,0xd2e2b1e939d3b3b9,0x2b1ea1e2b1e91ea9,0x94f72ea91ea1e2b9,0xa2e793e79d0df2e7,0x9d0dfaa72ea1e70e,0x1e909d0df3b3b09f,0x2e2b50e7572b1df7,0xe9aad0df1eafa1df,0xb3c0e73c79d0df71,0x78b7a9d0df1ea1e2,0xe2b92b7678b7678b,0x5c70c0c770ea9aa1,0x8ba66aa0c75c5c77,0x1ea6a8b7a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w275,w0,w2,w3,w19,w60,w215],[w475,w0,w2,w3,w19,w60,w215],[w0,w459,w2,w3,w19,w60,w215],[w460,w0,w2,w3,w19,w60,w215],[w0,w435,w2,w3,w19,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 213) (nx := stop_x_7) (decHints stop_P 414 [0x2c51b52cb0f1b0ea,0x3c3bbd0df1b3b1df,0x698b9bd0df2c3c1b,0xc2b5c2b0c2b8b969,0xb6a8ba8ba6a0c2b5,0xf1bc0f2c1b2ca4f1,0x9bd0df2c1b3bbd0d,0xbfbd0df3ea1e2b3e,0x2b1e90bd0df3b3b0,0xe2b1e91ea0b1df2e,0xcd5ea1e2b92b1ea1,0xfcd0ea007cd70b0f,0xb9023c3b3c3bcd0d,0x2b2b0c2b8b969698,0xa0c0c02b5c2b5c5c,0x3b220026a8ba8ba6,0xb021ea1e2b1e923b,0x3ea02e2b3e9203b3,0xe2b92b1ea1e2b1e9,0x73e6765e70e65ea1,0x757574b1df73ea1e,0x6773c73c7dd0df0e,0xc7668b8b668b667,0xba8b0ea0c75c75c7,0xb0baa1dfdd0dfaa8,0xdc2e2b1e61dd0df0,0x7e61ea1e2b1e61ea,0x51b52cdc1b0e61ea,0xb3c0bdc1b5b1df2c,0x68b0e6ed0df2c3c1,0x5c2b5c2b0c2b668b,0xea8ba8bdc0ea0c2b,0xc1b0b1b2c1b2c1b1,0x1eadc0ea1e2b3e62,0xd0df0b0b1bfed0df,0xe61eadc2e2b1e61e,0xc21ea9e61ea1e2b1,0xb0b22002721171d,0x60eadcaa1e2b1e62,0x6123c0b3c0bdc20e,0xb2b0c2b668b68b0e,0xc0c12b5c2b5c5c2,0xd0df12aa8ba8b0ea,0x3e61210b0bea1dff,0xa1e2b1e63ea12e2b,0x1ea9e61e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 85 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w10,w0,w2,w3,w19,w60,w215],[w11,w0,w2,w3,w19,w60,w215],[w22,w0,w2,w3,w19,w60,w215],[w0,w2,w3,w19,w34,w60,w215],[w23,w0,w2,w3,w19,w60,w215],[w74,w0,w2,w3,w19,w60,w215],[w333,w0,w2,w3,w19,w60,w215],[w339,w0,w2,w3,w19,w60,w215],[w0,w1,w2,w19,w60,w215],[w0,w343,w2,w3,w19,w60,w215],[w39,w0,w2,w3,w19,w60,w215],[w144,w0,w2,w3,w19,w215],[w0,w476,w2,w3,w19,w60,w215],[w0,w2,w3,w345,w19,w215],[w0,w2,w3,w348,w19,w60,w215],[w349,w0,w2,w3,w19,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 85) (nx := stop_x_8) (decHints stop_P 1207 [0xf3c0e20f5d0f1e5,0xfe0f41f20f20f3c2,0xc5f0f22f684f693,0xc0cec55c55c5c55,0x6f8b12f8b12faa3f,0x1f1e20fd0f3e5ad,0xfa0f1e561f51f32f,0x20f02fe511f12f12,0x1e5ec51e20f1e51e,0xf5e542f12f12fd1f,0xf3c73c40f40f75d0,0xf67694fb0f740f40,0xc55c5c550c5b4fa4,0xb740dfa70c0cec55,0xf2e5d0f5ac4f8b78,0x5771f729f740f740,0x2fe57740df7e6f1e,0xc51e40f1e51e40f0,0x40df740dfc0f1e5e,0x50e0f40e61e552f7,0xc43c8c4bf4f6f054,0x4f40df21f44bf8c3,0xfdca90c45c45c40c,0x2fa62f98b48b8b07,0x8c8c4bf29f0001f7,0xc421f40e682f64bf,0xd4f4bf9dcdc94bcb,0xdfbc4466404bf8c0,0x649dc0992f4bc860,0xf49dcdc94bcbc446,0x96e4f96860df46a2,0xf71732f94bc917f6,0xf3e682f670b7a60d,0xf797976d75b6f40d,0xa60df0b0bb2fa60d,0xf6d5b52e639f2e61,0xe61e927f5b6d370d,0x5b3c0e63c6a60df2,0xc0cce61e95b6d0b,0xfa660c65c5c665c6,0x1e9668b8b668b6f4,0x637f0e650e64bf66,0x1e6870df63c63c0e,0xc0c665c65c5c660c,0x1151fa68b68b0e60,0x70df0b0b870df71f,0x5b6d6d5b66bf2e68,0xf0b0be1f870df1e9,0x80df6d5b1e61870d,0x5b1e61e905f5b6d4,0x1e694e61e95b6d0b,0xf05750b0f70e61e9,0xc3c73c8c680df715,0xc74bf21f4680df8,0x78bdca70c45c75c4,0x7680df70761fa98b,0x7466bf0e621f478c,0x7bf680df7dc797bc,0xbc446640680df8c0,0x9dc0925f4bcf40df,0x9dcdc94bcbc44664,0x69696f40df46c2f4,0xea50ea0e8b94bc9,0x80dfa3ca3c0ea47f,0xa5ca0ca9a6a60ea8,0xf33a0f8ba8b0ca5c,0x880df4b4b880dfe6,0x80dfa3e8b1ebb1e9,0xe93880df4b4b57f8,0xb1e91e8bd2f2ebb1,0x8b1ebb9bb1e8b1eb,0xa35f0ea50ea8e8ba,0xeab80dfa3ca3c0e,0xca5ca5ca0ca9a6a6,0x80df73711f8ba8b0,0xa8b1ebb797974b7b,0x4b4b45fb80df2e8b,0x81f2ebb1e93b80df,0x8b1ebb1e91e8ba8b,0x2e8b1ebb9bb1e8ba,0x5f65f67f55f1e8ba,0x7bfe1fb2fd4f1e57,0xc45f30f30f57f1e5,0x5c3f95f49f85f0e3,0xa5f30f30f59fec2e,0x5ec2e5e2f9e577f5,0xe5d3f30f30f69f1e,0xf4c5f1b5f1e0f41,0xdf8c8c9c0df1e5b,0x69dcdc91e546649c,0xf13c43c19c0df40e,0x55c5c550c1e59c0d,0xb48b1a90c0cec55c,0x2e577f9c0df55a98,0x91e546649e50e656,0x69696556ec59dcdc,0x6d5f0e679f0e61e5,0x6c0df63c63c0e656,0x665c65c5c660c1e6,0xe5a68b68b0e60c0c,0x66c0df0b0b6c0df1,0x652e63e51e91e51e,0x57e61e91e51e67e5,0x5f8e0c0e5c1e0c1e,0xf92f1eeb1e53e0ce,0xfbbbbd2f25f05f27,0x5eebae5e2feb5581,0xe3f0ea91fbbbbf5f,0x4b7d0df1e5aa89fa,0xe8b1e51e97d0df4b,0xfa3ca3c0ea0e8ba2,0xa0ca9a6a60ea7d0d,0x8b0c0caa5ca5c5ca,0xe51e9a3e8bde58ba,0x8ba8b1e5ec51e8b1,0xe0c1eebec55eca6e,0xb9bbbb9c2f66a2f1,0xc50c0c5ebeb5ece,0xe0c5ec5ec566ec0e,0xe0c0e5c2eeb66eb1,0xdfc0f00d1f6bb691,0xf0ea8d0df4b4b8d0,0x9966e4f9aa87fa8b,0x8d0df1e8ba8b1ebb,0xea08d0df4b4b69f,0xf2ebb9669aaf3fa5,0xfa3c0ea1e8ba8bf5,0xb1ebb96693ca8d0d,0xa5ca5ca0ca4e8ba8,0x6bbbb69bb8b68b0c,0x6f2f0e61e8b63e8b,0x631f0e650e606f0e,0xe8b0e0df63c63c0e,0xc665c65c5c660c60,0x52f1142f8b68b0c0,0xf60e0df4b4b0e0df,0xdfa2e8b1ebb1e617,0x10e0df4b4bd3f0e0,0xe61e8b91f2ebb1e6,0xb68b3e61e8b1ebb1,0x6e8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w3,w19,w60,w215]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 47 [0xfe0f1e3c41f55d0f,0xbf0f1e5c22f84f93,0xf1e3cd6f3ca3f8b8,0x1f51f2e5c532f501,0x3c1e5c1e3c58b8b6,0x8b11f1e5ca0f5c1e,0x1e5cd1f8b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0x4c6a7f6a48ea6aea
def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 25) (p2 := 27) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130274__k13

theorem PEqualNP.Outside.V_meta_130274__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5506353588880435946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5506353588880435946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130274__k13.upper, PEqualNP.Outside.V_meta_130274__k13.lower⟩
