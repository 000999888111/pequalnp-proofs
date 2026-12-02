import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130270__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17506321826814554866
def w2 : Nat := 12153149036796881064
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 2459565876494606882
def w6 : Nat := 18229723555195321596
def w7 : Nat := 868082074056920076
def w8 : Nat := 14757395258967641292
def w9 : Nat := 17940362863843014904
def w10 : Nat := 14178673876263027908
def w11 : Nat := 4919131752989213764
def w12 : Nat := 18085043209519168250
def w13 : Nat := 723401728380766730
def w14 : Nat := 16915778314696714944
def w15 : Nat := 18374966859414961920
def w16 : Nat := 15402545749803718080
def w17 : Nat := 12249977906276641280
def w18 : Nat := 13889313184910721216
def w19 : Nat := 14699973487531969536
def w20 : Nat := 17294086455919964160
def w21 : Nat := 6124988953138320640
def w22 : Nat := 16927600444109941482
def w23 : Nat := 3038287259199220266
def w24 : Nat := 13835269164735971328
def w25 : Nat := 4539697694678990592
def w26 : Nat := 3526372316402430192
def w27 : Nat := 17307597460963651632
def w28 : Nat := 922126094231669964
def w29 : Nat := 14703351238792891404
def w30 : Nat := 57421771435671756
def w31 : Nat := 67555025218437360
def w32 : Nat := 10127624197330734220
def w33 : Nat := 5497853135693827148
def w34 : Nat := 11574427654092267680
def w35 : Nat := 3472328296227680304
def w36 : Nat := 5787213827046133840
def w37 : Nat := 17216961135462248174
def w38 : Nat := 18422818335611355050
def w39 : Nat := 13455272147882261178
def w40 : Nat := 3684563667122271010
def w41 : Nat := 17339123139398922400
def w42 : Nat := 18062524867779689130
def w43 : Nat := 16204198715729174752
def w44 : Nat := 1012762419733073422
def w45 : Nat := 1157442765409226768
def w46 : Nat := 12731870419501494448
def w47 : Nat := 15914838024376868060
def w48 : Nat := 14738254668489084040
def w49 : Nat := 1083695196212432650
def w50 : Nat := 18432388630850633676
def w51 : Nat := 6144129543616877892
def w52 : Nat := 17348130476094714048
def w53 : Nat := 12316969972951591662
def w54 : Nat := 12320347724212513530
def w55 : Nat := 14770906264011328764
def w56 : Nat := 18420003542893920160
def w57 : Nat := 6845575888801652480
def w58 : Nat := 17364456273855836410
def w59 : Nat := 17316604797659443280
def w60 : Nat := 768438411859724970
def w61 : Nat := 12295014589755599520
def w62 : Nat := 6147507294877799760
def w63 : Nat := 1080880403494997760
def w64 : Nat := 47851476196393130
def w65 : Nat := 18442521884633399280
def w66 : Nat := 6148826365234054400
def w67 : Nat := 8574984534393648896
def w68 : Nat := 14757183276561730560
def w69 : Nat := 18446462603027742720
def w70 : Nat := 274877907008000
def w71 : Nat := 14771525306237779968
def w72 : Nat := 11725260720810
def w73 : Nat := 3689292520605548544
def w74 : Nat := 8608472360048619520
def w75 : Nat := 18374961361856821760
def w76 : Nat := 18446726485818470400
def w77 : Nat := 3675006566022528768
def w78 : Nat := 15987162954376007680
def w79 : Nat := 9838265851030571690
def w80 : Nat := 13474975696904305408
def w81 : Nat := 3674948291906243072
def w82 : Nat := 2459575256703183530
def w83 : Nat := 6148908828606156800
def w84 : Nat := 18432318485444739072
def w85 : Nat := 13522826073589070506
def w86 : Nat := 14757381188654776320
def w87 : Nat := 18374838216554482176
def w88 : Nat := 13474974597392677376
def w89 : Nat := 3689345297163694080
def w90 : Nat := 18446479095702163200
def w91 : Nat := 3689295819140432640
def w92 : Nat := 280375465148160
def w93 : Nat := 13513256877861419912
def w94 : Nat := 18446612720724707464
def w95 : Nat := 14771675423934744712
def w96 : Nat := 14757320200119158920
def w97 : Nat := 18374950366740541440
def w98 : Nat := 18374836017531226112
def w99 : Nat := 18374950847776878704
def w100 : Nat := 18014673391583296000
def w101 : Nat := 275951648832250
def w102 : Nat := 3674993371882992384
def w103 : Nat := 18446737480934750720
def w104 : Nat := 18374873400926579200
def w105 : Nat := 3674974680185315840
def w106 : Nat := 186916976765440
def w107 : Nat := 263882790727680
def w108 : Nat := 18446738211079191210
def w109 : Nat := 3675204478115574528
def w110 : Nat := 14699960293392433152
def w111 : Nat := 18422812838053214890
def w112 : Nat := 2531637764200476450
def w113 : Nat := 3675217672255110912
def w114 : Nat := 4971898123472321280
def w115 : Nat := 13474770088229863424
def w116 : Nat := 205608674441984
def w117 : Nat := 4971692514797879296
def w118 : Nat := 17654092951216713728
def w119 : Nat := 47862471312673450
def w120 : Nat := 18374761250740519936
def w121 : Nat := 18446649520004508160
def w122 : Nat := 14468034567615334600
def w123 : Nat := 14738250270442571912
def w124 : Nat := 3675068138673698560
def w125 : Nat := 3732471218411693772
def w126 : Nat := 3675142905464404736
def w127 : Nat := 14757382064828104908
def w128 : Nat := 16492674420480
def w129 : Nat := 14771538500377316352
def w130 : Nat := 9982380893111093896
def w131 : Nat := 216189274838535936
def w132 : Nat := 6125026336533673728
def w133 : Nat := 18374702976624234240
def w134 : Nat := 14757445690473642666
def w135 : Nat := 3689304245866269354
def w136 : Nat := 6124999948254600960
def w137 : Nat := 18374686483949813760
def w138 : Nat := 12297817657212313600
def w139 : Nat := 6148920553866877610
def w140 : Nat := 3689357022424414890
def w141 : Nat := 12249983403834781440
def w142 : Nat := 18432387754677305088
def w143 : Nat := 69269232566016
def w144 : Nat := 13527611148194265770
def w145 : Nat := 6196759574658109440
def w146 : Nat := 3674937296789962752
def w147 : Nat := 3674990073348108288
def w148 : Nat := 18446615065776851626
def w149 : Nat := 205239307254442
def w150 : Nat := 6148909172203540560
def w151 : Nat := 14757382013288497344
def w152 : Nat := 18446742978492890880
def w153 : Nat := 3689361789838114560
def w154 : Nat := 13527611216913742522
def w155 : Nat := 14699976786066853632
def w156 : Nat := 18432319310078460096
def w157 : Nat := 18446727516610621680
def w158 : Nat := 9838265713591618186
def w159 : Nat := 14757397681329196800
def w160 : Nat := 4957421730039352524
def w161 : Nat := 6196776067332529920
def w162 : Nat := 18446683089468901512
def w163 : Nat := 3708432819026329600
def w164 : Nat := 12321759522912710400
def w165 : Nat := 18446673709260324864
def w166 : Nat := 3746782685100457728
def w167 : Nat := 4957553671434716364
def w168 : Nat := 2497987794940109482
def w169 : Nat := 6124900992208078080
def w170 : Nat := 4919132852500841796
def w171 : Nat := 13489274845626861568
def w172 : Nat := 9800113166905048832
def w173 : Nat := 8608349214746279936
def w174 : Nat := 4900047237603686144
def w175 : Nat := 14700029562624999168
def w176 : Nat := 8574853692509913088
def w177 : Nat := 130841883735808
def w178 : Nat := 14757170082422194176
def w179 : Nat := 264913582878960
def w180 : Nat := 3689442638302513288
def w181 : Nat := 71776703193481352
def w182 : Nat := 14757450449297407742
def w183 : Nat := 18374691981507953920
def w184 : Nat := 70644695842880250
def w185 : Nat := 17654379923751630080
def w186 : Nat := 18446473641093696010
def w187 : Nat := 18374697479066094080
def w188 : Nat := 3689329904000901632
def w189 : Nat := 13489312229022214656
def w190 : Nat := 18446556061516125440
def w191 : Nat := 18446650250148948650
def w192 : Nat := 3689480167726754474
def w193 : Nat := 14699898720741263360
def w194 : Nat := 18374779942438196480
def w195 : Nat := 187647121205930
def w196 : Nat := 3746713415867891712
def w197 : Nat := 93458488382720
def w198 : Nat := 1225072557418370304
def w199 : Nat := 3689557434188427504
def w200 : Nat := 13474919621811275776
def w201 : Nat := 8608356911327676160
def w202 : Nat := 8574976837812252672
def w203 : Nat := 8574861389091309312
def w204 : Nat := 12249801984416156160
def w205 : Nat := 3674940595324846848
def w206 : Nat := 14738179901698377864
def w207 : Nat := 18413117198488340616
def w208 : Nat := 17149969068787297792
def w209 : Nat := 262705969688302
def w210 : Nat := 17216944720097239040
def w211 : Nat := 17216713822655352320
def w212 : Nat := 17149953675624505344
def w213 : Nat := 17149722778182618624
def w214 : Nat := 18446728684841726464
def w215 : Nat := 18374700777600978176
def w216 : Nat := 15924956984508469248
def w217 : Nat := 15924742579741003008
def w218 : Nat := 18446728830870614562
def w219 : Nat := 15987163847729205456
def w220 : Nat := 2459795468266435314
def w221 : Nat := 3459028397416574976
def w222 : Nat := 3396328892856938274
def w223 : Nat := 15986948549608541440
def w224 : Nat := 18384522861003076130
def w225 : Nat := 14699762381299387392
def w226 : Nat := 2459794574913237538
def w227 : Nat := 2459580170145771298
def w228 : Nat := 18446668211702184704
def w229 : Nat := 18446537661876225092
def w230 : Nat := 13527599422933544960
def w231 : Nat := 13527418003514919680
def w232 : Nat := 12297652730468108800
def w233 : Nat := 13474963602276397056
def w234 : Nat := 13474782182857771776
def w235 : Nat := 3963228146148325120
def w236 : Nat := 18374906386275420160
def w237 : Nat := 18431202240624117960
def w238 : Nat := 14411794762589862650
def w239 : Nat := 14468089757945101050
def w240 : Nat := 14482108531202509050
def w241 : Nat := 3603155654384089850
def w242 : Nat := 3617229403222899450
def w243 : Nat := 3675214347950423034
def w244 : Nat := 3603154580642265600
def w245 : Nat := 14771812278772696320
def w246 : Nat := 18014618416001894400
def w247 : Nat := 18374910784321932288
def w248 : Nat := 70589720261478650
def w249 : Nat := 18374742559042843392
def w250 : Nat := 14411793688848038400
def w251 : Nat := 3963173170566923520
def w252 : Nat := 3675213274208598784
def w253 : Nat := 4251462920413657856
def w254 : Nat := 18374901988228908032
def w255 : Nat := 18430071925490631876
def w256 : Nat := 14771534145280477194
def w257 : Nat := 4957412933946328268
def w258 : Nat := 18446687779573189836
def w259 : Nat := 14757319616003606528
def w260 : Nat := 13527593556008217258
def w261 : Nat := 9838263652007315626
def w262 : Nat := 6196747256691901644
def w263 : Nat := 18432385332315749580
def w264 : Nat := 12321717518132545740
def w265 : Nat := 12297791853048793224
def w266 : Nat := 18432257496909121672
def w267 : Nat := 3689330050029789730
def w268 : Nat := 18432369939152957132
def w269 : Nat := 57496538226377932
def w270 : Nat := 14757245141270676548
def w271 : Nat := 2498076099467735802
def w272 : Nat := 18446686903399861248
def w273 : Nat := 3689345503322124336
def w274 : Nat := 3746767223218188528
def w275 : Nat := 14771737443262513392
def w276 : Nat := 14757245725386228940
def w277 : Nat := 14757320492176935116
def w278 : Nat := 12658122850304700330
def w279 : Nat := 14973571339666640844
def w280 : Nat := 13892690936171643084
def w281 : Nat := 12369892474085879722
def w282 : Nat := 18374699678089350144
def w283 : Nat := 18062515487571112482
def w284 : Nat := 225176545447116
def w285 : Nat := 14757434996005073136
def w286 : Nat := 12249966911160360960
def w287 : Nat := 14757390568863352968
def w288 : Nat := 3689347642215838242
def w289 : Nat := 14757397604019785454
def w290 : Nat := 14757385878759064644
def w291 : Nat := 14070312864972
def w292 : Nat := 17216956445357959850
def w293 : Nat := 12297827037420890248
def w294 : Nat := 12297820002264457762
def w295 : Nat := 4919273074593154252
def w296 : Nat := 9838334166780397772
def w297 : Nat := 12297818344407081120
def w298 : Nat := 18432372086636605632
def w299 : Nat := 72041032660807920
def w300 : Nat := 3689348595698578176
def w301 : Nat := 18374951397532692720
def w302 : Nat := 18389305796714557488
def w303 : Nat := 18432388579311026112
def w304 : Nat := 18446674533894045888
def w305 : Nat := 71776119077928960
def w306 : Nat := 14757394382794312704
def w307 : Nat := 18374897590182395904
def w308 : Nat := 14771737237104083136
def w309 : Nat := 18389322289388977968
def w310 : Nat := 6124983455580180480
def w311 : Nat := 57434965575208140
def w312 : Nat := 3684562567610642978
def w313 : Nat := 275608051448490
def w314 : Nat := 14719105281917502532
def w315 : Nat := 18446474328288463530
def w316 : Nat := 9857408494503496908
def w317 : Nat := 18446476673340607692
def w318 : Nat := 9847836000240962218
def w319 : Nat := 17207355655850872524
def w320 : Nat := 18446473598144023040
def w321 : Nat := 18446468100585882880
def w322 : Nat := 18446475797167279104
def w323 : Nat := 9847868985589803178
def w324 : Nat := 12297818387356754090
def w325 : Nat := 14757398557502525388
def w326 : Nat := 12297834880031174570
def w327 : Nat := 9838265705001683592
def w328 : Nat := 18446612136609155072
def w329 : Nat := 9799982325021313024
def w330 : Nat := 18446593444911478528
def w331 : Nat := 8575134067975061248
def w332 : Nat := 18374817325833549568
def w333 : Nat := 150117696964744
def w334 : Nat := 13527556026583976072
def w335 : Nat := 9838394347862163336
def w336 : Nat := 17438203843052630528
def w337 : Nat := 267121196069618
def w338 : Nat := 15924971278159633664
def w339 : Nat := 242992069795072
def w340 : Nat := 18446500132451983906
def w341 : Nat := 17447774138291909154
def w342 : Nat := 18393901841219077188
def w343 : Nat := 18446683364346808520
def w344 : Nat := 18084988019189401800
def w345 : Nat := 14411738713266636800
def w346 : Nat := 3602934678316659200
def w347 : Nat := 18014398513676288000
def w348 : Nat := 14757174497648575492
def w349 : Nat := 18446678949120427204
def w350 : Nat := 18446731983376610560
def w351 : Nat := 18377512271783528970
def w352 : Nat := 18446538245991777484
def w353 : Nat := 4957562467527740620
def w354 : Nat := 18446613012782483660
def w355 : Nat := 9857404096456984780
def w356 : Nat := 14757244849212900352
def w357 : Nat := 3689311212303225088
def w358 : Nat := 4919281870686178508
def w359 : Nat := 15982242639840564480
def w360 : Nat := 12297679264776069666
def w361 : Nat := 8589302374813881600
def w362 : Nat := 9838301035402668714
def w363 : Nat := 18014662396467015680
def w364 : Nat := 6149008514797120170
def w365 : Nat := 18062513142518968320
def w366 : Nat := 12657946198299774720
def w367 : Nat := 6149085781258793200
def w368 : Nat := 12297906648934707440
def w369 : Nat := 9847833801217706154
def w370 : Nat := 14771675569963632810
def w371 : Nat := 3674955988487639296
def w372 : Nat := 3675143635608845226
def w373 : Nat := 18374874131071019690
def w374 : Nat := 9838338564826909900
def w375 : Nat := 17723336826295808240
def w376 : Nat := 17654374426193489920
def w377 : Nat := 17678299799219466240
def w378 : Nat := 6869413300897386240
def w379 : Nat := 11719107999768421026
def w380 : Nat := 18446729784353354496
def w381 : Nat := 17510262536618963712
def w382 : Nat := 18446500716567536298
def w383 : Nat := 2497847057451721386
def w384 : Nat := 1085086035472220160
def w385 : Nat := 224300372118528
def w386 : Nat := 18446612866753595562
def w387 : Nat := 2459715994191571626
def w388 : Nat := 15924821744578221312
def w389 : Nat := 18229710309516177648
def w390 : Nat := 18158777584576425984
def w391 : Nat := 3472540227093983472
def w392 : Nat := 3689517697150995660
def w393 : Nat := 18216198479838769152
def w394 : Nat := 14973359357260730112
def w395 : Nat := 11577242446809702570
def w396 : Nat := 6125138486719732992
def w397 : Nat := 8574947150998295808
def w398 : Nat := 17510259238084079616
def w399 : Nat := 17524614461899665408
def w400 : Nat := 4554000141936430848
def w401 : Nat := 18446740556131335372
def w402 : Nat := 18446674585433653452
def w403 : Nat := 4991190446555546948
def w404 : Nat := 228475080331212
def w405 : Nat := 864916305201908940
def w406 : Nat := 57421719896064192
def w407 : Nat := 48038393173158570
def w408 : Nat := 67818908009165040
def w409 : Nat := 12295003594639319200
def w410 : Nat := 18442505391958978800
def w411 : Nat := 6147501797319659600
def w412 : Nat := 14757413950665317836
def w413 : Nat := 12297679848891622058
def w414 : Nat := 12297791999077681322
def w415 : Nat := 56075093029632
def w416 : Nat := 9838113388281462784
def w417 : Nat := 17216698429492559872
def w418 : Nat := 15986934255957377024
def w419 : Nat := 13527405908887011328
def w420 : Nat := 18084767257870336000
def w421 : Nat := 17723071912712929280
def w422 : Nat := 12249790989299875840
def w423 : Nat := 6196671613727866880
def w424 : Nat := 12297641735351828480
def w425 : Nat := 6148820867675914240
def w426 : Nat := 12321567108377804800
def w427 : Nat := 18085032171453214960
def w428 : Nat := 5787390436101386480
def w429 : Nat := 6125175870115086080
def w430 : Nat := 12250071364765024000
def w431 : Nat := 18158790778715962368
def w432 : Nat := 18229445395933298688
def w433 : Nat := 278159262022908
def w434 : Nat := 18446475848706886668
def w435 : Nat := 17578393774649966592
def w436 : Nat := 14699749187159851008
def w437 : Nat := 18446518678120772352
def w438 : Nat := 17578658688232845552
def w439 : Nat := 17365598692207165440
def w440 : Nat := 11574438692158220970
def w441 : Nat := 13889326430589865164
def w442 : Nat := 17294102948594384640
def w443 : Nat := 18422724877122972330
def w444 : Nat := 57646071807790284
def w445 : Nat := 12297642465496268970
def w446 : Nat := 14757170958595522764
def w447 : Nat := 18446744069414584320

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

def s1_T : Nat := 3761688987579986996
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32]
def s1_QM : List Nat := [1,2,8,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w8,w9],[w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w8,w3],[w11,w8,w3],[w8,w3,w12],[w13,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [2,4,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1999628746465745856
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,3,1],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (18374966859414961920,3,[0,2,1],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(17361641481138401520,4,[0,3,1],false),(14757395258967641292,4,[3,0,2],false),(18374966859414961920,3,[0,2,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(2,[(0,0,1)]),(4,[]),(3,[(2,0,1)]),(2,[(3,0,1)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[6,7,8,9,11,12],[0,1,2,3,4,5,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,128,256,512,2048,4096]
def s3_QM : List Nat := [1,2,4,8,16,32,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,3,2,6,13,14,4,5,15,16,7,17,18,21,8],[19,23,24,20,9,10,22,25,26,11,27,28,12]]
def s3_d_3 : List (List Nat) := [[w8,w14,w3,w15],[w8,w16,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w17,w18,w8,w3,w15],[w17,w19,w8,w3,w15],[w17,w8,w20,w3,w15],[w21,w18,w8,w3,w15],[w21,w19,w8,w3,w15],[w21,w8,w20,w3,w15],[w18,w8,w22,w3,w15],[w23,w18,w8,w3,w15],[w0,w24,w8,w3,w15],[w25,w0,w8,w3,w15],[w0,w18,w19,w3,w15],[w0,w18,w8,w20,w15],[w26,w0,w8,w3,w15],[w0,w8,w27,w3,w15],[w28,w0,w8,w3,w15],[w0,w29,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 12 [38551644280325]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 16 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w17,w8,w3,w15],[w21,w8,w3,w15],[w0,w18,w8,w3,w15],[w0,w19,w8,w3,w15],[w30,w0,w8,w3,w15],[w0,w8,w20,w3,w15],[w31,w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 16) (nx := s3_x_4) (decHints s3_P 147 [9550292536991750624,4733481879494199265,12688242158948495540,12835886018995101960,250836751036953667,2507153946663674113,4612830695969137259,2469185022701810498,8876509357774274818,4612830695985963843,3694151382747843618,3]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 7 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 7) (nx := s3_x_5) (decHints s3_P 26 [2981665871674478608,944698224749091]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64]
def s4_QM : List Nat := [1,2,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w32,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w8,w3],[w11,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w33,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w8,w3],[w11,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6221254864074593878
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16]
def s6_QM : List Nat := [1,8,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,5]]
def s6_d_1 : List (List Nat) := [[w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w8,w6],[w0,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 6944656592455360608
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [32,64]
def s7_QM : List Nat := [2,4,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 2 4 16 17 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,3,2]]
def s7_d_1 : List (List Nat) := [[w34,w18],[w35,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w34,w8,w3],[w35,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [4896]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1446803456761533460
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w37,w12],[w11,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w8,w12],[w11,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3847258686190007652
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,2,1],false),(18374966859414961920,3,[2,1,0],true),(3689348814741910323,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(2,[(0,0,1)]),(3,[]),(1,[(0,0,2)]),(1,[(3,0,2)]),(2,[(2,1,2)]),(4,[]),(0,[(3,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,5,6,8,10,12,13],[0,1,3,4,7,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,32,64,256,1024,4096,8192]
def s9_QM : List Nat := [1,2,8,16,128,512,2048,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 12 12 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,4,6,1,0,10,3,12,13,14,18,15,9,20,22,5],[7,16,17,19,21,26,27,33,11,34,36,38,39,8,23,24],[25,28,29,30,31,32,35,37,40,41,42,43,44,45,46]]
def s9_d_3 : List (List Nat) := [[w8,w22,w3,w38],[w39,w8,w3,w38],[w40,w0,w8,w41],[w8,w41,w42,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [4]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4_0 : List (List Nat) := [[w0,w18,w37,w3,w15],[w35,w0,w37,w3,w15],[w0,w8,w43,w37,w15],[w0,w8,w43,w3,w15],[w0,w8,w43,w15],[w44,w0,w8,w37,w15],[w45,w0,w8,w3,w15],[w0,w46,w8,w3,w15],[w35,w11,w0,w3,w15],[w0,w8,w47,w3,w15],[w35,w36,w0,w8,w15],[w40,w0,w8,w3,w15],[w0,w8,w41,w3,w15],[w0,w8,w41,w15],[w0,w18,w8,w3,w38],[w35,w0,w8,w3,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 25 [2615254656537748227,1134972826333787]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := [[w0,w48,w8,w3,w38],[w40,w0,w8,w3,w38],[w0,w8,w41,w3,w38],[w0,w8,w41,w38],[w49,w0,w8,w38],[w21,w0,w18,w8,w3],[w35,w21,w0,w8,w3],[w0,w8,w22,w3,w15],[w0,w18,w3,w15,w50],[w0,w39,w8,w3,w15],[w35,w0,w3,w15,w50],[w30,w35,w0,w3,w15],[w51,w0,w8,w3,w15],[w0,w8,w52,w3,w15],[w0,w53,w8,w3,w15],[w0,w8,w27,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 28 [5269874847437291922,2450832551282131534,0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_2 : List (List Nat) := [[w0,w8,w27,w15],[w0,w54,w8,w3,w15],[w0,w8,w55,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4_2 : LevelN true s9_T 4 s9_d_4_2 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 6 [2433458]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := (s9_d_4_0 ++ (s9_d_4_1 ++ s9_d_4_2))
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append s9_l_4_0 (LevelN_append s9_l_4_1 s9_l_4_2))
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 35 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w8,w37,w3,w15],[w11,w0,w8,w3,w15],[w36,w0,w8,w3,w15],[w0,w8,w3,w15,w38],[w0,w8,w3,w38],[w21,w0,w8,w3],[w0,w18,w8,w3,w15],[w35,w0,w8,w3,w15],[w0,w8,w3,w15,w50],[w30,w0,w8,w3,w15],[w31,w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 35) (nx := s9_x_4) (decHints s9_P 230 [7713426401664192512,3819058059442075571,3653859679523707059,16154431796327127888,1306343032886672177,2547951901137420837,12991390886303499043,12412564649680185035,13672291533106057232,3732264966088080398,14701432893378535733,4265674185079337738,2529646454423022523,2166813118181409281,2382456705116159682,2040448535296619314,3553970264181051681,219866599987]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 11 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 11) (nx := s9_x_5) (decHints s9_P 26 [12756077266953338992,4265218577370133415,3]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 526929196703811408
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,9,10],[0,1,2,3,5,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,512,1024]
def s10_QM : List Nat := [1,2,4,8,32,128,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 12 12 2047 4 11 2048 8594130945 17592186044415 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,3,20,12,13,14,15,16,17,18,19,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s10_d_3 : List (List Nat) := [[w0,w8,w3,w56],[w57,w0,w8,w3],[w0,w8,w58,w15],[w0,w8,w59,w15],[w8,w3,w42,w15],[w60,w8,w3,w15],[w61,w8,w3,w15],[w62,w8,w3,w15],[w31,w63,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [6923]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 9 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w34,w0,w8,w3,w15],[w0,w8,w3,w12,w15],[w13,w0,w8,w3,w15],[w36,w0,w8,w3,w15],[w17,w0,w8,w3,w15],[w0,w8,w3,w15,w38],[w64,w0,w8,w3,w15],[w21,w0,w8,w3,w15],[w0,w8,w20,w3,w15],[w0,w8,w3,w15,w65],[w31,w0,w8,w3,w15],[w63,w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 9) (nx := s10_x_3) (decHints s10_P 42 [5408824257271251728,10044452142471381339,1301542117948496656,32]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 12 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 12) (nx := s10_x_4) (decHints s10_P 24 [2164710204891062288,57345763954397185]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 6152010963225695584
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[5,6,10],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,1024]
def s11_QM : List Nat := [2,4,16,128,2048,8192]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 63 3 6 64 4161 262143 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2]]
def s11_d_5 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 19 [2306175069813871072,303960064]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 8935278002225314816
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[10,11,12,13,14],[2,3,4,8,9,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1024,2048,4096,8192,16384]
def s12_QM : List Nat := [4,8,16,256,512,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 5 6 64 17043521 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2016]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 5147692921644926832
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (18374966859414961920,3,[1,0,2],true) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (17361641481138401520,3,[1,0,3],true) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[1,0,2],true),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[1,0,3],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,3,1)]),(0,[(0,0,1)]),(1,[]),(2,[]),(0,[]),(0,[(3,0,1)]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[5,6,9,10,14],[1,2,7,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,512,1024,16384]
def s13_QM : List Nat := [2,4,128,2048,4096,8192,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 7 7 127 5 7 128 270549121 34359738367 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,6,2,8,3,0,1,5,7,10,11,9]]
def s13_d_3 : List (List Nat) := [[w26,w0,w8,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [5]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w18,w8,w3,w15],[w35,w0,w8,w3,w15],[w0,w8,w20,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 7 [24134438]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w8,w3,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 17 [13412444343732552416,4624]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 4933546058374937088
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (1080880403494997760,4,[4,1,0],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (18374966859414961920,7,[4,0,1,2],false) := mkSlice (w := 8) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (18446462603027742720,3,[1,0,3],true) := mkSlice (w := 16) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (17294086455919964160,3,[1,0,4],true) := mkSlice (w := 12) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (1085102592571150095,7,[1,3,0,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (6124988953138320640,3,[4,1,2],false) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SliceProp true s14_R s14_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_18 : SliceProp true s14_R s14_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_19 : SliceProp true s14_R s14_T (1085086035472220160,3,[1,0,3],true) := mkSlice (w := 16) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_20 : SliceProp true s14_R s14_T (17361376567555522560,3,[1,0,3],true) := mkSlice (w := 20) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(217020518514230019,4,[3,0,4],false),(280375465148160,4,[1,0,2],false),(868082074056920076,4,[0,3,4],false),(5787213827046133840,4,[1,3,4],false),(1229782938247303441,4,[3,2,4],false),(14699973487531969536,4,[0,2,4],false),(225176545447116,4,[0,2,3],false),(1080880403494997760,4,[4,1,0],false),(11574427654092267680,4,[1,3,4],false),(723401728380766730,4,[1,4,3],false),(18374966859414961920,7,[4,0,1,2],false),(18446462603027742720,3,[1,0,3],true),(17294086455919964160,3,[1,0,4],true),(1085102592571150095,7,[1,3,0,4],false),(12297829382473034410,6,[1,2,4,3],false),(6124988953138320640,3,[4,1,2],false),(14757395258967641292,6,[0,2,3,4],false),(281470681808895,5,[1,0,2,3],false),(17361641481138401520,6,[0,1,3,4],false),(1085086035472220160,3,[1,0,3],true),(17361376567555522560,3,[1,0,3],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_20
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(1,1,2),(0,3,0)]),(1,[(0,0,1)]),(1,[]),(0,[]),(2,[]),(0,[(2,1,2)]),(3,[]),(4,[(1,1,2),(0,3,0)]),(5,[(1,1,2)]),(6,[(0,1,2)]),(6,[(3,1,2)]),(7,[(0,0,1)]),(8,[(1,0,1)]),(9,[(1,0,2)]),(8,[(3,0,1)]),(8,[(3,0,1),(3,0,2)]),(10,[(1,0,3)]),(11,[]),(9,[(0,0,1)]),(12,[]),(6,[(0,0,2),(0,1,2)]),(6,[]),(3,[(3,0,1)]),(3,[(0,0,1)]),(5,[(2,1,2)]),(13,[]),(14,[(1,1,2)]),(15,[]),(10,[(1,0,3),(0,1,2)]),(10,[(3,0,3),(0,1,2)]),(16,[(1,1,3)]),(8,[(1,0,2)]),(14,[(2,1,2),(3,4,3)]),(10,[(3,0,3)]),(16,[(1,0,1),(0,4,2)]),(0,[(0,0,1)]),(3,[(3,0,2)]),(9,[]),(4,[(2,1,2)]),(1,[(3,0,1)]),(0,[(2,0,1)]),(14,[(3,0,3)]),(14,[(0,0,3)]),(3,[(0,0,1),(3,3,2)]),(4,[(1,1,2)]),(10,[(0,1,2),(1,0,1)]),(3,[(0,0,2),(3,3,1)]),(13,[(0,0,2),(2,2,3)]),(7,[]),(8,[]),(1,[(0,0,2)]),(13,[(0,0,2),(2,1,2)]),(13,[(0,0,2),(0,1,2)]),(7,[(2,1,2)]),(13,[(3,0,1),(2,4,2)]),(9,[(2,0,2)]),(2,[(1,1,2)]),(7,[(1,1,2)]),(1,[(3,0,1),(3,3,2)]),(10,[(3,1,2),(3,0,1)]),(10,[(3,1,2),(1,0,2)]),(10,[(3,0,3),(3,1,2)]),(17,[]),(10,[(1,0,3),(3,1,2)]),(18,[(0,1,2),(3,4,3)]),(10,[]),(18,[(0,1,3),(3,4,2)]),(19,[]),(18,[(3,2,3)]),(10,[(3,0,1),(3,4,2)]),(18,[(3,1,2)]),(4,[(2,0,1)]),(3,[(0,0,2)]),(8,[(3,0,2)]),(13,[(3,2,3),(0,0,3)]),(13,[(0,1,3),(0,0,3)]),(13,[(2,1,3),(3,0,1)]),(18,[(0,1,2)]),(14,[(1,1,2),(3,4,3)]),(18,[(0,2,3)]),(1,[(3,0,2),(3,3,1)]),(10,[(0,1,2),(1,4,0)]),(20,[]),(6,[(3,0,2)]),(5,[]),(10,[(0,1,2)]),(16,[(3,1,2),(3,0,2)]),(14,[(1,0,2)]),(18,[]),(10,[(0,1,2),(1,1,3)]),(4,[]),(6,[(0,0,2)]),(10,[(3,0,3),(2,1,2)]),(14,[(1,0,3)]),(14,[(0,0,2)]),(16,[(3,1,2)]),(16,[]),(14,[(0,2,3),(1,4,0)]),(10,[(3,0,3),(1,1,2)]),(10,[(1,1,2),(2,4,0)]),(10,[(2,1,2),(1,4,3)]),(10,[(2,1,2),(1,4,0)]),(14,[(3,2,3)]),(10,[(1,0,1),(3,4,2)]),(14,[(0,2,3)]),(10,[(3,1,2),(1,4,0)]),(10,[(3,1,2),(1,0,1)]),(10,[(1,1,3),(0,4,2)]),(18,[(3,1,3)]),(4,[(0,0,1)]),(10,[(1,1,3)]),(13,[(3,0,1),(0,1,2)]),(18,[(0,1,3)]),(10,[(1,1,3),(2,4,0)]),(18,[(2,1,3)]),(13,[(3,0,3),(0,1,2)]),(14,[(1,2,3)]),(13,[(0,1,2),(0,1,3)]),(13,[(2,2,3),(3,4,1)]),(13,[(0,1,3),(3,4,2)]),(10,[(2,1,3),(3,4,2)]),(10,[(1,0,1),(0,4,2)]),(14,[(0,0,2),(3,4,3)]),(13,[(0,0,3)]),(10,[(1,0,1)]),(13,[(0,1,3)]),(10,[(1,0,2),(1,0,3)]),(1,[(3,0,2)]),(2,[(2,1,2)]),(10,[(3,0,1)]),(7,[(2,0,1)]),(13,[(2,2,3)]),(13,[(0,2,3)]),(13,[(3,0,3)]),(10,[(1,0,3),(0,4,2)]),(13,[(3,0,3),(0,1,3)]),(13,[(0,1,2),(0,4,3)]),(13,[(0,1,2)]),(13,[(2,1,3),(3,4,2)]),(14,[]),(10,[(3,1,2)]),(10,[(2,1,2)]),(14,[(3,0,2)]),(10,[(1,1,2)]),(14,[(2,0,2)]),(13,[(2,1,3)]),(10,[(2,1,3),(3,1,2)]),(10,[(2,1,3)]),(10,[(2,1,3),(1,4,0)]),(10,[(1,0,2)]),(10,[(3,0,2)]),(13,[(3,0,3),(2,1,2)]),(10,[(2,2,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[9,11,12,13,14,16,17,18,20,21,22,26,30],[0,1,2,3,4,5,6,7,8,10,15,19,23,24,25,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [512,2048,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,67108864,1073741824]
def s14_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,32768,524288,8388608,16777216,33554432,134217728,268435456,536870912,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 154 154 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[7,22,3,4,63,31,27,18,26,5,66,49,38,50,17,11],[89,2,34,83,20,10,39,140,91,9,85,97,37,51,80,33],[71,86,28,23,30,25,40,45,62,126,109,125,0,96,141,146],[130,12,150,68,78,15,151,41,93,132,24,46,8,67,82,113],[142,105,99,103,29,122,127,115,124,19,138,35,47,77,111,52],[73,106,155,119,144,157,167,64,158,164,60,193,74,84,133,134],[156,165,166,194,207,120,154,42,177,181,70,72,210,159,160,161],[162,163,168,169,171,174,176,212,221,230,233,236,248,254,255,148],[6,32,170,173,175,48,178,192,197,203,208,213,215,216,222,225],[231,234,239,242,263,265,79,128,179,53,54,182,69,198,200,204],[214,217,218,219,220,223,224,227,228,229,232,235,240,241,264,277],[278,279,319,323,110,428,436,437,13,43,172,183,184,185,186,189],[191,195,196,199,201,202,205,206,209,211,226,238,243,245,249,251],[253,256,257,262,266,267,268,276,88,317,322,324,325,326,357,394],[410,143,36,180,187,188,244,76,250,252,258,261,280,281,304,309],[320,321,332,333,336,344,348,351,353,355,359,114,364,371,377,398],[401,520,135,594,153,16,190,75,237,247,269]]
def s14_d_3_0 : List (List Nat) := [[w66,w67,w68,w69],[w70,w4,w71,w3],[w72,w73,w74,w15],[w73,w4,w75,w76],[w77,w0,w78,w69],[w79,w80,w69,w76],[w81,w0,w8,w76],[w82,w73,w83,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_0 : LevelN true s14_T 3 s14_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [16834333]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_d_3_1 : List (List Nat) := [[w82,w77,w83,w69],[w77,w79,w69,w76],[w77,w0,w84,w76],[w77,w85,w86,w69],[w79,w8,w87,w76],[w79,w88,w69,w76],[w89,w79,w87,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_1 : LevelN true s14_T 3 s14_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_d_3 : List (List Nat) := (s14_d_3_0 ++ s14_d_3_1)
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := (LevelN_append s14_l_3_0 s14_l_3_1)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 15 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w66,w67,w8,w69,w90],[w67,w0,w68,w69,w90],[w91,w67,w0,w69,w90],[w92,w0,w93,w3,w94],[w92,w4,w0,w95,w3],[w0,w96,w97,w15,w94],[w0,w8,w98,w15,w76],[w0,w8,w99,w15,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 2 [11729711]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w4,w71,w3,w100,w69],[w101,w4,w71,w3,w15],[w92,w4,w71,w3,w12],[w102,w4,w3,w69,w103],[w70,w102,w4,w3,w69],[w92,w13,w4,w71,w3],[w4,w8,w104,w69,w76],[w105,w4,w20,w104,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 3 [112322335]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w4,w8,w104,w97,w69],[w106,w107,w102,w4,w69],[w73,w74,w0,w15,w76],[w73,w4,w15,w76,w108],[w72,w73,w4,w15,w76],[w72,w74,w8,w15,w69],[w4,w8,w75,w69,w76],[w66,w4,w68,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 17 [15717374636588213938,1126445620854599569,45809]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w109,w4,w0,w69,w90],[w4,w110,w15,w111,w69],[w112,w113,w0,w69],[w0,w86,w78,w15,w69],[w5,w77,w0,w69,w76],[w114,w0,w8,w3,w15],[w0,w115,w80,w8,w76],[w116,w117,w0,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 5 [259287071977743]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w116,w0,w80,w8,w76],[w0,w80,w8,w118,w69],[w89,w0,w80,w69,w76],[w119,w80,w8,w97,w69],[w0,w8,w120,w15,w76],[w11,w8,w97,w69,w121],[w11,w79,w15,w69,w76],[w92,w0,w122,w71,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 4 [45940154943]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w70,w0,w8,w71,w3],[w17,w123,w97,w69],[w124,w0,w8,w69,w90],[w124,w0,w96,w69,w90],[w125,w0,w3,w15,w69],[w126,w0,w8,w97,w69],[w92,w77,w0,w8,w90],[w92,w102,w0,w127,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 3 [4547737375]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_6 : List (List Nat) := [[w128,w92,w0,w8,w129],[w63,w113,w130,w69],[w131,w113,w130,w69],[w132,w0,w8,w133,w69],[w0,w8,w134,w15,w76],[w73,w0,w86,w15,w108],[w73,w0,w8,w75,w76],[w135,w0,w8,w15,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_6 : LevelN true s14_T 4 s14_d_4_6 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 21 [1008101852965587746,18076744440699776480,4544407035352633172,467]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_7 : List (List Nat) := [[w73,w83,w0,w86,w15],[w82,w73,w0,w15,w76],[w77,w73,w0,w76],[w136,w0,w8,w137,w76],[w17,w138,w8,w137,w76],[w139,w138,w8,w15,w69],[w77,w0,w86,w69,w108],[w140,w0,w86,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_7 : LevelN true s14_T 4 s14_d_4_7 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 19 [4521249261199770617,12461758633640701171,119345401]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_8 : List (List Nat) := [[w0,w86,w75,w69],[w141,w0,w86,w15,w69],[w141,w0,w8,w137,w76],[w83,w17,w86,w15,w69],[w83,w17,w8,w137,w76],[w82,w83,w8,w15,w69],[w82,w83,w86,w15,w69],[w83,w0,w86,w142,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_8 : LevelN true s14_T 4 s14_d_4_8 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 9 [2108794930749104399,4453695]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_9 : List (List Nat) := [[w77,w83,w0,w86,w69],[w77,w0,w8,w137,w76],[w92,w77,w0,w8,w76],[w143,w77,w0,w8,w76],[w77,w89,w0,w69,w76],[w92,w102,w0,w86,w76],[w128,w102,w0,w86,w69],[w144,w86,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_9 : LevelN true s14_T 4 s14_d_4_9 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 8 [7201518290275138847,35]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_10 : List (List Nat) := [[w79,w86,w15,w69,w76],[w144,w86,w15,w69],[w82,w77,w0,w69,w76],[w145,w0,w86,w15,w69],[w17,w0,w86,w137,w76],[w77,w0,w86,w137,w76],[w92,w77,w0,w86,w76],[w77,w0,w86,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_10 : LevelN true s14_T 4 s14_d_4_10 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 16 [2152986560856823359,16997138408774015261,155]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_11 : List (List Nat) := [[w128,w77,w0,w86,w69],[w146,w77,w0,w86,w76],[w143,w77,w0,w86,w76],[w147,w77,w0,w86,w69],[w0,w86,w15,w84,w76],[w79,w8,w15,w148,w76],[w79,w144,w15,w69,w76],[w89,w0,w88,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_11 : LevelN true s14_T 4 s14_d_4_11 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 13 [11393996431753617227,76475409127928569]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_12 : List (List Nat) := [[w89,w88,w144,w69,w76],[w149,w89,w144,w15,w76],[w89,w79,w15,w148,w76],[w89,w17,w0,w137,w76],[w89,w17,w0,w97,w69],[w150,w0,w151,w137,w152],[w153,w150,w0,w15,w69],[w77,w154,w151,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_12 : LevelN true s14_T 4 s14_d_4_12 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 6 [18005660763051588383,115]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_13 : List (List Nat) := [[w77,w0,w155,w151,w69],[w153,w0,w8,w97,w69],[w77,w85,w151,w15,w69],[w0,w151,w156,w157,w152],[w153,w0,w151,w97,w69],[w153,w0,w97,w69],[w158,w110,w97,w15,w69],[w158,w155,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_13 : LevelN true s14_T 4 s14_d_4_13 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 7 [3024459059083457]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_14 : List (List Nat) := [[w0,w159,w97,w69],[w92,w0,w123,w97,w69],[w160,w8,w15,w111,w69],[w161,w0,w8,w97,w69],[w0,w8,w97,w15,w162],[w0,w123,w97,w15,w162],[w163,w0,w123,w97,w15],[w0,w164,w8,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_14 : LevelN true s14_T 4 s14_d_4_14 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 5 [72763829227]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_15 : List (List Nat) := [[w77,w0,w8,w97,w165],[w166,w0,w8,w97,w69],[w92,w167,w0,w133,w69],[w168,w169,w8,w15,w69],[w92,w170,w127,w15,w69],[w92,w77,w0,w127,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_15 : LevelN true s14_T 4 s14_d_4_15 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 0 []) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := ((((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ s14_d_4_3)) ++ ((s14_d_4_4 ++ s14_d_4_5) ++ (s14_d_4_6 ++ s14_d_4_7))) ++ (((s14_d_4_8 ++ s14_d_4_9) ++ (s14_d_4_10 ++ s14_d_4_11)) ++ ((s14_d_4_12 ++ s14_d_4_13) ++ (s14_d_4_14 ++ s14_d_4_15))))
set_option maxRecDepth 16384 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 s14_l_4_3)) (LevelN_append (LevelN_append s14_l_4_4 s14_l_4_5) (LevelN_append s14_l_4_6 s14_l_4_7))) (LevelN_append (LevelN_append (LevelN_append s14_l_4_8 s14_l_4_9) (LevelN_append s14_l_4_10 s14_l_4_11)) (LevelN_append (LevelN_append s14_l_4_12 s14_l_4_13) (LevelN_append s14_l_4_14 s14_l_4_15))))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 126 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w0,w171,w3,w15,w69],[w92,w67,w0,w8,w3,w94],[w67,w0,w8,w3,w98,w69],[w67,w172,w0,w8,w3,w69],[w92,w67,w173,w0,w8,w3],[w67,w4,w8,w3,w104,w69],[w174,w4,w0,w3,w15,w69],[w67,w4,w0,w175,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 15 [612489784315849835,24862]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w63,w176,w67,w0,w8,w69],[w177,w63,w67,w0,w8,w69],[w63,w67,w0,w178,w69],[w63,w73,w67,w0,w69],[w67,w0,w8,w69,w90],[w92,w67,w0,w8,w69,w157],[w67,w0,w8,w133,w69],[w179,w92,w67,w0,w8,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 37 [7740331197112298755,230218714877178675,2163187362538371887,128961443720]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w107,w92,w67,w0,w8,w69],[w128,w92,w67,w0,w8,w69],[w0,w93,w3,w15,w69,w94],[w4,w0,w71,w3,w15,w94],[w4,w0,w95,w3,w15,w69],[w92,w102,w4,w0,w3,w94],[w180,w0,w3,w15,w69],[w73,w0,w15,w94,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 30 [14234870629680713968,2098574019949470200,8608269047950652177]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w0,w96,w15,w94,w157],[w0,w96,w3,w137,w15,w94],[w0,w96,w3,w98,w15,w69],[w0,w8,w15,w94,w76],[w0,w8,w98,w15,w69,w157],[w0,w8,w97,w15,w69,w94],[w0,w8,w98,w15,w94,w157],[w181,w0,w8,w15,w94,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 30 [2483259618977871633,13166001381610616695,1139832694]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w0,w8,w97,w15,w94],[w0,w8,w133,w15,w69,w94],[w179,w0,w8,w98,w15,w69],[w4,w71,w3,w12,w15,w69],[w102,w4,w3,w100,w69],[w101,w102,w4,w3,w15,w69],[w92,w102,w4,w3,w12,w69],[w4,w175,w3,w12,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 35 [8626368834044051200,14465597058473481203,12649639745515618808,3419065750914648263,3975228246746103]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w73,w4,w3,w100,w15,w69],[w101,w73,w4,w3,w15,w69],[w4,w8,w3,w15,w69,w103],[w70,w4,w8,w3,w15,w69],[w4,w8,w3,w100,w137,w69],[w101,w4,w182,w3,w15,w69],[w4,w8,w3,w183,w15,w69],[w184,w4,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 11 [3388223085144555551,29360631]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w73,w4,w3,w185,w15,w69],[w102,w4,w3,w15,w69,w186],[w73,w4,w3,w15,w69,w186],[w4,w8,w3,w187,w15,w69],[w13,w4,w71,w3,w15,w69],[w92,w13,w102,w4,w3,w69],[w13,w4,w175,w3,w15,w69],[w188,w4,w3,w15,w69,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 14 [17517685111007812635,739199022001]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w179,w4,w8,w15,w69,w121],[w4,w189,w3,w15,w69],[w4,w8,w15,w69,w190,w157],[w179,w4,w8,w15,w69,w190],[w113,w21,w4,w3,w69],[w4,w19,w15,w69,w191,w157],[w113,w4,w3,w69,w191],[w192,w4,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 45 [7719704907288589649,7740296661354572578,2098233133748874189,7740374646512538337,4676038941]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w4,w8,w15,w69,w191,w76],[w4,w8,w20,w104,w69],[w4,w8,w15,w69,w90,w191],[w4,w8,w104,w15,w69,w157],[w4,w8,w97,w15,w69,w191],[w4,w8,w133,w15,w69,w191],[w179,w4,w8,w104,w15,w69],[w92,w4,w8,w3,w104,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 29 [1004902714024367794,1978188572971777808,13021964444082590283,1186577]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w4,w193,w3,w104,w15,w69],[w105,w4,w3,w104,w15,w69],[w179,w4,w8,w194,w15,w69],[w92,w4,w8,w3,w194,w69],[w195,w4,w8,w15,w69,w76],[w195,w4,w8,w133,w15,w69],[w196,w4,w0,w15,w157],[w92,w4,w0,w93,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 27 [2900291707337687797,16082656764207721250,7767796822536797216,1711979]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w92,w4,w0,w71,w3],[w106,w92,w102,w4,w3,w69],[w197,w92,w102,w4,w3,w69],[w107,w92,w102,w4,w0,w69],[w128,w92,w102,w4,w0,w69],[w63,w113,w4,w0,w69],[w198,w113,w4,w3,w69],[w131,w113,w4,w0,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 84 [1284072448633933419,17775724295375282673,17468246256841288595,12476864062356190096,7715212753028461163,7724600573167350635,2191861920438139755,17374659897488993229,5425548284266244881,7039795]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_11 : List (List Nat) := [[w113,w4,w0,w69,w157],[w199,w4,w0,w15,w69],[w4,w0,w200,w3,w15,w69],[w73,w4,w0,w15,w76],[w74,w0,w8,w15,w69,w76],[w4,w8,w15,w69,w76,w108],[w72,w4,w8,w15,w69,w76],[w89,w4,w0,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_11 : LevelN true s14_T 5 s14_d_5_11 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 69 [2238590225474461291,3537215465605766337,12928520688602124651,7779954523152527846,17964720897557811051,5743207855007323127,12354248593883732890]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_12 : List (List Nat) := [[w201,w0,w8,w15,w69,w90],[w66,w4,w8,w15,w69,w90],[w4,w0,w68,w15,w69,w90],[w91,w4,w0,w15,w69,w90],[w92,w4,w0,w8,w97,w69],[w202,w0,w8,w97,w15,w69],[w4,w8,w97,w15,w111,w69],[w4,w0,w110,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_12 : LevelN true s14_T 5 s14_d_5_12 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 24 [15201653202856489712,13645675983965190991,10092845350149368586,107]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_13 : List (List Nat) := [[w147,w4,w0,w97,w15,w69],[w203,w0,w8,w133,w15,w69],[w4,w204,w8,w133,w15,w69],[w169,w4,w8,w133,w15,w69],[w205,w4,w0,w133,w15,w69],[w92,w4,w0,w8,w133,w69],[w0,w206,w3,w15,w207,w69],[w106,w107,w4,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_13 : LevelN true s14_T 5 s14_d_5_13 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 20 [4751491892081589547,2483493258933616223,37874]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_14 : List (List Nat) := [[w0,w8,w208,w97,w69],[w209,w0,w8,w15,w90],[w0,w86,w37,w15,w69,w76],[w0,w8,w210,w15,w69,w76],[w0,w8,w211,w15,w69,w90],[w0,w8,w212,w97,w15,w69],[w0,w8,w213,w133,w15,w69],[w0,w8,w15,w69,w214]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_14 : LevelN true s14_T 5 s14_d_5_14 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 34 [5437940282684058411,17632349183284038400,8072609387217777421,7]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_15 : List (List Nat) := [[w0,w8,w215,w15,w69],[w0,w8,w216,w15,w69],[w0,w8,w217,w15,w69],[w0,w8,w15,w69,w218],[w0,w19,w219,w15,w69],[w220,w0,w19,w15,w69],[w5,w113,w0,w20,w69],[w63,w5,w113,w0,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_15 : LevelN true s14_T 5 s14_d_5_15 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 57 [12321931365988125515,11024980436471775403,17004795233700968343,5418863012962283861,220196109450400700]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_16 : List (List Nat) := [[w5,w221,w113,w0,w69],[w131,w5,w113,w0,w69],[w222,w0,w178,w15,w69],[w0,w8,w78,w15,w69,w76],[w0,w8,w78,w15,w69],[w5,w0,w86,w15,w69,w76],[w0,w8,w223,w15,w69,w90],[w0,w8,w223,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_16 : LevelN true s14_T 5 s14_d_5_16 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 56 [17631908357695726507,16479531177624685450,15124415968661162800,18307020210411189430,8682942184688630242,5425619614371872303,9]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_17 : List (List Nat) := [[w5,w0,w68,w15,w69,w90],[w0,w8,w15,w224,w69],[w0,w8,w216,w97,w15,w69],[w5,w0,w110,w97,w15,w69],[w0,w8,w217,w133,w15,w69],[w5,w0,w225,w133,w15,w69],[w92,w226,w0,w8,w15,w69],[w92,w227,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_17 : LevelN true s14_T 5 s14_d_5_17 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 30 [12365477936469434123,11225443830968920987,5440536398844801247,79376607]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_18 : List (List Nat) := [[w0,w115,w8,w3,w15,w228],[w0,w115,w80,w8,w20,w69],[w0,w80,w8,w20,w69,w228],[w92,w0,w80,w8,w3,w228],[w116,w117,w0,w8,w3,w15],[w116,w0,w80,w8,w20,w69],[w117,w0,w80,w8,w20,w69],[w92,w117,w0,w80,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_18 : LevelN true s14_T 5 s14_d_5_18 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 20 [3115700255605239951,17334158991153699059,184429534482960168]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_19 : List (List Nat) := [[w0,w80,w8,w69,w76],[w92,w0,w80,w8,w69,w157],[w0,w80,w8,w97,w69],[w179,w92,w0,w80,w8,w69],[w107,w92,w0,w80,w8,w69],[w128,w92,w0,w80,w8,w69],[w0,w8,w15,w229,w76],[w0,w8,w120,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_19 : LevelN true s14_T 5 s14_d_5_19 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 42 [4228654871661310387,8071733723168523107,16346995912532570935,8145535301489]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_20 : List (List Nat) := [[w0,w8,w97,w15,w69,w229],[w0,w8,w133,w15,w69,w229],[w179,w0,w8,w120,w15,w69],[w188,w11,w3,w15,w69,w121],[w11,w8,w15,w69,w121,w157],[w179,w11,w8,w15,w69,w121],[w11,w17,w8,w97,w69],[w11,w8,w194,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_20 : LevelN true s14_T 5 s14_d_5_20 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 20 [12141189423461303,1564616624880048]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_21 : List (List Nat) := [[w179,w11,w8,w194,w15,w69],[w92,w11,w8,w3,w194,w69],[w195,w11,w8,w15,w69,w76],[w195,w11,w8,w15,w69,w90],[w195,w11,w8,w97,w15,w69],[w195,w11,w8,w133,w15,w69],[w0,w230,w8,w15,w69,w76],[w72,w11,w8,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_21 : LevelN true s14_T 5 s14_d_5_21 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 11 [485125802135586]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_22 : List (List Nat) := [[w89,w11,w0,w15,w69,w76],[w0,w231,w8,w15,w69,w90],[w11,w232,w8,w15,w69,w90],[w92,w11,w0,w8,w97,w69],[w0,w233,w8,w97,w15,w69],[w119,w11,w8,w97,w15,w69],[w0,w234,w8,w133,w15,w69],[w11,w204,w8,w133,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_22 : LevelN true s14_T 5 s14_d_5_22 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 17 [3100493836803750991,3611565845180430]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_23 : List (List Nat) := [[w92,w11,w0,w8,w133,w69],[w106,w107,w11,w8,w15,w69],[w73,w235,w0,w3,w15,w69],[w92,w235,w0,w8,w3,w69],[w0,w8,w3,w236,w15,w69],[w0,w122,w71,w3,w15,w69],[w92,w102,w0,w122,w3,w69],[w0,w122,w175,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_23 : LevelN true s14_T 5 s14_d_5_23 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 6 [791686964]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_24 : List (List Nat) := [[w0,w8,w3,w15,w237,w69],[w0,w238,w8,w3,w15,w69],[w0,w239,w19,w3,w15,w69],[w0,w240,w178,w3,w15,w69],[w241,w0,w8,w3,w15,w69],[w0,w8,w71,w3,w100,w69],[w101,w0,w8,w71,w3,w15],[w92,w0,w8,w71,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_24 : LevelN true s14_T 5 s14_d_5_24 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 16 [9435133545321389952,3450305433735264303,16]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_25 : List (List Nat) := [[w242,w102,w0,w3,w15,w69],[w102,w0,w178,w3,w100,w69],[w102,w0,w8,w3,w69,w103],[w70,w102,w0,w8,w3,w69],[w243,w0,w8,w3,w15,w69],[w244,w0,w8,w3,w15,w69],[w0,w8,w245,w3,w15,w69],[w113,w0,w8,w3,w100,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_25 : LevelN true s14_T 5 s14_d_5_25 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 16 [4067586295078255034,2727036330232]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_26 : List (List Nat) := [[w244,w113,w0,w8,w3,w69],[w101,w113,w0,w8,w3,w69],[w0,w8,w3,w246,w15,w69],[w0,w8,w3,w100,w247,w69],[w248,w0,w8,w3,w15,w69],[w0,w8,w3,w100,w249,w69],[w0,w250,w8,w3,w15,w69],[w251,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_26 : LevelN true s14_T 5 s14_d_5_26 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 12 [9276920108622066,32896]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_27 : List (List Nat) := [[w101,w252,w0,w8,w3,w69],[w73,w253,w0,w3,w15,w69],[w92,w253,w0,w8,w3,w69],[w0,w8,w3,w254,w15,w69],[w0,w8,w3,w15,w255,w69],[w0,w8,w256,w3,w15,w69],[w92,w13,w0,w8,w71,w3],[w257,w0,w15,w69,w258,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_27 : LevelN true s14_T 5 s14_d_5_27 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 12 [4846872611936752883,7057912]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_28 : List (List Nat) := [[w179,w188,w17,w0,w15,w69],[w0,w259,w15,w69,w157],[w188,w260,w3,w15,w69,w121],[w188,w261,w3,w15,w69,w121],[w188,w0,w3,w137,w15,w121],[w188,w0,w3,w104,w15,w69],[w0,w8,w97,w69,w121],[w262,w0,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_28 : LevelN true s14_T 5 s14_d_5_28 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 29 [14683625358620047155,8223012168741619930,94071]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_29 : List (List Nat) := [[w179,w262,w0,w8,w15,w69],[w17,w0,w8,w97,w69,w258],[w17,w8,w97,w111,w69],[w17,w0,w8,w97,w263,w69],[w147,w17,w0,w8,w97,w69],[w126,w0,w8,w3,w69,w190],[w0,w264,w8,w15,w69,w157],[w179,w0,w264,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_29 : LevelN true s14_T 5 s14_d_5_29 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 23 [13154780388363610882,12694287269573427890,65221200898]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_30 : List (List Nat) := [[w179,w21,w265,w8,w15,w69],[w265,w8,w3,w104,w15,w69],[w0,w96,w3,w247,w15,w69],[w0,w8,w97,w15,w191,w258],[w73,w0,w96,w15,w157],[w63,w124,w0,w8,w69],[w124,w0,w8,w15,w69,w157],[w92,w124,w0,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_30 : LevelN true s14_T 5 s14_d_5_30 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 30 [7740442225125950093,12480437385176526216,321395713715]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_31 : List (List Nat) := [[w0,w96,w8,w15,w69,w90],[w0,w96,w8,w97,w15,w69],[w63,w124,w0,w96,w69],[w124,w0,w96,w15,w69,w157],[w92,w124,w0,w96,w3,w69],[w0,w96,w15,w69,w76],[w0,w96,w15,w69,w90],[w0,w96,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_31 : LevelN true s14_T 5 s14_d_5_31 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 48 [15344798791732006779,12473518185149328301,8554437320650486641,13220119304035330935,4292469847730]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_32 : List (List Nat) := [[w0,w96,w133,w15,w69],[w0,w96,w3,w15,w266,w69],[w267,w0,w15,w69,w76],[w267,w0,w15,w69,w90],[w267,w0,w97,w15,w69],[w267,w0,w133,w15,w69],[w0,w8,w104,w69,w76],[w0,w193,w8,w20,w104,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_32 : LevelN true s14_T 5 s14_d_5_32 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 60 [1961202702676649779,13199570533603834823,8264862788245474164,17430258157626713931,8248104635263490931,16834418]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_33 : List (List Nat) := [[w0,w8,w20,w104,w268,w69],[w269,w0,w8,w20,w104,w69],[w105,w0,w8,w20,w104,w69],[w0,w8,w104,w97,w69],[w0,w8,w187,w133,w15,w69],[w0,w193,w3,w15,w268,w69],[w269,w105,w0,w3,w15,w69],[w126,w0,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_33 : LevelN true s14_T 5 s14_d_5_33 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 23 [5729688900705657266,7743695596566872759,36761432687]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_34 : List (List Nat) := [[w92,w126,w0,w8,w3,w69],[w0,w270,w3,w247,w15,w69],[w0,w270,w8,w15,w69,w90],[w0,w270,w8,w97,w15,w69],[w0,w8,w183,w133,w15,w69],[w271,w0,w8,w15,w69],[w150,w0,w8,w15,w272,w157],[w0,w151,w15,w272,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_34 : LevelN true s14_T 5 s14_d_5_34 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 25 [3458847628030358580,8610514251853970112]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_35 : List (List Nat) := [[w196,w150,w0,w8,w15,w157],[w196,w0,w151,w15,w157],[w273,w0,w110,w15,w69],[w0,w110,w8,w97,w15,w69],[w274,w0,w151,w15,w69],[w0,w19,w151,w97,w15,w69],[w158,w19,w15,w69,w157],[w150,w0,w8,w275,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_35 : LevelN true s14_T 5 s14_d_5_35 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 61 [13740782547157240881,6644946027808877246,3978707413564043787,5907925751453103363,653284453582498581,0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_36 : List (List Nat) := [[w0,w8,w275,w97,w15,w69],[w102,w150,w0,w151,w15,w69],[w102,w0,w151,w97,w15,w69],[w92,w102,w0,w276,w3,w69],[w106,w107,w102,w0,w8,w69],[w92,w102,w0,w277,w3,w69],[w92,w77,w0,w8,w3,w69],[w92,w102,w0,w127,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_36 : LevelN true s14_T 5 s14_d_5_36 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 18 [4125054634028260480,741618795]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_37 : List (List Nat) := [[w128,w92,w77,w0,w8,w69],[w128,w92,w102,w0,w127,w69],[w128,w92,w102,w0,w8,w90],[w63,w113,w0,w278,w8,w69],[w63,w113,w0,w279,w69],[w63,w113,w0,w280,w69],[w131,w113,w0,w281,w8,w69],[w131,w113,w0,w279,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_37 : LevelN true s14_T 5 s14_d_5_37 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 42 [14035907266536207539,4219637071289726706,17631908162383858507,5417899698052549604,13001693189669958451,1204]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_38 : List (List Nat) := [[w131,w113,w0,w127,w69],[w113,w150,w0,w8,w69,w157],[w113,w0,w151,w69,w157],[w63,w130,w178,w15,w69],[w150,w0,w8,w142,w69,w157],[w199,w150,w0,w8,w15,w69],[w199,w0,w151,w15,w69],[w0,w151,w142,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_38 : LevelN true s14_T 5 s14_d_5_38 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 75 [3183001822691344179,17060528384325521907,13021236470972879120,5723246418118235314,1160005868692223166,1381545993962597520,12759042663702764305,203193]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_39 : List (List Nat) := [[w179,w132,w0,w8,w15,w69],[w265,w0,w8,w15,w69,w76],[w265,w0,w8,w133,w15,w69],[w138,w0,w8,w15,w258,w76],[w83,w0,w8,w15,w258,w76],[w0,w86,w15,w258,w76],[w0,w151,w3,w247,w15,w69],[w150,w0,w151,w15,w69,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_39 : LevelN true s14_T 5 s14_d_5_39 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 18 [3688935794718505871,358487078711]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_40 : List (List Nat) := [[w0,w151,w247,w15,w69,w157],[w0,w151,w97,w15,w69,w258],[w0,w8,w282,w133,w15,w69],[w0,w8,w283,w15,w69],[w284,w0,w151,w97,w15,w69],[w73,w138,w0,w8,w15,w76],[w73,w0,w8,w15,w76,w108],[w72,w73,w0,w8,w15,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_40 : LevelN true s14_T 5 s14_d_5_40 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 29 [8575024127823804119,17958437237336019728,11266669736692]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_41 : List (List Nat) := [[w73,w83,w0,w8,w15,w76],[w73,w0,w86,w15,w76],[w150,w0,w8,w285,w15,w69],[w73,w150,w0,w151,w15,w69],[w286,w0,w8,w15,w69,w76],[w136,w0,w8,w15,w69,w76],[w17,w138,w8,w15,w69,w76],[w21,w138,w8,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_41 : LevelN true s14_T 5 s14_d_5_41 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 44 [17524609610840883001,14122922513440255976,5776763724495580051,8030956100080824771,5]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_42 : List (List Nat) := [[w138,w8,w15,w69,w108],[w138,w0,w86,w15,w69,w76],[w89,w138,w0,w15,w69,w76],[w138,w0,w8,w137,w15,w76],[w92,w138,w0,w8,w15,w76],[w0,w86,w8,w15,w69,w108],[w0,w86,w15,w69,w108],[w0,w287,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_42 : LevelN true s14_T 5 s14_d_5_42 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 50 [8574977348818902301,2114141366907292919,2097851665523125518,7420014029346405583,8770605442736814519,489259]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_43 : List (List Nat) := [[w288,w0,w15,w69,w76],[w0,w8,w75,w69,w76],[w0,w289,w15,w69,w76],[w0,w290,w15,w69,w76],[w141,w0,w8,w15,w69,w76],[w83,w17,w8,w15,w69,w76],[w83,w0,w86,w8,w15,w69],[w83,w0,w86,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_43 : LevelN true s14_T 5 s14_d_5_43 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 74 [8408985401359301017,18397053846596334583,10912230261424322320,16210556227685939577,8000486441022338867,17983633486202836728,486390082982]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_44 : List (List Nat) := [[w83,w0,w86,w15,w69],[w291,w83,w0,w8,w15,w69],[w89,w83,w0,w15,w69,w76],[w83,w0,w8,w137,w15,w76],[w92,w83,w0,w8,w15,w76],[w82,w0,w8,w15,w69,w76],[w77,w0,w8,w15,w69,w76],[w77,w0,w8,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_44 : LevelN true s14_T 5 s14_d_5_44 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 55 [1114507858539327351,17608924876247119614,13244238570513551352,9119691360761255667,15491379190113697970,12467920791863008092,3739100138564694957]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_45 : List (List Nat) := [[w102,w0,w86,w15,w69,w76],[w89,w0,w86,w15,w69,w76],[w89,w0,w86,w15,w69],[w0,w86,w8,w137,w15,w76],[w92,w0,w86,w8,w15,w76],[w0,w86,w8,w97,w15,w69],[w128,w0,w86,w8,w15,w69],[w0,w86,w292,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_45 : LevelN true s14_T 5 s14_d_5_45 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 70 [18392690936927992185,16211051548093674341,3707434373951885439,12829607084099581107,17561664369012098803,13097509772991634390,1147282043763813264,2430]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_46 : List (List Nat) := [[w82,w0,w86,w15,w69,w76],[w17,w0,w86,w15,w69,w76],[w21,w0,w86,w15,w69,w76],[w0,w86,w142,w69,w76],[w77,w0,w86,w15,w69,w76],[w77,w0,w86,w69,w76],[w0,w86,w137,w15,w76],[w92,w0,w86,w15,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_46 : LevelN true s14_T 5 s14_d_5_46 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 82 [14951545064477680375,1116346323065361405,12336267246433266110,5470637118398340763,17553771249167497055,17316121073640255257,4556586382063013669,11211413165554922302,13219989977158039391,8641026671332931454,7]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_47 : List (List Nat) := [[w0,w86,w97,w15,w69],[w128,w0,w86,w15,w69],[w293,w0,w8,w15,w69,w76],[w294,w0,w8,w15,w69,w76],[w144,w8,w15,w69,w76],[w79,w0,w8,w15,w69,w76],[w79,w8,w15,w69,w76],[w89,w0,w144,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_47 : LevelN true s14_T 5 s14_d_5_47 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 71 [11212187425583271835,8638172262715552383,9130914077088528363,9219987298187973047,2844468135086176656,11437664003232996431,10380439496577640875,552706052660860153]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_48 : List (List Nat) := [[w89,w144,w15,w69,w76],[w89,w79,w0,w15,w69,w76],[w89,w79,w15,w69,w76],[w89,w17,w0,w15,w69,w76],[w89,w21,w0,w15,w69,w76],[w89,w0,w137,w15,w76],[w92,w89,w0,w15,w76],[w89,w0,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_48 : LevelN true s14_T 5 s14_d_5_48 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 80 [15776250180520187129,10717087972385074155,11437195791240336633,13455276497262193438,13452902284767050430,8618581240853477786,13742587716883159980,12902438512178674366,8572581232048826]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_49 : List (List Nat) := [[w128,w89,w0,w15,w69],[w295,w0,w8,w15,w69,w90],[w296,w0,w8,w15,w69,w90],[w66,w0,w68,w8,w15,w69],[w109,w0,w68,w8,w69,w90],[w109,w0,w8,w69,w90],[w92,w77,w0,w151,w3,w69],[w0,w151,w3,w15,w156,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_49 : LevelN true s14_T 5 s14_d_5_49 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 20 [15199649724709434551,1203058766916571003,20499]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_50 : List (List Nat) := [[w297,w0,w8,w15,w298,w69],[w299,w297,w0,w8,w15,w69],[w297,w0,w8,w137,w157,w152],[w300,w297,w0,w15,w69,w157],[w297,w0,w8,w97,w69,w152],[w92,w297,w0,w8,w97,w69],[w297,w0,w8,w301,w15,w69],[w150,w0,w151,w15,w50,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_50 : LevelN true s14_T 5 s14_d_5_50 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 17 [7351847903694314879,2818091]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_51 : List (List Nat) := [[w150,w0,w8,w15,w298,w69],[w150,w0,w8,w15,w302,w69],[w77,w150,w0,w8,w15,w69],[w150,w0,w151,w15,w303,w69],[w77,w150,w0,w151,w15,w69],[w150,w0,w151,w15,w69,w304],[w150,w0,w151,w137,w15,w69],[w150,w0,w151,w15,w69,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_51 : LevelN true s14_T 5 s14_d_5_51 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 36 [15559984919191671776,12505561082829492912,12920548840146695431,931741560909826]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_52 : List (List Nat) := [[w92,w150,w0,w151,w15,w69],[w305,w150,w0,w151,w15,w69],[w299,w150,w0,w8,w15,w69],[w150,w0,w8,w137,w157,w152],[w150,w0,w306,w15,w69,w157],[w300,w150,w0,w15,w69,w157],[w150,w0,w8,w97,w69,w152],[w92,w150,w0,w8,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_52 : LevelN true s14_T 5 s14_d_5_52 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 14 [14714649776904761351,4066511]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_53 : List (List Nat) := [[w150,w0,w8,w301,w15,w69],[w0,w151,w8,w97,w303,w69],[w77,w273,w0,w151,w15,w69],[w77,w0,w151,w8,w97,w69],[w77,w273,w0,w15,w69],[w77,w0,w8,w69,w157,w152],[w92,w77,w0,w8,w69,w157],[w77,w0,w8,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_53 : LevelN true s14_T 5 s14_d_5_53 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 32 [3459884880182467584,12485302781671105715,13380199664934145003,9]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_54 : List (List Nat) := [[w77,w0,w8,w97,w69],[w0,w151,w15,w298,w69],[w0,w151,w15,w302,w69],[w154,w151,w15,w69],[w0,w155,w151,w15,w69],[w153,w0,w8,w15,w69,w157],[w0,w151,w8,w97,w69,w152],[w92,w0,w151,w8,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_54 : LevelN true s14_T 5 s14_d_5_54 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 86 [15620954157599202048,12876691571771816666,12876161938880051634,535940106748113714,11465578736646349488,6124942957412160855,17631599116728472043,12767737863239381021,80766]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_55 : List (List Nat) := [[w0,w110,w151,w97,w15,w69],[w147,w0,w151,w97,w15,w69],[w0,w151,w97,w303,w69],[w147,w77,w0,w151,w15,w69],[w77,w0,w151,w69,w157,w152],[w92,w77,w0,w151,w69,w157],[w77,w0,w151,w97,w15,w69],[w77,w0,w151,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_55 : LevelN true s14_T 5 s14_d_5_55 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 61 [6471720613207274949,11194993200639868827,12653778075360113422,12759563286529888543,8073187972619022420,14035953925863557319,818]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_56 : List (List Nat) := [[w305,w0,w151,w15,w304,w157],[w0,w151,w307,w15,w69,w157],[w0,w151,w97,w15,w69,w304],[w0,w151,w15,w156,w69,w157],[w299,w0,w151,w15,w69],[w0,w151,w137,w157,w152],[w153,w0,w151,w15,w69,w157],[w153,w0,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_56 : LevelN true s14_T 5 s14_d_5_56 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 56 [8607882430724644015,1153894945299696629,1689150078334488433,8452000809714415383,8577700272185205]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_57 : List (List Nat) := [[w0,w151,w97,w69,w152],[w92,w0,w151,w97,w69],[w0,w151,w308,w15,w69,w157],[w0,w151,w301,w15,w69],[w154,w8,w97,w15,w69],[w158,w8,w97,w15,w69],[w0,w155,w8,w97,w69],[w273,w0,w15,w302,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_57 : LevelN true s14_T 5 s14_d_5_57 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 89 [8691797658946699376,32299285640313183,17677387979346612599,15118833194912055754,12934124870634672129,773134314189274810,8124124333656948688,14525848562150315,119]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_58 : List (List Nat) := [[w273,w0,w110,w97,w15,w69],[w273,w154,w97,w15,w69],[w158,w155,w15,w69,w157],[w273,w158,w97,w15,w69],[w273,w0,w97,w309,w69],[w273,w0,w155,w97,w69],[w0,w159,w15,w69,w157],[w273,w0,w97,w69,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_58 : LevelN true s14_T 5 s14_d_5_58 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 112 [2209860780543456127,3110768721124141867,12759237696119766507,16999863736580620254,1057000045417606033,12364982467725778923,1057069704155274030,66069351903158269,1662369134903028510,13193147359253985259,8072431437648198330,125088111]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_59 : List (List Nat) := [[w92,w273,w0,w97,w69],[w92,w286,w0,w8,w97,w69],[w92,w0,w8,w97,w111,w69],[w92,w119,w0,w8,w97,w69],[w92,w310,w0,w8,w97,w69],[w92,w0,w110,w8,w97,w69],[w92,w311,w0,w8,w97,w69],[w160,w0,w8,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_59 : LevelN true s14_T 5 s14_d_5_59 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 27 [3078117623257237419,2818702213432177271,194979698]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_60 : List (List Nat) := [[w286,w8,w15,w111,w69],[w286,w0,w8,w97,w69,w152],[w0,w110,w8,w15,w111,w69],[w0,w123,w8,w97,w15,w69],[w0,w123,w97,w15,w69],[w312,w0,w97,w15,w69],[w313,w0,w8,w97,w15,w69],[w0,w314,w8,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_60 : LevelN true s14_T 5 s14_d_5_60 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 50 [17294071817697278448,1223485664920535292,7564273530479440143,3098790999692880683,1056986546587253599,8104416282952797739,377776]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_61 : List (List Nat) := [[w0,w8,w97,w15,w69,w315],[w316,w0,w8,w97,w15,w69],[w310,w0,w110,w8,w15,w69],[w311,w310,w0,w8,w15,w69],[w310,w0,w8,w97,w69,w152],[w77,w0,w110,w8,w97,w69],[w0,w110,w8,w97,w15,w165],[w0,w110,w8,w97,w69,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_61 : LevelN true s14_T 5 s14_d_5_61 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 21 [1287778448298425479,2160016023770214401,13825199263773217]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_62 : List (List Nat) := [[w0,w8,w97,w15,w69,w317],[w85,w8,w97,w15,w69],[w318,w8,w97,w15,w69],[w204,w0,w319,w133,w15,w69],[w0,w319,w133,w15,w69],[w167,w204,w0,w133,w15,w69],[w167,w0,w133,w15,w69],[w0,w8,w133,w15,w69,w320]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_62 : LevelN true s14_T 5 s14_d_5_62 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 47 [11045970527366556551,12364914989230762923,3521616222880658347,3521549148923039226,3711825908353666552,539156181587812096]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_63 : List (List Nat) := [[w92,w204,w0,w8,w133,w69],[w0,w8,w133,w15,w69,w321],[w169,w0,w225,w8,w15,w69],[w92,w169,w0,w8,w133,w69],[w168,w0,w8,w133,w15,w69],[w0,w8,w133,w15,w69,w322],[w128,w0,w225,w8,w15,w69],[w92,w0,w225,w8,w133,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_63 : LevelN true s14_T 5 s14_d_5_63 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 33 [8626498861862439794,5184965295933259595,8584426172551231408,2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_64 : List (List Nat) := [[w323,w0,w8,w133,w15,w69],[w324,w0,w8,w133,w15,w69],[w0,w325,w133,w15,w69],[w0,w127,w133,w15,w69],[w0,w206,w3,w137,w15,w94],[w92,w124,w0,w277,w3,w69],[w92,w77,w0,w127,w3,w69],[w92,w0,w326,w127,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_64 : LevelN true s14_T 5 s14_d_5_64 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 31 [5425430687707280882,7275406900341713773,1978033283447507]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_65 : List (List Nat) := [[w92,w0,w326,w8,w97,w69],[w92,w0,w326,w8,w15,w90],[w92,w324,w0,w8,w97,w69],[w92,w324,w0,w8,w15,w90],[w92,w0,w127,w325,w15,w69],[w128,w92,w327,w8,w15,w69],[w128,w92,w170,w8,w15,w69],[w92,w0,w325,w97,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_65 : LevelN true s14_T 5 s14_d_5_65 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 35 [9172553395582563040,5827459647825818805,12353385643621979313,11783975433984]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_66 : List (List Nat) := [[w92,w0,w325,w15,w90],[w128,w92,w327,w325,w15,w69],[w128,w92,w170,w325,w15,w69],[w92,w0,w127,w8,w97,w69],[w92,w0,w127,w8,w15,w90],[w92,w0,w127,w97,w69],[w92,w0,w127,w15,w90],[w128,w92,w77,w0,w127,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_66 : LevelN true s14_T 5 s14_d_5_66 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 62 [13022944198556695239,1517137732595960692,12948631423066569035,688889350862323892,700110921426563776,8604116986391655104,48569234273459]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_67 : List (List Nat) := [[w92,w0,w8,w97,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_67 : LevelN true s14_T 5 s14_d_5_67 := levelStep_fast (nl := 126) (nx := s14_x_4) (decHints s14_P 14 [5425434246392774779,188431227]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_5 : List (List Nat) := ((((((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ s14_d_5_3)) ++ ((s14_d_5_4 ++ s14_d_5_5) ++ (s14_d_5_6 ++ s14_d_5_7))) ++ (((s14_d_5_8 ++ s14_d_5_9) ++ (s14_d_5_10 ++ s14_d_5_11)) ++ ((s14_d_5_12 ++ s14_d_5_13) ++ (s14_d_5_14 ++ (s14_d_5_15 ++ s14_d_5_16))))) ++ ((((s14_d_5_17 ++ s14_d_5_18) ++ (s14_d_5_19 ++ s14_d_5_20)) ++ ((s14_d_5_21 ++ s14_d_5_22) ++ (s14_d_5_23 ++ s14_d_5_24))) ++ (((s14_d_5_25 ++ s14_d_5_26) ++ (s14_d_5_27 ++ s14_d_5_28)) ++ ((s14_d_5_29 ++ s14_d_5_30) ++ (s14_d_5_31 ++ (s14_d_5_32 ++ s14_d_5_33)))))) ++ (((((s14_d_5_34 ++ s14_d_5_35) ++ (s14_d_5_36 ++ s14_d_5_37)) ++ ((s14_d_5_38 ++ s14_d_5_39) ++ (s14_d_5_40 ++ s14_d_5_41))) ++ (((s14_d_5_42 ++ s14_d_5_43) ++ (s14_d_5_44 ++ s14_d_5_45)) ++ ((s14_d_5_46 ++ s14_d_5_47) ++ (s14_d_5_48 ++ (s14_d_5_49 ++ s14_d_5_50))))) ++ ((((s14_d_5_51 ++ s14_d_5_52) ++ (s14_d_5_53 ++ s14_d_5_54)) ++ ((s14_d_5_55 ++ s14_d_5_56) ++ (s14_d_5_57 ++ s14_d_5_58))) ++ (((s14_d_5_59 ++ s14_d_5_60) ++ (s14_d_5_61 ++ s14_d_5_62)) ++ ((s14_d_5_63 ++ s14_d_5_64) ++ (s14_d_5_65 ++ (s14_d_5_66 ++ s14_d_5_67)))))))
set_option maxRecDepth 16384 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 s14_l_5_3)) (LevelN_append (LevelN_append s14_l_5_4 s14_l_5_5) (LevelN_append s14_l_5_6 s14_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_8 s14_l_5_9) (LevelN_append s14_l_5_10 s14_l_5_11)) (LevelN_append (LevelN_append s14_l_5_12 s14_l_5_13) (LevelN_append s14_l_5_14 (LevelN_append s14_l_5_15 s14_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_17 s14_l_5_18) (LevelN_append s14_l_5_19 s14_l_5_20)) (LevelN_append (LevelN_append s14_l_5_21 s14_l_5_22) (LevelN_append s14_l_5_23 s14_l_5_24))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_25 s14_l_5_26) (LevelN_append s14_l_5_27 s14_l_5_28)) (LevelN_append (LevelN_append s14_l_5_29 s14_l_5_30) (LevelN_append s14_l_5_31 (LevelN_append s14_l_5_32 s14_l_5_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_34 s14_l_5_35) (LevelN_append s14_l_5_36 s14_l_5_37)) (LevelN_append (LevelN_append s14_l_5_38 s14_l_5_39) (LevelN_append s14_l_5_40 s14_l_5_41))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_42 s14_l_5_43) (LevelN_append s14_l_5_44 s14_l_5_45)) (LevelN_append (LevelN_append s14_l_5_46 s14_l_5_47) (LevelN_append s14_l_5_48 (LevelN_append s14_l_5_49 s14_l_5_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_51 s14_l_5_52) (LevelN_append s14_l_5_53 s14_l_5_54)) (LevelN_append (LevelN_append s14_l_5_55 s14_l_5_56) (LevelN_append s14_l_5_57 s14_l_5_58))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_59 s14_l_5_60) (LevelN_append s14_l_5_61 s14_l_5_62)) (LevelN_append (LevelN_append s14_l_5_63 s14_l_5_64) (LevelN_append s14_l_5_65 (LevelN_append s14_l_5_66 s14_l_5_67)))))))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 537 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w0,w8,w3,w15,w69,w328],[w73,w329,w0,w3,w15,w69],[w177,w4,w0,w8,w3,w15,w69],[w67,w0,w8,w3,w15,w69,w94],[w67,w173,w0,w8,w3,w15,w69],[w67,w4,w8,w3,w15,w69,w191],[w73,w67,w4,w0,w3,w15,w69],[w92,w67,w4,w0,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 113 [7733616465432228832,17920683869406174723,7760532748810893872,3705172986232431374,13421161632061680491,5315707101585519384,14053113509486168988,1255693956822376953,3743938183140549366,16148813385138699311,14428706807857]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w176,w67,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w330],[w177,w67,w0,w8,w3,w15,w69],[w177,w0,w8,w3,w15,w69],[w67,w0,w178,w3,w15,w69],[w73,w67,w0,w3,w15,w69],[w63,w67,w0,w8,w69],[w67,w0,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 163 [4559835383034023819,3942543632667651845,610109642054974091,13009645470594333704,459477077867179830,17922075294403221174,8697312259422784304,16387397739152814423,7725571252952446642,12810127065241432958,8562322091131110,11255868153095290888,6775602140373316460,17820989154178097651,321796294326739042,12824297908390802238,52300047]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w179,w67,w0,w8,w15,w69],[w92,w67,w0,w8,w3,w69],[w331,w0,w8,w3,w69],[w21,w4,w8,w3,w15,w69,w94],[w4,w8,w3,w15,w69,w94,w191],[w102,w4,w0,w3,w15,w69,w94],[w73,w4,w0,w3,w15,w69,w94],[w4,w0,w8,w3,w137,w15,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 119 [8863092036452890680,5148740513296597115,1271008710570752,10660148906814025732,7730366932894653440,2314306914499633003,4746827327069897184,15078169667567273920,4564486148642050401,7195055999752965146,848823451720753]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w92,w4,w0,w8,w3,w15,w94],[w4,w0,w8,w3,w98,w15,w69],[w0,w178,w3,w15,w69,w94],[w73,w0,w3,w15,w69,w94],[w0,w96,w3,w15,w69,w94],[w0,w8,w20,w15,w69,w94],[w63,w0,w8,w15,w69,w94],[w0,w8,w15,w69,w94,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 177 [10733329100673396736,12777563521115179536,1255162065258943771,2023863224351025971,3679954303544159061,1396503924899374769,3330329423364952339,3705208412451683679,3617295068993429504,4051049312769017522,8083962031471911695,3615136192949598944,759880249297139378,96359510380372350,645060635791554320,34368131072]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w0,w8,w15,w94,w157],[w179,w0,w8,w15,w69,w94],[w0,w8,w3,w137,w15,w94],[w92,w0,w8,w3,w15,w94],[w0,w8,w3,w98,w15,w69,w94],[w0,w8,w3,w98,w15,w69],[w0,w8,w3,w332,w15,w69],[w0,w8,w3,w15,w69,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 199 [3393210871188635104,4102824303761767949,11166518559150998240,16231043427322593280,13221349109199356786,17298343887065128455,3461763713291456304,765630630237268843,12289069050624520474,16769717369197604747,9261290573132072448,13311144093029445872,3461590296162861224,3315502582926096954,4470025741509828611,80505233769456097,47492515580938248]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w333,w73,w0,w3,w15,w69],[w172,w4,w0,w8,w3,w15,w69],[w21,w173,w4,w8,w3,w15,w69],[w92,w173,w4,w0,w8,w3,w15],[w173,w0,w8,w15,w157],[w102,w4,w3,w12,w15,w69],[w73,w4,w3,w12,w15,w69],[w4,w8,w3,w100,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 149 [5625958227127254803,231197233536636595,2235674910468973042,15128306943795834884,2873367335807238145,10511442075278512608,4121695875228849043,18037162300959933324,5739008648471809212,4129290889343505308,17420424938669589276,8860076790490620008,12663271477504765983,3318694429264413431,16079818037346176607,2640]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w101,w4,w8,w3,w15,w69],[w4,w8,w3,w12,w137,w15,w69],[w92,w4,w8,w3,w12,w15,w69],[w4,w8,w3,w185,w15,w69],[w4,w8,w3,w15,w69,w186],[w13,w102,w4,w3,w15,w69],[w13,w73,w4,w3,w15,w69],[w13,w4,w8,w3,w137,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 153 [2901976079175424,842701308220079439,742927866346927439,8041441226086043422,923454462254658450,10362075538018127134,4752107130633339386,5700745695919307776,123034617166361054,124850652093356830,17854735730205072208,14065807033840012516,11032571936725809352,5114557678089360729,13962535386048182556,208624791857]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w92,w13,w4,w8,w3,w15,w69],[w4,w8,w3,w15,w69,w121],[w73,w4,w17,w3,w15,w69],[w179,w4,w17,w8,w15,w69],[w4,w8,w3,w15,w69,w190],[w21,w4,w178,w3,w15,w69],[w73,w21,w4,w3,w15,w69],[w21,w4,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 181 [61653117639561648,67571333427363872,4324994852809579,7710269077498893296,13066603600004541212,16568995869101253062,8863094829020603888,1161937189389205518,13166776812400394240,2485050358519047782,1043803206509624444,7350011463886830655,13532698316486659516,13073754468194324075,13663757882098410470,7270693132252726246,13114489553518159200,7750968801526685187,670166876267]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w179,w21,w4,w8,w15,w69],[w4,w19,w3,w15,w69,w191],[w102,w4,w3,w15,w69,w191],[w4,w178,w3,w15,w69,w191],[w73,w4,w3,w15,w69,w191],[w4,w8,w20,w15,w69,w191],[w63,w4,w8,w15,w69,w191],[w4,w8,w15,w69,w191,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 199 [14762183894048695327,5497798957427936276,7380110734755265403,16715895900804816157,1084836540301909499,15124510255481553136,68083696842920209,1081128999318523919,2735573802139683856,1636696106564710673,15704539081846411729,7715189370593390865,12808636922995675499,7710428444992086449,1979033008184302443,7630090765602574,144117051564683696,5416541084164558667,432348519419685707,6209920035916366848,1152980838840796517,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w179,w4,w8,w15,w69,w191],[w92,w4,w8,w3,w15,w69,w191],[w4,w8,w3,w104,w15,w69],[w4,w8,w3,w194,w15,w69],[w195,w102,w4,w3,w15,w69],[w195,w73,w4,w3,w15,w69],[w195,w4,w8,w20,w15,w69],[w195,w179,w4,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 212 [12682320107673819931,1274818986063959233,1975690591186153246,1085761435756217856,17710112375453131760,68029012268551936,7401381484670597231,2513274606340542208,8935259768251766140,6804794347025690368,14393760326133830028,13914083330658713880,2041651191827273927,12759010079134149404,144134341131354390,121733532148041984,30236004910628891,1125944192728639,13479455039939346433,12988381394061621839,4379]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w195,w92,w4,w8,w3,w15,w69],[w196,w4,w0,w3,w15,w69],[w4,w0,w19,w15,w69,w157],[w4,w0,w93,w3,w15,w69],[w4,w0,w71,w3,w15,w69],[w102,w4,w0,w15,w69,w157],[w179,w102,w4,w0,w15,w69],[w92,w102,w4,w0,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 223 [4658119154726270048,2168119355620331825,17794063745436838707,12926375721702961425,7149179850009424819,3554763961037033469,5998751891377319699,6154384360582886174,1614767313154509875,4563822042873105457,14480356349048278810,1636694883569855339,6149199946063112990,1783772053439795539,1785889565623356433,4162138677218939121,13236608380678443797,1238889149529440535,11243797010290081570,5697359601920327441,529496391225625]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w113,w4,w0,w3,w15,w69],[w113,w4,w0,w3,w69],[w63,w4,w0,w178,w15,w69],[w4,w0,w178,w15,w69,w157],[w4,w0,w334,w3,w15,w69],[w4,w0,w175,w3,w15,w69],[w73,w4,w0,w20,w15,w69],[w63,w73,w4,w0,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 251 [1247803531536526131,15810849506963709489,6875657660825694059,13524840842664162999,2878331685969966781,3688762769377291027,1286827890388848177,5905660806664783347,3653321673491788259,3682593656002276142,7725748599802422963,17514801777010415189,14204090902810531409,17662859732872532252,1240374345321900825,15707886018807292102,3585361622089838364,7380067141224983381,1536825607202207339,1953272746038388401,3691037679693270635,12928482022215871339,3683412792921238006,2191893040406990443,3416855989977828147,255670]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w73,w4,w0,w15,w69,w157],[w179,w73,w4,w0,w15,w69],[w4,w0,w8,w15,w69,w76],[w4,w0,w8,w15,w69,w90],[w92,w4,w0,w8,w15,w69,w157],[w4,w0,w8,w97,w15,w69],[w4,w0,w8,w133,w15,w69],[w179,w92,w4,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 270 [3697832105869726149,2022629640671816533,12808731094453807900,3995149249236658966,1229962915098094387,1255214643709862251,17812458852570051475,1976814117878642658,18320492621246559027,11487331594699624428,229693543456939826,8284864157950467072,21125668535279728,13387447554524248512,232438706415007414,12822786298586624512,17337454145432777031,10306751668934651956,3316513000822808579,10448262598778812687,5733349713239259407,16071952016469177522,2828150824871604993,2158566401823095215,3845976198559612736,17996387644448979103,3538422422013150101,343424891]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w4,w0,w8,w3,w15,w207,w69],[w0,w8,w3,w15,w207,w69],[w4,w335,w0,w8,w3,w15,w69],[w106,w92,w4,w8,w3,w15,w69],[w197,w92,w4,w8,w3,w15,w69],[w107,w92,w4,w0,w8,w15,w69],[w128,w92,w4,w0,w8,w15,w69],[w0,w8,w208,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 141 [2742113099912995039,17731533064492872463,9443820755555341879,725546532621848704,18333896811890117536,572531507569820160,12805623466762198800,2821383092286017314,17471520670024317535,12875799171292263388,6152092083322861238,5959757987871852037,3164670442883585109,38968408479]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w179,w0,w8,w208,w15,w69],[w209,w0,w8,w20,w15,w69],[w209,w63,w0,w8,w15,w69],[w0,w8,w37,w15,w69,w76],[w0,w8,w37,w15,w69,w90],[w0,w8,w37,w97,w15,w69],[w0,w8,w37,w133,w15,w69],[w107,w92,w0,w8,w37,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 198 [1232677264732166296,8869752487779026865,2346941861598600720,2205280182713944472,795737957072444187,13447817894033574656,2183025312826757348,2203161349621435163,17471478613792234399,12696494792687319036,13238066123626007300,17485771893274621111,13190844619271430173,17428946135949508660,11523351537844482077,12333990159693558713,13899433132780916738,12687167516686017716,12847498132110749872,5405644122020324532,2566123]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w128,w92,w0,w8,w37,w15,w69],[w0,w8,w336,w15,w69],[w337,w0,w8,w15,w69],[w92,w0,w8,w1,w15,w69],[w0,w178,w338,w3,w15,w69],[w339,w0,w8,w3,w15,w69],[w0,w8,w338,w15,w69,w157],[w179,w0,w8,w338,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 202 [10419361734705871539,12694242930333387017,11029629920107077266,545125040513534649,2162310423110054369,16213243089169485841,8113640813841029898,13069691507739531520,16265800307192893720,13551706485813130579,2001099141045817788,17645574006176680071,4468979400861246989,17360040743288509413,10993569328030298397,1156824618945517720,16247606125479885569,68239362]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w0,w8,w20,w15,w69,w340],[w63,w0,w8,w15,w69,w340],[w5,w0,w19,w15,w69,w157],[w179,w5,w0,w19,w15,w69],[w5,w113,w0,w3,w15,w69],[w5,w113,w0,w3,w69],[w5,w0,w178,w20,w15,w69],[w63,w5,w0,w178,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 207 [13558537186447458457,9547483357655963945,10376476476461201799,16162062268315467851,13021228459087750323,13057343409220461746,7374644206563054526,3535022229678895445,3554427742862081811,3810410649326680881,14678727740308743137,2250605468042771387,14679449149144562625,1295851495907638715,4301253418208137695,14684324380789651425,12939716922502749083,16482068387010001860,5457252564571829041,13020680287364520779,4]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w0,w8,w341,w15,w69],[w5,w0,w8,w15,w69,w76],[w222,w0,w8,w15,w69],[w5,w0,w8,w15,w69,w90],[w0,w8,w219,w15,w69],[w5,w0,w8,w97,w15,w69],[w220,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 229 [1946030236624947504,6200880077112803760,10376458165739034937,6200888010563209209,8587999123936457644,16127704697829030290,2205578454516710929,16155257300504744415,16194627647928533126,805315626894488755,12744478288818208798,152541848155456004,1030160253976650207,16155746484547101151,17302356077848776847,8462393455685917,16068898574782431920,12748287225475494945,13051958389058306570,13453254892223905466,56843553364523274,1946030101079527696,10863716143120]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_18 : List (List Nat) := [[w5,w0,w8,w133,w15,w69],[w107,w92,w5,w0,w8,w15,w69],[w128,w92,w5,w0,w8,w15,w69],[w0,w115,w80,w8,w3,w15,w69],[w0,w80,w8,w3,w15,w69,w228],[w0,w8,w3,w15,w69,w228],[w116,w0,w80,w8,w3,w15,w69],[w116,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_18 : LevelN true s14_T 6 s14_d_6_18 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 134 [2158544600521028427,5417223110807822178,8222997551879860811,5425430395381079371,2821482399119056368,998312105611602745,17924079559465283698,11681765752627778317,10061637463600930292,15911813402190666804,4195300464262810534,16071104579807062202,1101333219680761952,6129154863329573046,10043582113178998016,32089972619]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_19 : List (List Nat) := [[w117,w0,w80,w8,w3,w15,w69],[w0,w80,w8,w20,w69],[w0,w80,w8,w15,w69,w157],[w179,w0,w80,w8,w15,w69],[w92,w0,w80,w8,w3,w69],[w0,w8,w20,w15,w69,w229],[w63,w0,w8,w15,w69,w229],[w0,w8,w15,w69,w229,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_19 : LevelN true s14_T 6 s14_d_6_19 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 209 [13826646741631576971,16364915679957294579,3869686223288021425,2440882957081239344,230566617545915391,5148852446996358405,18167286886377914411,3117368295445967645,13131866370901926699,13236163194599340823,13824981338107431991,3905147763224364644,1117171767777107443,4905297392168815272,10416855742160253407,9447979390418821939,16403833491092420663,5404796400247179121,12158137836083818928,1679930696301307443,3593656395879276311,549897463418]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_20 : List (List Nat) := [[w179,w0,w8,w15,w69,w229],[w0,w8,w3,w120,w15,w69,w229],[w0,w8,w3,w120,w15,w69],[w13,w11,w8,w3,w137,w15,w69],[w92,w13,w11,w8,w3,w15,w69],[w11,w8,w3,w15,w69,w121],[w11,w17,w8,w15,w69,w157],[w179,w11,w17,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_20 : LevelN true s14_T 6 s14_d_6_20 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 134 [8482539139632068471,13560865420065440001,3892808517403376503,2158947576877974837,13431608450063916947,13985995020155064,15790459960252160800,18113723674295967573,16120087240788402973,2766248111793138528,2246748871468254464,15861144683515592460,2861949632581927132,206123882037522]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_21 : List (List Nat) := [[w11,w8,w3,w194,w15,w69],[w195,w11,w8,w20,w15,w69],[w195,w63,w11,w8,w15,w69],[w195,w11,w8,w15,w69,w157],[w195,w179,w11,w8,w15,w69],[w195,w92,w11,w8,w3,w15,w69],[w11,w0,w8,w15,w69,w76],[w11,w0,w8,w15,w69,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_21 : LevelN true s14_T 6 s14_d_6_21 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 177 [8970134914248675584,1125737175362695173,13371674070223025760,12682613460084847025,12682166284465611185,1945556898508965044,7777722466914271663,72813087448752224,12775861102359681819,17727366465513713889,1025446571125990023,3593717618367775219,12914144359518184312,16076455328014409521,2288385246505417025,8925008884925661884,16071951975175085179,17491362772431866689,14862982407765786]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_22 : List (List Nat) := [[w92,w11,w0,w8,w15,w69,w157],[w11,w0,w8,w97,w15,w69],[w11,w0,w8,w133,w15,w69],[w179,w92,w11,w0,w8,w15,w69],[w0,w8,w3,w15,w342,w69],[w106,w92,w11,w8,w3,w15,w69],[w107,w92,w11,w0,w8,w15,w69],[w128,w92,w11,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_22 : LevelN true s14_T 6 s14_d_6_22 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 151 [17524033069628024614,16081117503445216139,13975427085686193729,12691911423243334111,18167256197427342082,2248140823448432731,12733016778931407868,2158029594371595248,2158548878356532403,17816767119654407189,3625925311226655733,8884681941730008560,361700868927648959,7057440235258339829,16107113786918414522,5899434265014315872,12804668184420925938,2821466185212829175,7910780024304]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_23 : List (List Nat) := [[w235,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w343],[w102,w0,w122,w3,w15,w69],[w73,w0,w122,w3,w15,w69],[w0,w122,w8,w3,w137,w15,w69],[w92,w0,w122,w8,w3,w15,w69],[w196,w0,w8,w3,w12,w15,w69],[w73,w0,w19,w3,w12,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_23 : LevelN true s14_T 6 s14_d_6_23 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 142 [12984862922665625184,14250309640866973880,6944644212681924405,10031967203098145587,4218648346527008887,6292055977672021603,1005248692864301621,2596592919691206,2158101989233385363,5899508790720695109,232261601611822138,16068922681454829050,13789970660582439761,705435]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_24 : List (List Nat) := [[w101,w0,w19,w8,w3,w15,w69],[w0,w240,w8,w3,w15,w69],[w0,w8,w71,w3,w12,w15,w69],[w102,w0,w178,w3,w12,w15,w69],[w102,w0,w8,w3,w100,w69],[w101,w102,w0,w8,w3,w15,w69],[w92,w102,w0,w8,w3,w12,w69],[w242,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_24 : LevelN true s14_T 6 s14_d_6_24 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 158 [123091955415173827,11781425466936688797,14527857992406709306,5189682917131916741,2158399321313238784,2112715249164336902,7350423162014818783,216718164588802079,14916476999089386240,6672071618740746443,14059958755321919923,4248127959041177029,4249061953439669749,6408729882487619690,12392868080697144156,842322882946172929,3819149661397777400,4680126347844238131,13327]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_25 : List (List Nat) := [[w113,w0,w8,w3,w12,w15,w69],[w113,w0,w8,w3,w12,w69],[w0,w178,w8,w3,w100,w15,w69],[w101,w0,w178,w8,w3,w15,w69],[w0,w8,w3,w100,w15,w69,w258],[w0,w8,w3,w344,w15,w69],[w0,w8,w3,w12,w247,w15,w69],[w0,w8,w3,w12,w249,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_25 : LevelN true s14_T 6 s14_d_6_25 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 124 [17442213977480216328,2157803879140595229,3688763874537960102,18136859980305130427,8859906606676001568,7052368718253998256,4594814213277587449,13122909661529722693,2085179319738699707,578713365507971925,11004749133634909445,2085307584150675919,16069265877838531264,203505471073]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_26 : List (List Nat) := [[w284,w0,w8,w3,w100,w15,w69],[w0,w239,w8,w3,w15,w69],[w0,w175,w8,w3,w12,w15,w69],[w73,w0,w8,w3,w100,w15,w69],[w101,w73,w0,w8,w3,w15,w69],[w0,w345,w8,w3,w100,w15,w69],[w346,w0,w8,w3,w100,w15,w69],[w0,w8,w3,w347,w100,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_26 : LevelN true s14_T 6 s14_d_6_26 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 110 [17507213521051529227,5808432860377419968,11561267462423480581,11222857296656145914,512830365935587273,13045521181902238208,17883524748268396377,3751494229517616909,863720710419252805,3508311381967068240,10032930011714532765,301963]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_27 : List (List Nat) := [[w0,w8,w3,w15,w69,w103],[w70,w0,w8,w3,w100,w15,w69],[w70,w0,w8,w3,w15,w69],[w0,w8,w3,w100,w137,w69],[w101,w0,w8,w182,w3,w15,w69],[w101,w0,w348,w8,w3,w15,w69],[w101,w0,w8,w3,w183,w15,w69],[w0,w8,w3,w183,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_27 : LevelN true s14_T 6 s14_d_6_27 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 181 [12230258769431230351,5052468933045106342,8618653121498134963,13382650499912731064,836415656338430729,9267171681888975936,14463317936509899528,15616469270416439731,13220519925460564152,4352462915344201912,17302550439898701670,13864065318436759309,13380347341146885619,10309681487883647160,17549179729456190984,18136683852183220308,13956808677085683520,6944617154281944819,2270870315480631327,13310423042267148424,37458935976]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_28 : List (List Nat) := [[w101,w0,w8,w3,w137,w15,w69],[w184,w0,w8,w3,w137,w15,w69],[w184,w0,w8,w3,w15,w69],[w253,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w349],[w73,w0,w10,w3,w15,w69],[w0,w10,w8,w3,w137,w15,w69],[w92,w0,w10,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_28 : LevelN true s14_T 6 s14_d_6_28 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 168 [555000143585308539,3842424255659887243,4371459771195755055,17566905390062346250,5810474491497626786,4035366019365466117,12804607969204079427,6637798766290100017,3581612808792306524,218621614899600155,16071104579801494789,4107451099308074353,14498001306816544777,18229502064536540479,12840610897666891587,8133297646128544040,9]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_29 : List (List Nat) := [[w0,w8,w3,w185,w15,w69,w258],[w73,w0,w8,w3,w185,w15,w69],[w0,w8,w3,w15,w69,w350],[w102,w0,w8,w3,w15,w69,w186],[w73,w0,w8,w3,w15,w69,w186],[w0,w8,w3,w137,w15,w69,w186],[w0,w8,w3,w187,w15,w69],[w13,w0,w8,w71,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_29 : LevelN true s14_T 6 s14_d_6_29 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 122 [7770614207816112,18168992658009732363,4187116929234639740,9762029060855387035,1990767019888740379,4489938324061638670,5114877171310507461,17397259383637081141,6004248694928186296,14105803656107932680,1948009947851710899,2377003345678144]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_30 : List (List Nat) := [[w92,w13,w102,w0,w8,w3,w69],[w13,w0,w8,w3,w247,w15,w69],[w13,w0,w175,w8,w3,w15,w69],[w0,w8,w3,w137,w15,w351,w69],[w0,w8,w3,w15,w69,w352],[w257,w0,w3,w15,w69,w258],[w257,w0,w8,w15,w69,w157],[w353,w0,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_30 : LevelN true s14_T 6 s14_d_6_30 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 97 [121626916205043187,554421868762700546,12920915512246983563,3722430021831264120,15208078701028684612,15208089903044965327,4468827874222399539,219584567564026355,5035071525468889454,7744]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_31 : List (List Nat) := [[w188,w17,w0,w3,w15,w69,w121],[w188,w17,w0,w3,w15,w69],[w179,w17,w0,w8,w15,w69,w121],[w0,w259,w3,w15,w69,w121],[w0,w259,w3,w15,w69],[w188,w0,w8,w3,w15,w69,w121],[w188,w0,w3,w15,w69,w121],[w0,w8,w15,w69,w121,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_31 : LevelN true s14_T 6 s14_d_6_31 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 184 [18112283364313275579,11226294858518868421,13915149916910984220,13965587453303311297,18136693906495446513,7762916835415795485,11597022721548979131,17543644396875668443,7755472036336628561,13167317925259602827,2297798688131227894,7724583146132578544,12459768635672494622,13650937991831008731,13554915807875414232,10055900370392812316,17923888770052114807,2157255128509445917,8297600992537477347,13124052639238812127,152559995169422179,32776]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_32 : List (List Nat) := [[w179,w0,w8,w15,w69,w121],[w106,w179,w0,w8,w15,w69],[w262,w0,w8,w3,w15,w69],[w17,w0,w8,w15,w69,w258,w157],[w179,w17,w0,w8,w15,w69,w258],[w0,w189,w8,w3,w15,w69],[w17,w0,w8,w97,w69],[w0,w8,w3,w15,w69,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_32 : LevelN true s14_T 6 s14_d_6_32 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 200 [9156932638131364471,3623062866282807815,554641090640179511,2314903053754456960,744679484480823815,12696499103446630485,14939145709123665855,16095901909898298483,1946260783772144513,2083195966641033818,577973358210179835,16355907539724576384,16143185793292922373,17464401360827997173,2774744109368336144,1005344719203697119,7162609290620975975,1083125019912353125,54168483]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_33 : List (List Nat) := [[w73,w355,w0,w3,w15,w69],[w355,w0,w8,w15,w69,w157],[w0,w356,w8,w3,w15,w69,w190],[w357,w0,w8,w3,w15,w69,w190],[w0,w8,w15,w69,w190,w157],[w179,w0,w8,w15,w69,w190],[w358,w21,w8,w3,w15,w69],[w0,w8,w359,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_33 : LevelN true s14_T 6 s14_d_6_33 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 198 [13164984244757771115,7724635894035338038,8592961574898369387,3941653473944862772,17507679930903236395,17853155372831350258,7063445382259848482,2483549734173107808,9225749619654984624,1947232584671371895,2860483986315158130,17809397294359998775,923852991549721890,13414545576084471328,2341880749752525355,530335667042986]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_34 : List (List Nat) := [[w113,w21,w0,w8,w3,w69],[w0,w264,w8,w3,w15,w69],[w21,w265,w8,w3,w15,w69],[w21,w0,w8,w15,w69,w258,w157],[w179,w21,w0,w8,w15,w69,w258],[w21,w360,w8,w3,w15,w69],[w284,w21,w0,w8,w15,w69,w157],[w284,w179,w21,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_34 : LevelN true s14_T 6 s14_d_6_34 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 133 [17518474930986025026,17442216221885970189,15805097971443450656,37811560802017997,14395394152598645256,6127931802629185015,13165722268891394528,2158726460593932230,12652896074370253448,2518126819556181188,8944978095210364960,13939045906979630848,4662004]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_35 : List (List Nat) := [[w361,w0,w8,w3,w15,w69],[w21,w362,w8,w3,w15,w69],[w63,w358,w0,w8,w15,w69],[w0,w8,w363,w15,w69],[w364,w8,w3,w15,w69],[w0,w8,w365,w15,w69],[w0,w366,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_35 : LevelN true s14_T 6 s14_d_6_35 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 190 [576608453544552992,12722158463688786090,12276885307639182683,2657161498584948256,12690616130377802410,2314885577569217282,26505625000836896,7632890829636128,4819133145089696283,16430332125063946782,2450433302305184513,12365665870964458016,16321751073497134818,36029376303443458,2164857176734040187]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_36 : List (List Nat) := [[w367,w0,w8,w15,w69],[w0,w368,w8,w15,w69],[w0,w19,w8,w15,w69,w191,w157],[w179,w0,w19,w8,w15,w69,w191],[w369,w8,w3,w15,w69,w191],[w0,w8,w370,w3,w15,w69],[w102,w0,w96,w3,w15,w69],[w113,w0,w8,w3,w69,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_36 : LevelN true s14_T 6 s14_d_6_36 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 179 [11224366664656608,6944656583353761796,16241113167303155808,6791957551052242465,3590832264511254879,15785416037586152567,17298044762473845077,11598563856245260288,11781425496105002662,7125153081336005946,6133360715170519990,15807108995068679594,1446856951384319473,2374277657747395547,2996]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_37 : List (List Nat) := [[w192,w0,w8,w3,w15,w69],[w265,w8,w3,w15,w69,w191],[w0,w96,w3,w15,w69,w258],[w0,w8,w15,w191,w258,w157],[w0,w8,w3,w104,w15,w69,w258],[w0,w8,w3,w247,w15,w69,w191],[w284,w0,w8,w3,w104,w15,w69],[w362,w8,w3,w15,w69,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_37 : LevelN true s14_T 6 s14_d_6_37 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 168 [9247320507140101440,8003394617991636992,4766005919428657430,15354276022107637252,12684594516955500552,1238798529906172267,306774099613982195,17447354254319120641,16075448305542748189,9659641015313460097,16098897946751042015,288237011090869328,2672065987931619620,3170807857632]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_38 : List (List Nat) := [[w73,w0,w96,w3,w15,w69],[w73,w0,w8,w15,w191,w157],[w124,w0,w8,w3,w15,w69],[w63,w0,w96,w8,w15,w69],[w0,w96,w8,w15,w69,w157],[w92,w0,w96,w8,w3,w15,w69],[w124,w0,w96,w3,w15,w69],[w0,w96,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_38 : LevelN true s14_T 6 s14_d_6_38 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 258 [12903149227199587857,1536033899171492114,1399266196132672443,4701762685695497423,1365788128741356748,3391576593147175215,12280014800218612241,3858330695311066723,3705111428479040475,17512561609239666931,3110633500286767008,12907351901789352755,2160055715915248305,10032347847529071352,16085515592467351219,1409630329794416785,4115711103006101011,3112850676223324459,13503499684270529786,13536467580395774827,11597670000922899387,16114147030811840991,7717880494194308753,2158124428996320027,8165471097]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_39 : List (List Nat) := [[w63,w0,w96,w15,w69],[w0,w96,w15,w69,w157],[w179,w0,w96,w15,w69],[w0,w96,w3,w137,w15,w69],[w92,w0,w96,w3,w15,w69],[w267,w0,w20,w15,w69],[w63,w267,w0,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_39 : LevelN true s14_T 6 s14_d_6_39 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 229 [2175998052565457707,3941409129693653867,13164504081579059995,18018684472030311089,4460303519004707101,17400588933521077099,12787710225733038924,8302222272515087858,17542425683827061580,7731584421395314522,8579769683825619276,6851022996416214545,7740301357614280989,7402529201671549201,3131887640638829419,10045593364326322987,11101116580408790635,16111957079603480318,3254777751090601105,11036945115305945899,5416471188353496249,13567987966351711051,1957688335028431947,5457443880035883851]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_40 : List (List Nat) := [[w267,w0,w15,w69,w157],[w179,w267,w0,w15,w69],[w92,w267,w0,w3,w15,w69],[w0,w8,w15,w69,w191,w76],[w0,w8,w20,w104,w69],[w0,w8,w15,w69,w90,w191],[w0,w8,w104,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_40 : LevelN true s14_T 6 s14_d_6_40 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 213 [2169018480654827493,10453614186252590891,2159891188286256097,5484060653290623481,11059651433158759905,14186827084855424811,2429532645950036939,8727403449038283378,17807839292553132407,8215193694777313821,2873780824581830770,11664074661798026014,5340692609690639857,1953255035373148370,15141578794384431904,2842336525548464336,13207801093987835378,554641142383239028,6944670742756416286,7111946001718141542,2459158974003413942,29833474203435]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_41 : List (List Nat) := [[w0,w8,w97,w15,w69,w191],[w0,w8,w133,w15,w69,w191],[w179,w0,w8,w104,w15,w69],[w92,w0,w8,w3,w104,w69],[w0,w193,w8,w3,w104,w15,w69],[w0,w8,w3,w104,w15,w268,w69],[w269,w0,w8,w3,w104,w15,w69],[w105,w0,w8,w3,w104,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_41 : LevelN true s14_T 6 s14_d_6_41 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 161 [2157824563449344863,13371714145374565080,2450214512125194930,2157983033163721708,14586877972078279514,5429921419677188644,17303532982804171596,2860386145249487389,8194329765846762107,5166116334625497522,8874082563657573499,2427917552054336258,2486255683748923042,14048408365960929809,2158950050489147871,9952378290073105786,9165303185917845983,333793631703254782]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_42 : List (List Nat) := [[w106,w0,w8,w3,w104,w15,w69],[w126,w0,w8,w3,w15,w69],[w102,w0,w270,w3,w15,w69],[w0,w270,w3,w15,w69,w258],[w63,w0,w270,w8,w15,w69],[w0,w270,w8,w15,w69,w157],[w92,w0,w270,w8,w3,w15,w69],[w195,w179,w0,w8,w194,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_42 : LevelN true s14_T 6 s14_d_6_42 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 124 [765617777956753314,17925268492201984008,4152846565979184114,3544668260641144623,8478536920375777,16074210784707547989,7929289959013424033,13776284978481658531,6458688786115452984,11664041633248052582,16113933559884284173,129112737]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_43 : List (List Nat) := [[w371,w0,w8,w3,w194,w15,w69],[w0,w8,w3,w194,w15,w69,w258],[w0,w8,w194,w15,w69,w157],[w179,w0,w8,w194,w15,w69],[w92,w0,w8,w3,w194,w69],[w195,w364,w8,w3,w15,w69],[w372,w0,w8,w3,w15,w69],[w195,w0,w8,w3,w247,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_43 : LevelN true s14_T 6 s14_d_6_43 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 148 [6985219738573147935,166077653798180383,16157620492214547760,2272100654948295201,1125854758182592392,12682472117007528059,9269006313519034919,2454781239378256544,157064140912470202,382876346163992066,6225446533811669664,2158664715691291020,26290602170]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_44 : List (List Nat) := [[w195,w0,w8,w15,w69,w76],[w195,w0,w8,w15,w69,w90],[w195,w0,w8,w97,w15,w69],[w195,w0,w8,w133,w15,w69],[w195,w0,w8,w3,w373,w15,w69],[w63,w374,w0,w8,w15,w69],[w0,w19,w8,w375,w15,w69],[w0,w8,w376,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_44 : LevelN true s14_T 6 s14_d_6_44 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 206 [8657928063339173666,2843779562913808263,9152633858682790519,409839669350202122,135796764706865583,17008319918593059630,193375516613652480,4338291022999061038,14013930105707891467,8224912623459983140,2525112772157644802,2450708210788904994,1305997738317591728,1301893321728917531,1946030144140681745,16263063412003570096,207872028206718497]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_45 : List (List Nat) := [[w0,w8,w377,w15,w69],[w378,w0,w8,w15,w69],[w92,w2,w0,w8,w3,w15,w69],[w379,w0,w8,w3,w137,w15,w69],[w92,w379,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w380],[w92,w0,w8,w3,w381,w69],[w0,w8,w3,w282,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_45 : LevelN true s14_T 6 s14_d_6_45 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 172 [6588240558226038299,12731726896583279138,795871461812079360,49733225990447227,12817840522582297355,12686694782331912672,11074636268792120322,12223793700566294624,13383203308794509753,12691692612551838217,2272922579884851208,17922833516142394034,13116181119302743073,9908975282798245044,13310952377067256976,8]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_46 : List (List Nat) := [[w0,w8,w3,w15,w69,w382],[w179,w383,w0,w8,w15,w69],[w113,w0,w8,w3,w69],[w0,w8,w3,w15,w272,w157],[w0,w8,w15,w69,w272,w157],[w0,w8,w15,w272,w157],[w179,w0,w8,w15,w69,w272],[w384,w0,w8,w3,w15,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_46 : LevelN true s14_T 6 s14_d_6_46 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 258 [14032280396872155600,9727887405260427867,252212686195490816,16203163317757256159,504820401582380977,2441265646329987844,2180273412932494398,1374509143980655073,10020265348612432657,4255814722537420915,2729568814989673352,1306350746871247419,9225748567388017589,8641194864191418643,1301875307803299051,1275045575667683121,12752803336241015575,2481913817096458098,1495318614587936535,12763505338661108542,1304653220474354455,36542947603]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_47 : List (List Nat) := [[w385,w0,w8,w15,w69,w157],[w196,w0,w8,w3,w15,w157],[w196,w0,w8,w15,w157],[w362,w19,w3,w15,w69],[w150,w0,w19,w8,w15,w69,w157],[w0,w110,w8,w15,w69,w157],[w274,w0,w8,w15,w69,w157],[w0,w19,w151,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_47 : LevelN true s14_T 6 s14_d_6_47 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 232 [39141613507839584,9530888332860923416,16230059641503036232,4315612018886382386,4674679368023406321,4259827871467306177,11222927522444222945,6150153115994821090,1306345029608018465,3106903964700182022,14744219163552432332,16948245551299019571,9203099049046848411,16934583191120067036,9815671165304519424,16989259745489572660,229946035359578579,16673861367181355,3970800443979019184,2159989494113836529,12817056871767847787,211415]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_48 : List (List Nat) := [[w273,w0,w19,w15,w69,w157],[w0,w8,w3,w15,w69,w386],[w179,w369,w0,w8,w15,w69],[w92,w0,w8,w71,w3],[w387,w102,w0,w3,w15,w69],[w0,w8,w275,w3,w15,w69],[w102,w0,w151,w3,w15,w69],[w0,w8,w275,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_48 : LevelN true s14_T 6 s14_d_6_48 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 245 [6033052784947877205,2211642535232681237,16934391666569241067,6221313184320467214,13416487724647461105,11285054234268532904,1168604595265975008,16221439260870312256,16437600287560188481,16106875567983824369,11664672962536948096,10096527347857560922,6488004537885263365,12265641547555499294,5958281090456455251,1519178930929881936,6179877303744841923,12817064633522766097,6652268915324902409,1249001801462591973,39020311007]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_49 : List (List Nat) := [[w102,w297,w0,w8,w15,w69,w157],[w102,w150,w0,w8,w15,w69,w157],[w102,w0,w151,w15,w69,w157],[w106,w92,w102,w0,w8,w3,w69],[w197,w92,w102,w0,w8,w3,w69],[w107,w92,w102,w0,w8,w69],[w128,w92,w102,w0,w8,w3,w69],[w128,w92,w102,w0,w8,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_49 : LevelN true s14_T 6 s14_d_6_49 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 136 [386374138450694832,13483206387011809376,6130829787717980848,12817064823239738629,14749815519231325115,15974794620221387541,1251139225537077024,2235178140561289695,3612514976467645362,2443117182824685042,13969922690668176043,17447493041976635664,2158548801267137313,5413933372017860412,5413858581295115554,147287831074]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_50 : List (List Nat) := [[w0,w8,w388,w3,w15,w69],[w387,w0,w8,w20,w15,w69],[w179,w387,w0,w8,w15,w69],[w0,w8,w389,w142,w69],[w113,w0,w8,w389,w69],[w0,w8,w390,w15,w69],[w391,w0,w8,w142,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_50 : LevelN true s14_T 6 s14_d_6_50 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 188 [9598633156559899856,563106287716352,144681067331420931,2319498403001803267,288929094333181442,4891505349152211204,4905618329321943326,16298042940914417188,3594207983676038673,218393924770849822,2175803777620312835,805625536180127202,8882141093730312478,16216074555268734484,24129]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_51 : List (List Nat) := [[w391,w113,w0,w8,w69],[w113,w0,w8,w20,w69],[w63,w113,w0,w8,w3,w69],[w63,w113,w0,w8,w69],[w198,w113,w0,w8,w3,w69],[w221,w113,w0,w8,w69],[w131,w113,w0,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_51 : LevelN true s14_T 6 s14_d_6_51 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 186 [1288660896052032482,10242843745344152606,16364939629014557275,2902649735131373090,1644864039252189115,2461360416943649553,5418711000665890616,16078117310548550835,13969967239716206017,17510274797926298806,3149672222001154933,3692301959157379874,3326950808991363599,2535012970933505499,11609701371707532771,2376617334587743779,2603699820407354299,2374261164501840450,530287611294223]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_52 : List (List Nat) := [[w131,w113,w0,w8,w69],[w113,w0,w8,w3,w69,w157],[w113,w0,w8,w69,w157],[w179,w113,w0,w8,w69],[w392,w0,w3,w15,w69],[w0,w8,w393,w15,w69],[w63,w0,w278,w178,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_52 : LevelN true s14_T 6 s14_d_6_52 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 147 [4548909135200055858,13969942541552798512,16090036728663965226,4378078491923594001,3666412842341502907,2171612719562894867,2168587759581544929,5458890291169509860,16299725389408629022,2166761674237877811,6169392609045451236,16293532941743076164,6783515457252195907,9404114370526125603,12901406315275924194,1545466036]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_53 : List (List Nat) := [[w0,w8,w394,w15,w69],[w63,w0,w178,w279,w15,w69],[w63,w0,w280,w178,w15,w69],[w150,w0,w178,w8,w15,w69,w157],[w199,w0,w8,w15,w69,w157],[w199,w0,w8,w15,w69],[w0,w178,w151,w15,w69,w157],[w0,w8,w285,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_53 : LevelN true s14_T 6 s14_d_6_53 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 227 [16190971028916450483,795873660833046055,337852447784438651,5905541500585063603,2159147150271962955,1111560400149367660,3658843963332539572,14081964593382602015,444791769019526706,13555270562078930182,74432977455530463,6077752094535955072,18166954390891271455,1211995244758057234,2441392033517134382,2441260997102027838,3100697686271190046,2159952208927179536,1086876872822493469,14219290308210662900,2171266214755766978,16308763857672950244,130015331667]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_54 : List (List Nat) := [[w132,w0,w8,w3,w15,w69],[w265,w0,w8,w20,w15,w69],[w179,w265,w0,w8,w15,w69],[w92,w265,w0,w8,w3,w15,w69],[w0,w8,w15,w69,w258,w76],[w0,w8,w15,w258,w76],[w63,w0,w278,w8,w15,w69,w258],[w63,w395,w0,w8,w15,w69,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_54 : LevelN true s14_T 6 s14_d_6_54 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 187 [13114622888451115680,16068980271256463544,12252053244540355281,637189017336557692,619407478362237803,1171745474889748745,90089778509756336,10016158541112494832,4403942604235904693,12889996123596528503,10630597878367796003,16111479992825351993,2491092495450469841,3102867544110915378,610088707477795479,337812092981653515,43]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_55 : List (List Nat) := [[w0,w8,w15,w69,w90,w258],[w128,w0,w8,w15,w69,w258],[w0,w151,w3,w15,w69,w258],[w0,w8,w3,w247,w15,w69,w157],[w0,w8,w3,w97,w15,w69,w258],[w297,w0,w8,w15,w69,w258,w157],[w150,w0,w8,w15,w69,w258,w157],[w0,w151,w15,w69,w258,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_55 : LevelN true s14_T 6 s14_d_6_55 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 152 [16306252542846370992,51145649302480820,2841783470009043723,4268889844444234928,16513297971464053682,16069376746843747633,9623380917247891665,4805605441120997504,8770849004044946315,17800484624467199236,17810334655100722461,17398907277701127453,5871517297521569053,22900922225]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_56 : List (List Nat) := [[w0,w8,w247,w15,w69,w157],[w0,w8,w97,w15,w69,w258,w157],[w0,w8,w97,w15,w69,w258],[w0,w8,w133,w15,w69,w258],[w179,w0,w8,w247,w15,w69],[w92,w0,w8,w3,w247,w69],[w396,w0,w8,w3,w15,w69],[w360,w0,w8,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_56 : LevelN true s14_T 6 s14_d_6_56 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 215 [6173623602632810592,17022218668243743669,17947443865125522176,8618629561764789533,9358237591398973676,8224324032770781229,11172212331303317746,5556873158648378082,2482084050727881547,12835834304907779570,10532100425433381671,4473335877791140869,6494794642737533307,728116520311401048,584914380761927850,34935951197606240,995822392058249217,13848604659103172736,64527785986743]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_57 : List (List Nat) := [[w284,w0,w8,w15,w69,w76],[w284,w63,w0,w278,w8,w15,w69],[w284,w0,w8,w15,w69,w90],[w128,w284,w0,w8,w15,w69],[w284,w0,w8,w3,w97,w15,w69],[w284,w150,w0,w8,w15,w69,w157],[w284,w0,w151,w15,w69,w157],[w284,w0,w8,w97,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_57 : LevelN true s14_T 6 s14_d_6_57 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 148 [2820295369331274167,517394378430904201,2459093695818936331,2715864845880818555,5406340612907748135,2338687788724302000,12836580708591549218,630772371233484800,577991758034508640,8147293575979669268,9734509832452797644,12388591129946272113,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_58 : List (List Nat) := [[w284,w0,w8,w97,w15,w69],[w284,w0,w8,w133,w15,w69],[w260,w8,w20,w15,w69],[w63,w260,w8,w15,w69],[w260,w8,w15,w69,w157],[w179,w260,w8,w15,w69],[w397,w0,w8,w3,w15,w69],[w362,w0,w8,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_58 : LevelN true s14_T 6 s14_d_6_58 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 201 [17049408878644736688,12331437364133213106,3613211557970716450,2471112490466609931,12852870611091268171,3138491543315897889,3119634768730987291,13021228903243616811,11412655152738214322,4917405106780157669,6432233311716527257,4747108750540542385,37811517695598686,2305879271696384008,9266209628350455810,10416984886796626592,9570295776026656]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_59 : List (List Nat) := [[w179,w362,w0,w8,w15,w69],[w397,w362,w8,w3,w15,w69],[w362,w8,w20,w15,w69],[w63,w362,w8,w15,w69],[w362,w8,w15,w69,w157],[w179,w362,w8,w15,w69],[w0,w8,w398,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_59 : LevelN true s14_T 6 s14_d_6_59 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 173 [1158234490981583000,2310364476981360560,13498901075683459104,2305879271691928544,651061555426885662,2218945763475970,13703574194266965986,2180833340289978336,16293478751193456672,1442279988295441923,651061555489938962,423934927373991968,335681167872]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_60 : List (List Nat) := [[w0,w8,w399,w15,w69],[w73,w0,w8,w15,w76],[w73,w0,w280,w3,w15,w69],[w400,w0,w8,w15,w69],[w63,w73,w0,w278,w8,w15,w69],[w63,w73,w395,w0,w8,w15,w69],[w63,w73,w0,w280,w15,w69],[w73,w0,w151,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_60 : LevelN true s14_T 6 s14_d_6_60 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 208 [11041017993980623251,16321751074067560674,16301228731697324698,2170155448378662385,4124767239274684895,11066109754451550873,18166451290122485907,3182975303187477331,12731878517038833843,805382694619513015,3317778689930945054,13838166375110544880,2018369246043616433,1004351107228577611,3102465792123075640,3657700805645708302,3110667989436973507,15362710716250652757,1238278523984358486,3824333521391727077,125745]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_61 : List (List Nat) := [[w0,w8,w285,w15,w69,w157],[w73,w297,w0,w8,w15,w69,w157],[w73,w150,w0,w8,w15,w69,w157],[w73,w0,w151,w15,w69,w157],[w138,w0,w8,w15,w69,w76],[w0,w8,w15,w69,w76,w108],[w72,w0,w8,w15,w69,w76],[w83,w0,w8,w15,w69,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_61 : LevelN true s14_T 6 s14_d_6_61 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 258 [13545907667865722963,2184905560661746143,3842198557275009876,387366872013952392,431240506003733254,3401374769463887456,23972838052339185,13962061634833331573,3183022519582003953,3680217983647814485,17560580453276685175,16275757381797969437,12546455834267098616,2161677103431283127,16275971798718341054,17805856256220573710,17357400141517532701,16101343999590661661,13230220136085418481,8338198377371507570,10913118512324142907,4284596561523306975,2157593069467704123,13218594731201361812,12948327874215477369,17523254535922851315,16100851471416524573,2159741962177869521,17428859218432221087,13110751411281272316,6939]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_62 : List (List Nat) := [[w0,w86,w8,w15,w69,w76],[w0,w86,w15,w69,w76],[w0,w8,w15,w69,w76,w401],[w291,w0,w8,w15,w69,w76],[w89,w0,w8,w15,w69,w76],[w89,w0,w15,w69,w76],[w0,w8,w3,w15,w69,w402]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_62 : LevelN true s14_T 6 s14_d_6_62 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 294 [2160495491926585779,3997210613634692081,1165851773683950515,16085084988646131762,17492957120917877250,3310993308778708509,206989858382733120,207042634910493943,13847999005335936826,17428785292989200172,17992917479557554032,4540437528279502893,206952406230487287,84990892410154483,2390841553138671479,1359862210277597047,4825492064071432052,16662038487825561515,17542948674386491185,17831887798558504912,8770649719551016733,3312844008704416119,16950207144279596913,17983892779092378153,8753216027508843549,3981232592344005017,1359967467169823415,1360000423508913657,16117142240085253020,15072981769822008066,18066043386999053211,3313168222906732061,3312884266569791473,10059206148216551186,813850124797497099,12732455721845834547,1011903331666758512,185311418]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_63 : List (List Nat) := [[w63,w130,w8,w15,w69],[w63,w403,w8,w15,w69],[w404,w63,w0,w8,w15,w69],[w63,w0,w8,w15,w69,w402],[w63,w0,w68,w8,w15,w69],[w232,w0,w8,w15,w69,w90],[w66,w0,w8,w15,w69,w90],[w0,w68,w8,w15,w69,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_63 : LevelN true s14_T 6 s14_d_6_63 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 242 [793194288300210144,12885050037559577406,12685280057372639712,12803930209783579360,13020384486852964356,12683458029197504992,1321620302987488,16191761039554032203,12734122224482563251,504597428418306228,14058832518886870795,16191216924341840946,16190512063703550880,1089320576856312576,12258247682349341444,4084959140578396986,8897708937105944576,12717021902879961099,792666567011401840,12732840388919503627,3119290162834618295,16071951792790244107,17487524632127911202,815764994311446506,3310345987004726046,13218311973017858674,3167632345051360]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_64 : List (List Nat) := [[w91,w0,w8,w15,w69,w90],[w405,w63,w0,w8,w15,w69],[w297,w0,w8,w3,w137,w15,w69],[w92,w297,w0,w8,w3,w15,w69],[w77,w0,w8,w3,w15,w69],[w92,w0,w151,w8,w3,w15,w69],[w77,w0,w151,w3,w15,w69],[w0,w151,w3,w137,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_64 : LevelN true s14_T 6 s14_d_6_64 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 199 [827390256797233840,813843048029095346,12685315573984152331,13447995534731116720,433508997328282112,13114494381782492102,264143376633869313,12733140146405278896,5425621135541191504,3874716235865470675,6138981508689295311,3098776762347831347,3675038473875017771,15768048477550636371,6637798714753495866,14624252467106083676,95580743134151344,1351380313321968385,1119953]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_65 : List (List Nat) := [[w92,w0,w151,w3,w15,w69],[w92,w273,w0,w3,w15,w69],[w92,w0,w8,w3,w97,w69],[w0,w110,w8,w3,w97,w15,w69],[w147,w0,w8,w3,w97,w15,w69],[w297,w0,w8,w15,w50,w69,w157],[w297,w0,w8,w137,w15,w69,w157],[w297,w0,w8,w15,w69,w157,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_65 : LevelN true s14_T 6 s14_d_6_65 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 159 [231716246259937968,3210375411482570759,15093581245829739201,3963927092383782614,14264274048928188169,12691706775784725599,13318186134644858883,12761715606212368568,13419385082250141923,15220392177538478080,6472529184274168281,3099898758622353819,459472758642809696,9489297917612318524,2512958212052223787,13688253948]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_66 : List (List Nat) := [[w92,w297,w0,w8,w15,w69,w157],[w305,w297,w0,w8,w15,w69,w157],[w297,w0,w8,w97,w15,w69],[w150,w0,w8,w15,w50,w69,w157],[w30,w150,w0,w8,w15,w69,w157],[w150,w0,w151,w8,w15,w69],[w150,w0,w151,w15,w69],[w150,w0,w8,w137,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_66 : LevelN true s14_T 6 s14_d_6_66 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 150 [1090679732365690664,403534423023718,12103852153286699,3099055712105070651,1959892671374507526,6918944039748117215,7349980296079553247,3316107332977614592,3124938147184685141,1953228728188272683,14752417975792492492,6115991776857280991,6774170304469019392,5993724580666736683,14732169369739255756,17956660418784387551,17320950180398211885,59441781294465837]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_67 : List (List Nat) := [[w150,w0,w8,w15,w69,w157,w152],[w92,w150,w0,w8,w15,w69,w157],[w305,w150,w0,w8,w15,w69,w157],[w150,w0,w8,w97,w15,w69],[w0,w151,w8,w15,w303,w69,w157],[w77,w0,w151,w8,w15,w69,w157],[w77,w0,w8,w15,w69,w157],[w0,w151,w8,w15,w69,w304,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_67 : LevelN true s14_T 6 s14_d_6_67 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 162 [16370014217452914694,12700959997241012959,11758318202505922561,2607004080201089759,193702074520384223,1037939698055936,194415509305821954,17312645225075756236,5779064156169704493,6125933789804751696,16088034291458715728,25989822072358210,5766226367971636531,3761314227951602828,14174153775338075035,9524540653546253813,6655374866650841823,23455904965166387]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_68 : List (List Nat) := [[w0,w151,w15,w50,w69,w157],[w30,w0,w151,w15,w69,w157],[w273,w0,w151,w15,w69],[w0,w151,w8,w15,w69,w157,w152],[w92,w0,w151,w8,w15,w69,w157],[w0,w151,w8,w97,w15,w69],[w0,w110,w151,w15,w69,w157],[w0,w151,w15,w303,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_68 : LevelN true s14_T 6 s14_d_6_68 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 288 [3665819232076058704,11173803776459520433,5815323569354264987,3458820602520081664,17992724949990053203,13067672828849669165,6720178971193063865,6189122309161223429,193702075906938193,17600875754243961089,3099005756974130221,16105913782940917563,16074883302232760130,12696585724523196498,12688098038590483955,17428946135815301890,16125132647114716615,4818662682648621890,6399369599198178809,8871516449742887835,13627315008464460699,373221731672707551,14546577525263389407,17381591046963344188,4157784657482693405,4168309844208725043,12875838655273892275,11185168319386333881,11181482620815645532,13075948328478498715,3697465948612983225]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_69 : List (List Nat) := [[w406,w0,w151,w15,w69,w157],[w77,w0,w151,w15,w69,w157],[w0,w151,w15,w69,w304,w157],[w0,w151,w137,w15,w69,w157],[w0,w151,w15,w69,w157,w152],[w92,w0,w151,w15,w69,w157],[w305,w0,w151,w15,w69,w157],[w0,w151,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_69 : LevelN true s14_T 6 s14_d_6_69 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 278 [12904908168646111920,4157723834872770041,11212558663752552091,6630799840791459123,16094930129214266368,3310922847628244530,16097322978812845124,14506902938178156370,17810336875050907077,11902441237331014445,16700805343721771743,3665714661841786162,1231471806029946648,2257111664926318396,8111877893712495297,8526122902107631728,445284054681719275,1726336547878743543,17575035274275977115,8270587121961562320,3312239226373697811,1852968563558526115,84163110594541356,1653121716144451057,3313297884605407967,7859185536679993765,3110582934112502448,14928028345508571904,6004107113074129336,5971662352342956239,14626656808271687160,4372943534064402476,3310922405984808091,39734]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_70 : List (List Nat) := [[w154,w8,w15,w69,w157],[w158,w8,w15,w69,w157],[w0,w155,w8,w15,w69,w157],[w30,w273,w0,w15,w69,w157],[w273,w0,w8,w97,w15,w69],[w273,w154,w15,w69,w157],[w273,w158,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_70 : LevelN true s14_T 6 s14_d_6_70 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 224 [13251103061357973504,3106944247762529778,16181735494785589983,2184578252727603247,1360217027139998688,6462665831956743680,282394241632482389,11336991393880670443,9668658709955232479,5776758250117655531,17994607302792650261,1853709919515416109,770879022001007363,3522864644513817311,18355180815815195775,3099233148270183981,11185458781451318016,4107334174747913131,4818617947817814955,16225062267720426173,1237129804699792049,1361712363000366345,16201187218832547920,18]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_71 : List (List Nat) := [[w273,w0,w15,w309,w69,w157],[w273,w0,w155,w15,w69,w157],[w273,w0,w15,w69,w157,w152],[w92,w273,w0,w15,w69,w157],[w273,w0,w97,w15,w69],[w299,w0,w8,w15,w69,w157],[w92,w0,w8,w97,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_71 : LevelN true s14_T 6 s14_d_6_71 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 272 [12694250650273952485,11212808782406595922,698223066449818081,6657129478358636976,4818743098959574427,2211807368829741838,16933793033531288350,1810093829456371179,32333825133598542,11175419772423309063,8606784682708119031,8264194466978923567,3321123733786161424,8585881756806223639,3310193787572236401,3313164310193875926,12386638375732084646,12694242082418778091,193702074519826434,13368950836271229696,3313627978998069946,9225647274411993895,3311192133569917876,16085762973879778482,12732873188509097554,577498694362312887,16085450747548929595,5971510409284779810,8277469568463724401,119792562]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_72 : List (List Nat) := [[w92,w0,w8,w97,w69],[w0,w110,w8,w97,w15,w69,w157],[w311,w0,w8,w15,w69,w157],[w147,w0,w8,w97,w15,w69,w157],[w286,w0,w8,w97,w15,w69],[w0,w8,w97,w15,w111,w69],[w119,w0,w8,w97,w15,w69],[w310,w0,w8,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_72 : LevelN true s14_T 6 s14_d_6_72 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 209 [4251648405673222658,8277488549120593694,7434868433579617779,13290931377855656418,6652858651880660522,11974500553158734572,8591466556150931613,14743442930522078011,3470924075645483443,12921636139213905821,12724689783842932170,16112474354224933634,10956684918435744370,195518693180666591,2159951195206246299,16112691091976925256,12334000276392557938,6564870697744785195,5129030093011376939,12321852637130468155,16607035170237936,2157289103482095024,11169097629192683764,12325836883593116207,2359536757671911211,3311415520323633840,3311978470721650776,103]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_73 : List (List Nat) := [[w0,w110,w8,w97,w15,w69],[w0,w8,w97,w15,w263,w69],[w311,w0,w8,w97,w15,w69],[w147,w0,w8,w97,w15,w69],[w204,w0,w8,w133,w15,w69],[w169,w0,w8,w133,w15,w69],[w0,w225,w8,w133,w15,w69],[w205,w0,w8,w133,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_73 : LevelN true s14_T 6 s14_d_6_73 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 238 [16091957367912727216,11173695723443977330,10677462433035692955,13749147176824095455,13383213450037178032,10965688097510179529,193825586739114719,1057109699169332011,12698844289868450715,3099526279603075763,12948037682972962859,11185705246132516275,13454980040013218527,12720186223007820218,3310333930379276986,3314291694539549640,2160249730167128710,12365665884330257256,795918512660634795,17635677086391217651,1948734866077251629,2157853250306579211,12733014117763374912,5479485643118653440,17361575303272680267,5497782380401339890,13110507056415055371,14308744484518813451,813231719604936500,8731901955834333963,10583193091010595619,16090037981287411896,3509624299733432978,16191765265340740786,78689459]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_74 : List (List Nat) := [[w128,w0,w8,w133,w15,w69],[w92,w0,w8,w133,w69],[w179,w407,w0,w8,w15,w69],[w0,w206,w3,w137,w15,w69],[w407,w408,w0,w8,w15,w69],[w409,w0,w8,w3,w137,w15,w69],[w409,w0,w8,w137,w15,w410,w69],[w411,w0,w8,w137,w15,w410,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_74 : LevelN true s14_T 6 s14_d_6_74 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 178 [5421273553444817980,13660226033205154527,794798192577464243,13020100829512709616,16191479355299573936,16697231441295182624,3310798695553537521,16077329032496745257,1043460881598429586,2351706431734396850,5166327490775428610,7740480581615552432,12762799880812360043,12759097326943021842,5205214455655739670,8882359775597305364,4909505236066040367,684792335181548292,793926619955413228,1770160]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_75 : List (List Nat) := [[w92,w0,w276,w8,w3,w15,w69],[w106,w107,w0,w8,w15,w69],[w92,w0,w412,w3,w15,w69],[w92,w0,w277,w8,w3,w15,w69],[w92,w0,w277,w3,w15,w69],[w92,w413,w0,w8,w3,w15,w69],[w128,w385,w0,w8,w15,w69],[w92,w414,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_75 : LevelN true s14_T 6 s14_d_6_75 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 154 [12258228653899483990,8320807304673735135,5899616497599738482,14296872930710069795,10570712673277793563,13551643315729972241,3112985059952119825,13144810708089396474,12877879528215243574,8554235179767327538,3728007424041412279,2821354580816738480,12750379162058339824,7735125911468647602,9]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_76 : List (List Nat) := [[w128,w415,w0,w8,w15,w69],[w92,w324,w0,w8,w3,w15,w69],[w92,w0,w325,w3,w15,w69],[w92,w0,w127,w8,w3,w15,w69],[w92,w0,w127,w3,w15,w69],[w128,w92,w0,w326,w8,w15,w69],[w128,w92,w324,w0,w8,w15,w69],[w128,w92,w0,w8,w325,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_76 : LevelN true s14_T 6 s14_d_6_76 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 148 [13110021565690458224,13151322674241347659,12721297547318177792,10378274410800939698,1232965701814299665,3714110906852446636,13969933553431869984,3707459940159007489,15615904962947776624,3182930229107151560,11736129031579184247,12828226061651815921,3311450706757607168,12351735477366628442,17441077713089902508,12949173533696555565,4]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_77 : List (List Nat) := [[w128,w92,w0,w325,w15,w69],[w128,w92,w0,w127,w8,w15,w69],[w128,w92,w0,w127,w15,w69],[w128,w92,w0,w8,w97,w69],[w128,w92,w0,w8,w15,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_77 : LevelN true s14_T 6 s14_d_6_77 := levelStep_fast (nl := 537) (nx := s14_x_5) (decHints s14_P 155 [3313628388981176695,13188557358460008346,11736230319228318900,3799269032692690427,13736787941600436959,13969949631216822048,1886431512373359298,9197158771105914743,14351969750405033463,13218543052902579314,5345200093290506105,15721493976015940471,3111409496333722335,16406617527681484576,16102533270762468529,3313179783942075298,13189686505362126762,2812252205961915888,12683175248580882983,3161349522464240]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_6 : List (List Nat) := ((((((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3)) ++ ((s14_d_6_4 ++ s14_d_6_5) ++ (s14_d_6_6 ++ (s14_d_6_7 ++ s14_d_6_8)))) ++ (((s14_d_6_9 ++ s14_d_6_10) ++ (s14_d_6_11 ++ (s14_d_6_12 ++ s14_d_6_13))) ++ ((s14_d_6_14 ++ s14_d_6_15) ++ (s14_d_6_16 ++ (s14_d_6_17 ++ s14_d_6_18))))) ++ ((((s14_d_6_19 ++ s14_d_6_20) ++ (s14_d_6_21 ++ (s14_d_6_22 ++ s14_d_6_23))) ++ ((s14_d_6_24 ++ s14_d_6_25) ++ (s14_d_6_26 ++ (s14_d_6_27 ++ s14_d_6_28)))) ++ (((s14_d_6_29 ++ s14_d_6_30) ++ (s14_d_6_31 ++ (s14_d_6_32 ++ s14_d_6_33))) ++ ((s14_d_6_34 ++ s14_d_6_35) ++ (s14_d_6_36 ++ (s14_d_6_37 ++ s14_d_6_38)))))) ++ (((((s14_d_6_39 ++ s14_d_6_40) ++ (s14_d_6_41 ++ s14_d_6_42)) ++ ((s14_d_6_43 ++ s14_d_6_44) ++ (s14_d_6_45 ++ (s14_d_6_46 ++ s14_d_6_47)))) ++ (((s14_d_6_48 ++ s14_d_6_49) ++ (s14_d_6_50 ++ (s14_d_6_51 ++ s14_d_6_52))) ++ ((s14_d_6_53 ++ s14_d_6_54) ++ (s14_d_6_55 ++ (s14_d_6_56 ++ s14_d_6_57))))) ++ ((((s14_d_6_58 ++ s14_d_6_59) ++ (s14_d_6_60 ++ (s14_d_6_61 ++ s14_d_6_62))) ++ ((s14_d_6_63 ++ s14_d_6_64) ++ (s14_d_6_65 ++ (s14_d_6_66 ++ s14_d_6_67)))) ++ (((s14_d_6_68 ++ s14_d_6_69) ++ (s14_d_6_70 ++ (s14_d_6_71 ++ s14_d_6_72))) ++ ((s14_d_6_73 ++ s14_d_6_74) ++ (s14_d_6_75 ++ (s14_d_6_76 ++ s14_d_6_77)))))))
set_option maxRecDepth 16384 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) (LevelN_append s14_l_6_2 s14_l_6_3)) (LevelN_append (LevelN_append s14_l_6_4 s14_l_6_5) (LevelN_append s14_l_6_6 (LevelN_append s14_l_6_7 s14_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_9 s14_l_6_10) (LevelN_append s14_l_6_11 (LevelN_append s14_l_6_12 s14_l_6_13))) (LevelN_append (LevelN_append s14_l_6_14 s14_l_6_15) (LevelN_append s14_l_6_16 (LevelN_append s14_l_6_17 s14_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_19 s14_l_6_20) (LevelN_append s14_l_6_21 (LevelN_append s14_l_6_22 s14_l_6_23))) (LevelN_append (LevelN_append s14_l_6_24 s14_l_6_25) (LevelN_append s14_l_6_26 (LevelN_append s14_l_6_27 s14_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_29 s14_l_6_30) (LevelN_append s14_l_6_31 (LevelN_append s14_l_6_32 s14_l_6_33))) (LevelN_append (LevelN_append s14_l_6_34 s14_l_6_35) (LevelN_append s14_l_6_36 (LevelN_append s14_l_6_37 s14_l_6_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_39 s14_l_6_40) (LevelN_append s14_l_6_41 s14_l_6_42)) (LevelN_append (LevelN_append s14_l_6_43 s14_l_6_44) (LevelN_append s14_l_6_45 (LevelN_append s14_l_6_46 s14_l_6_47)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_48 s14_l_6_49) (LevelN_append s14_l_6_50 (LevelN_append s14_l_6_51 s14_l_6_52))) (LevelN_append (LevelN_append s14_l_6_53 s14_l_6_54) (LevelN_append s14_l_6_55 (LevelN_append s14_l_6_56 s14_l_6_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_58 s14_l_6_59) (LevelN_append s14_l_6_60 (LevelN_append s14_l_6_61 s14_l_6_62))) (LevelN_append (LevelN_append s14_l_6_63 s14_l_6_64) (LevelN_append s14_l_6_65 (LevelN_append s14_l_6_66 s14_l_6_67)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_68 s14_l_6_69) (LevelN_append s14_l_6_70 (LevelN_append s14_l_6_71 s14_l_6_72))) (LevelN_append (LevelN_append s14_l_6_73 s14_l_6_74) (LevelN_append s14_l_6_75 (LevelN_append s14_l_6_76 s14_l_6_77)))))))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 610 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w329,w0,w8,w3,w15,w69],[w67,w4,w0,w8,w3,w15,w69],[w67,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 171 [30399859596997344,7939898783247151856,7826249014181037855,3489171241072368796,17852618582296806758,17429102416795533650,2591476202280710305,14064182207986802224,7133885198885733366,590499880274152092,3450309542070796032,43978279235897286,3688452230614282348,18425346971631629212,3981019343680357297,14324198619726709744,10261494]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w416,w0,w8,w3,w15,w69],[w4,w0,w8,w3,w15,w69,w94],[w0,w8,w3,w15,w69,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 193 [9808283291940295392,4616047918662197728,4747112101183498976,3458797775219597342,1158516515288445664,3317533380432494852,17429938754756065855,16154635336269640627,11301215160216248369,1093815062328100143,10016023200771448579,17514834512347271174,14629647887962935690,216330279358391121,11165330515613979023,10064121301812937472,13441935351351644043,2735694584]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w333,w0,w8,w3,w15,w69],[w173,w4,w0,w8,w3,w15,w69],[w173,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 194 [11574251604454421216,1369936513416086768,3882156217741685011,12686643380412451600,3314944344202485260,16146214355411407617,16145932498437795874,1238790270360778994,5063172795647729155,9517324633973195782,5351481990069989440,2315463740270445130,1301821854260150274,18579556681245726,1163163047569140]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w4,w8,w3,w12,w15,w69],[w13,w4,w8,w3,w15,w69],[w4,w17,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 135 [16157191986590254592,16156367772307350358,10330705105023000625,1005551371505520394,360296766417404069,9237692939315679134,3330745275003208416,17856085342218817359,4403968526365260819,16163419221020157152,14324741917855712969,13528740419567274441,7782325013541078015,10251420]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w21,w4,w8,w3,w15,w69],[w4,w8,w3,w15,w69,w191],[w195,w4,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 184 [15377074487492415356,8033401389544759404,764536641770277733,4751993531247232714,14324201945505734400,17464954742065462486,7999553386997378113,11271555955196641782,17582685164695062118,17424708549523804323,1233211251439554950,921920044784538463,6845954050941939483,17365985723520971188,18209862470235614976,8056382615990886400,2163080274933231630,1286655374940822459,1221590270511961585,1466236]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w4,w0,w19,w3,w15,w69],[w102,w4,w0,w3,w15,w69],[w4,w0,w178,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 211 [16385119820702879539,3905504004401243044,7826302243274896926,4448918407736965996,3945965846809242686,14539530302527833331,10116586748937827280,5809385206101980565,5697454453783978837,4120666703984267577,14047127926485052556,14095259895296739695,13912040599727118024,14642102756131129033,10012400766446428467,12962311025082839347,18280416541909892539,3680339415904533459,16360505533941101331,13164324293920799474,22]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w73,w4,w0,w3,w15,w69],[w4,w0,w8,w20,w15,w69],[w63,w4,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 211 [13117873382171282444,5819583969066337884,6148312810111986444,3743453852437001107,3567682011034229535,14119281763578769180,6875572926489258859,2033007235492606403,12759998731527132063,3473260695123924662,10318317133542666371,3675837809298649856,1947456853167047472,16387594304038570607,14065844391411455218,17294670284141808070,45223042144919641,144116901768281964,3218272353649360,3295213723315717827,44029515453297363]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w4,w0,w8,w15,w69,w157],[w179,w4,w0,w8,w15,w69],[w4,w0,w8,w3,w137,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 211 [594193691673912032,175431341774638878,16160586748318844286,5953502930594189110,1319432581645446993,590877549620376816,11479166587592979203,12716814061645405702,1446510553412882231,1948299828122419483,3683732356270327663,13927928378760360241,14105469062843824633,216699584263749811,2102977387200528641,16498390850947062447,7812725078823931279,135508262946943457,1639610896705852161,1120705]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w92,w4,w0,w8,w3,w15,w69],[w0,w8,w208,w3,w15,w69],[w0,w8,w417,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 253 [5978724493784383627,7538849857562224175,6859944652069089483,11284913664198378297,13887052520067960593,17623701089573054150,1091231174376786868,7812641394144637208,12862117882882292847,11247633575488964278,18117899248727732636,7040980451346246331,13505088114935162555,6608352475461252442,12694390957023785205,13528737156978542850,17489464655806960669,1085818282683052433,7351107512882532855,7369619785348900356,1519138390548956772,6558446419963102485,6135209617816830980,132398629]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_9 : List (List Nat) := [[w209,w0,w8,w3,w15,w69],[w0,w8,w37,w20,w15,w69],[w63,w0,w8,w37,w15,w69],[w0,w8,w37,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_9 : LevelN true s14_T 7 s14_d_7_9 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 267 [1445749287036249601,1270474532268806168,13502273893419783509,5859554089089723318,13342945209354637649,4483776649134979570,10583941876244657049,9481083902009467801,8140943491704828393,13371920253883423130,2265586287526082866,3110582942747881721,691596297090321152,3242674379997437739,8138051990797884160,5452733268973257136,18035669604304729871,5416505597832247920,5445405069524908959,6944656549320066304,17678036098847400032,5860683215545914789,16080979971373280085,159509493321473]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_10 : List (List Nat) := [[w179,w0,w8,w37,w15,w69],[w92,w0,w8,w37,w3,w15,w69],[w4,w0,w8,w3,w15,w69],[w0,w8,w1,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_10 : LevelN true s14_T 7 s14_d_7_10 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 207 [10484680661323269315,1554024574666346387,5508171457012949275,4688664028763520481,12778137548037898977,2157807328103095064,1239246503763022609,12889650752138450703,17586910220707269392,3314956154200203153,7785045901116835846,14845272021574807552,7805674065738006636,13908063441241052465,3314863388269483721,13042524645864157227,16094547103105212255,17705251117276529425,360594194501833]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_11 : List (List Nat) := [[w0,w8,w338,w3,w15,w69],[w0,w8,w3,w15,w69,w340],[w0,w8,w418,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_11 : LevelN true s14_T 7 s14_d_7_11 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 255 [48923937030037424,17316604509419513103,672634851222622439,1537963148858207312,6561656698446782389,7493919113842000009,17299750095617587521,1158849921251277083,1004414926998999301,6989693274575405081,1536102480777138177,2159980788715966785,76844528865153185,5625004834121908353,4611973119980502810,18016606894833670,5914633777178825796,6558376051218923857,10314124592956416,2179817262423343648]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_12 : List (List Nat) := [[w5,w0,w19,w3,w15,w69],[w5,w0,w178,w3,w15,w69],[w5,w0,w8,w20,w15,w69],[w63,w5,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_12 : LevelN true s14_T 7 s14_d_7_12 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 254 [3889867157457842995,2400741499809420795,13491588023350684595,2175726644622253533,15947513535844652373,17564353006287257555,1373902519202337053,1251172974960121105,6995812147000606485,2142512531312955891,3843242968149516270,1305468981502550495,16112076308887046113,11578148847724593697,2995070902307148025,995348913516157232,15947513337743519771,2695522043246995,1143258554898177939,6557245600976211413,3124940834475121120,2157224569144909824,12420367931355955377,16090043105798305039,5836054556615946529,75]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_13 : List (List Nat) := [[w5,w0,w8,w15,w69,w157],[w179,w5,w0,w8,w15,w69],[w92,w5,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_13 : LevelN true s14_T 7 s14_d_7_13 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 180 [125819330427376352,17501088405155479808,1287846838466011677,17302288671706263132,16075906733471461917,3319215601965602849,1288190150861248825,3166447285983777043,79690473568997696,2094700565828317405,6332193531101390,16130517024707249760,1238502137630636577,1245237264866087389,1243297310165781771,5833585651644045327,18731281]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_14 : List (List Nat) := [[w0,w80,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w229],[w0,w419,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_14 : LevelN true s14_T 7 s14_d_7_14 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 245 [18117052585868683837,7411911500563363531,3721058355623278283,2159025784242580355,2161202116371018946,15870179393611743218,16086070598235798835,16081003874499805745,15979847574213309233,1973528143244030931,1614740995853741238,1374463285315286368,17532798471614173489,12786596695260226333,13272551333686353394,2157659125875180290,17563910628579598243,4633276466910882401,2477461613367308630,6054076242517567014,9529693434882036820,5035418430716134472,542304780574]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_15 : List (List Nat) := [[w13,w11,w8,w3,w15,w69],[w11,w17,w8,w3,w15,w69],[w195,w11,w8,w3,w15,w69],[w11,w0,w8,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_15 : LevelN true s14_T 7 s14_d_7_15 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 250 [12875903499070800787,1957660325698018049,7161677131582824448,3099368260595023923,16857977120903524403,6917689555192877279,14638455424903682816,3098682497440951478,1022844722187993776,15914800907860827099,13852258796866091837,414079892684750093,5787408172368911421,17437286857840459963,12683825428023737776,12976782881235869537,11464807972882550785,17415612180152195855,16398504728924721178,15220542357633164161,3702836248732442099,15869870684578702115,3152011488286088156,4457505021369638707,220]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_16 : List (List Nat) := [[w63,w11,w0,w8,w15,w69],[w11,w0,w8,w15,w69,w157],[w179,w11,w0,w8,w15,w69],[w11,w0,w8,w3,w137,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_16 : LevelN true s14_T 7 s14_d_7_16 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 308 [12104192798436096,230575491808690219,3106123831824211755,15184513810924830763,2500258050149102131,991865234646571776,3582753153121004315,15979847707278889948,7366594178003066307,7386780757931531766,23925559346095686,788242112363069189,5859556206178230278,4746725773829735091,3653175805852199705,3801940544888261683,4269939379928249164,5511054971387318627,10600896559524475771,17415730994168992588,12805071963518946395,8934512607733291761,6968128280849346833,15294612912037302116,17370771839122660003,7904105512775573344,1527020171130125629,15064889560784907024,287162643]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_17 : List (List Nat) := [[w92,w11,w0,w8,w3,w15,w69],[w0,w122,w8,w3,w15,w69],[w0,w19,w8,w3,w12,w15,w69],[w102,w0,w8,w3,w12,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_17 : LevelN true s14_T 7 s14_d_7_17 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 297 [13799302703814436491,9292855735406781987,17308446202388623462,1085891822912450715,11805008540059350728,5240136404752142250,4461369649599027215,16086080587981918013,9655750370633972033,6945360304157001216,9633727942710288480,17528877393041924915,3869120237462037789,12993411789463084846,3870193361210421301,7286257265149287920,3746206772164845791,9224225821291166475,4125220099587047907,11336495823897621387,4301971130051245051,18001342539884633501,12731686482029417757,5767239034615105920,11004883948721785088,834178096894267871,3827485478770051932,11077712360225740085,2158103128950819164,5899535285542570709,3421708062]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_18 : List (List Nat) := [[w0,w178,w8,w3,w12,w15,w69],[w0,w8,w3,w12,w15,w69,w258],[w284,w0,w8,w3,w12,w15,w69],[w73,w0,w8,w3,w12,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_18 : LevelN true s14_T 7 s14_d_7_18 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 278 [4301838496134553696,14694458314471470,806995483947905028,10603195348361982751,3549106115125776179,17586340710755023807,17586349901706163008,10390711109193844253,4085700905476382816,9262085341099635177,5240136676113313936,10400377589467052427,3487478469242911728,3459102304411617331,7052367684192760064,3698391956563310904,16085749290457839795,327567555356141921,9871900869627831913,2161667349341100376,2032168096582646182,17983774895405348595,10751575680564304194,18203489818652552181,2161662933344254460,1238]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_19 : List (List Nat) := [[w0,w8,w3,w100,w15,w69],[w0,w8,w3,w420,w15,w69],[w101,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_19 : LevelN true s14_T 7 s14_d_7_19 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 260 [12686375222593886448,7351669573063974917,17705251088805617760,17734598756205323805,16082900396427391477,14958176144823418193,12684488408447288753,1034420930269476277,512831881007707568,3238776285012294068,3598574503437923483,37785842470821643,1153315157156323462,589481037266179140,6557904065186257728,5351472644287907248,605839711117771338,2158784795492956336,12707750810312094567,16116335831321381765,479899306956814193,434034804945390774,17705251087838503014,18325673605419996445,15401573913423726109,15052630868125309710,228198243430414]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_20 : List (List Nat) := [[w0,w8,w3,w12,w137,w15,w69],[w92,w0,w8,w3,w12,w15,w69],[w0,w10,w8,w3,w15,w69],[w0,w8,w3,w185,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_20 : LevelN true s14_T 7 s14_d_7_20 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 297 [1011968563182894671,4329456636028280928,14412574904673712433,307316539790377102,824686115640557628,11802323967436340228,814460230979830730,4148666691318680334,14955200369631725645,4362625409016856610,10019187012267870987,10022288041316257291,13309501070095888881,5240136678394426584,7169822418327505803,1946399854799356672,602074982433620400,8205341067734178590,411009804994032700,16095365275212536606,12707850853545262705,17974112365287847349,124850685393963037,828692019776854811,12689736422301743114,5887079215565314817,12992615595539280667,9633905351352393213,1971269319705757723,13093565067352365824,1961350561665850881,198251584484366]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_21 : List (List Nat) := [[w0,w8,w3,w15,w69,w186],[w0,w8,w3,w421,w15,w69],[w13,w102,w0,w8,w3,w15,w69],[w13,w0,w8,w3,w15,w69,w258]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_21 : LevelN true s14_T 7 s14_d_7_21 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 293 [409829428766165232,12682611546948043184,12683744154793129985,13006923332007624117,5887079203177281725,6558842063877681947,602075091389055067,7502416471881266608,8655339820997905291,16145424320592722459,288265699648889986,16236624908729188672,37300224376974913,307370973879534171,136233898564273216,12733181416678431493,1463575718545020208,676022149039030751,17981627805942722736,6632458179547269149,14252095878034305209,3842471635507761045,13309289315682531723,1986562769726509128,1987782921315463987,578880471143364787,219237364911]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_22 : List (List Nat) := [[w13,w73,w0,w8,w3,w15,w69],[w13,w0,w8,w3,w137,w15,w69],[w92,w13,w0,w8,w3,w15,w69],[w257,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_22 : LevelN true s14_T 7 s14_d_7_22 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 274 [3699021617566953552,11515266500894479763,14231901774207197948,687238788119171151,4287953558765603072,11041133260121780675,837616520245361115,271288490553064459,12699026958422317828,7502421131369104449,14105480955319350332,270366856454734014,15618135803522223816,2308289116446449844,459367306707382811,10052043922584975763,12718692089112431420,5240136374801708248,5695731413335798079,10037832574897233396,45145207100607243,15250212411003504688,3459946752992293939,12743783766157034240,3805316548549149501,3744776007657205806,59120665552]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_23 : List (List Nat) := [[w422,w0,w8,w3,w15,w69],[w17,w0,w8,w3,w15,w69,w121],[w0,w8,w3,w15,w69,w121],[w106,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_23 : LevelN true s14_T 7 s14_d_7_23 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 219 [41059139489387744,9016553162604552,16149941532047375876,16202559133962879045,147968160325042386,13671716947016852030,15173154210108391357,11592496201812799488,2161077854760075430,39160209626816739,15159855667341008930,10055166679901065224,10041089780455783858,14380520648078211253,10511122310197465296,10016155863336483000,2364620758217203720,9236883208872814778,12889316428745835232,12852467098642984461,16286616445814582200,1]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_24 : List (List Nat) := [[w423,w17,w0,w8,w3,w15,w69],[w423,w0,w8,w3,w15,w69],[w17,w424,w8,w3,w15,w69],[w425,w17,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_24 : LevelN true s14_T 7 s14_d_7_24 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 217 [3436987595289005314,16152906567268884667,2162290780453842962,11538820388840546523,9517324633446048868,5352044940023410752,144728719877866058,2458475980727255104,297769757355286560,2305886854924247200,152570477289518816,15267768289523524126,2747760951119192672,7052877868327512682,16292616193477582950,8479580241396231]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_25 : List (List Nat) := [[w17,w0,w8,w3,w15,w69,w258],[w73,w17,w0,w8,w3,w15,w69],[w17,w0,w8,w15,w69,w157],[w179,w17,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_25 : LevelN true s14_T 7 s14_d_7_25 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 253 [12919969554374832930,12702605834343626936,2161654911120833295,12691947641072516025,2502642107604665871,13659945199675627474,6610081926945442560,10456257299067392,147348989252777504,2030607361306046976,4598108378341143027,2072781392485434075,2175165718011716347,9358198573214393019,4611836780101001231,16151843657626417888,16153510890356990899,16211021251316147123,579821955314616243,13767223406487080719,1099232707342576,8879885711284637307,11033242469968935707,17415449471361374960,12835288762715896667,2196397336469381607]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_26 : List (List Nat) := [[w355,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w190],[w0,w426,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_26 : LevelN true s14_T 7 s14_d_7_26 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 229 [3474586924292154883,17528973171996244016,7162472057336433181,16387392585167453027,7795222576328750790,7826249219611680563,7042704562694618268,7389111911497192987,1992238518375948322,13308802251005569835,16084805678625054504,12852476338176218273,1956429067747728882,15142740231223706296,7379746723496549669,13122189011299116548,6072090650120184417,9529693434882036820,5035418430716133448,285586219550]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_27 : List (List Nat) := [[w21,w424,w8,w3,w15,w69],[w21,w0,w178,w8,w3,w15,w69],[w21,w0,w8,w3,w15,w69,w258],[w284,w21,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_27 : LevelN true s14_T 7 s14_d_7_27 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 255 [1945669139711796690,16077888062337736704,7106858341466376097,2450529814939966310,16080038999541948960,6868234847285045409,13489423555514063697,15975998535925768770,13534410601418921468,12295426975459356704,3319118781080526626,4087213703453093810,8966585806570683867,18134339833697752661,2161640006904634363,2463384314175686330,12685472597710699901,1613409883512274176,7359709062281048444,3134613663785718,5990488974528527627,13023208614108656437,2174027764817807544,16139245182197627899,177]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_28 : List (List Nat) := [[w73,w21,w0,w8,w3,w15,w69],[w21,w0,w8,w15,w69,w157],[w179,w21,w0,w8,w15,w69],[w195,w424,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_28 : LevelN true s14_T 7 s14_d_7_28 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 236 [7084814988207727973,9016964975325241862,3072047630418379275,11664101686592385838,12628696083812121649,17501792977212014518,16586246918715967757,7376896370524182099,13122933392488636895,12683930981038976770,4278419830792544771,3110632339918025246,4268005339144334080,9273388511751011099,1953167075263060812,1953223561850854155,1951396861151602614,7646533498407335859,13958000425140624204,13025011450823291316,2161061375926317601,193100630148493835,2166759503638487104,532182384902628]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_29 : List (List Nat) := [[w195,w0,w8,w3,w15,w69],[w358,w0,w8,w3,w15,w69],[w424,w0,w8,w427,w15,w69],[w0,w8,w427,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_29 : LevelN true s14_T 7 s14_d_7_29 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 210 [36838588138148832,915040377328672928,293087063884825790,5836737839707316461,11615206879949676641,72132435208573345,8799468180074586128,4905033590435283216,304870316947227665,1152943358492279057,432380749136560128,136266968033395374,3316344780795174402,2439561239865984518,6558842736482718017,4545157904388]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_30 : List (List Nat) := [[w428,w424,w0,w8,w15,w69],[w429,w0,w8,w3,w15,w69],[w424,w8,w3,w15,w69,w191],[w424,w0,w8,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_30 : LevelN true s14_T 7 s14_d_7_30 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 247 [5621721599394033664,9007246499446785,16437595344793136644,2672062982244671493,2293238195062814,4471423588966244964,1234268714549911554,2324422565894897938,90146777627639842,14646944467865829440,7832074499565558911,12701347501337354518,2162332974008501761,17449200200963985106,2452353079756054322,121626884003736074,2459002445502750747,1655981330345755,2018]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_31 : List (List Nat) := [[w63,w424,w0,w8,w15,w69],[w424,w0,w8,w15,w69,w157],[w179,w424,w0,w8,w15,w69],[w0,w19,w8,w3,w15,w69,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_31 : LevelN true s14_T 7 s14_d_7_31 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 208 [11386700748988216032,12816963076714668034,2801274161354899459,1475587052798464,1688987303084033,1576330248759849439,3315214355502588958,12803904293567656964,4678468019278700801,2628703278251393044,1964167717904778308,13116177442078475268,1995581846813340125,13309281606450225681,18070239847498232648,3836419416504007655,18064464827521951733,15712387348170521373,12303264]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_32 : List (List Nat) := [[w102,w0,w8,w3,w15,w69,w191],[w0,w178,w8,w3,w15,w69,w191],[w0,w8,w3,w15,w69,w191,w258],[w284,w0,w8,w3,w15,w69,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_32 : LevelN true s14_T 7 s14_d_7_32 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 264 [77065998084498960,7355808935633031600,2031082878798861669,17370704690695510383,940497307113217986,15712233761990773521,2140975665586745760,306559560133451071,2612318973829267499,2161535266015130079,4445409353458913036,1095517326480053525,4920380578474499620,4702146552536358672,15295654890112415921,12903160506694826168,13970037470232546104,10021091208189872932,1586680310692678417,1153401170872918278,1612665043204252043,6019927390666077246,17564305803426206033,52656209504886720]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_33 : List (List Nat) := [[w73,w0,w8,w3,w15,w69,w191],[w0,w96,w8,w3,w15,w69],[w0,w96,w3,w15,w69],[w267,w0,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_33 : LevelN true s14_T 7 s14_d_7_33 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 249 [4905682362140354112,4918566592963674800,12988684099436665819,12615730726139937869,1365194409532726774,2665075187398745588,7149007107717444654,7761597043363466006,4048789082919582561,3401373038547712563,1383470620619378736,16074225244316056079,16081853724709032641,1085705936941816769,1973540591494766074,16387674128868404406,17511952396517089522,17488370139844021277,2158100660903677213,15122983042791975725,14506319480933949684,10471255843823208784,10865885658397499830,1644340717204918751,12761180302409326379,27074047]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_34 : List (List Nat) := [[w0,w8,w20,w15,w69,w191],[w63,w0,w8,w15,w69,w191],[w0,w8,w15,w69,w191,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_34 : LevelN true s14_T 7 s14_d_7_34 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 216 [1955039593321099035,2453650474073698738,2157702625717965325,2157709222936648700,12474392290415811421,12806001051730844443,3157550121040420385,2012294989930934714,17487492862928138976,3125912139779357,194129892033432363,2453668086994180866,13529340132057461261,3110609839580847602,948885298570275629,452033284716305314,12695189969906458726,17384213055452610562,13970000850521766941,16097385028724580204,4765981653429565393,2157984752422690294,7039608903221051629,8789512]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_35 : List (List Nat) := [[w179,w0,w8,w15,w69,w191],[w0,w8,w3,w137,w15,w69,w191],[w92,w0,w8,w3,w15,w69,w191],[w0,w8,w3,w104,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_35 : LevelN true s14_T 7 s14_d_7_35 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 300 [8192354602355635399,8510536460214673947,1295050638459624312,13205033821509720908,4689393022157139521,1240479107837440795,2157703755830779675,2012396215353192974,1233500379331715089,4819200275154670612,811811223545523008,6728646416794389308,7358988394940220482,2313472666722050086,7108544992876176048,4939114538100302502,2159684661694476564,2173499053224538445,12829983638167456523,14666862972045762040,15428032411636297071,2765885328901432992,16076490758968232802,3810572311096931041,2157801611367670239,1946320415731343180,3157550061145752248,13677958919628173746,940586457805757937,2157801613862298079,542]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_36 : List (List Nat) := [[w424,w0,w8,w3,w15,w69],[w0,w270,w8,w3,w15,w69],[w195,w0,w8,w3,w194,w15,w69],[w0,w8,w3,w194,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_36 : LevelN true s14_T 7 s14_d_7_36 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 252 [409828116114985952,432381438478813214,136266968033395374,3460189489010597378,15784887093622214662,4049264393228193200,14642354547368540723,17379728722549231971,3680313778392632861,4314975116306804784,144146944526315779,16149908960307949787,13482566095209521393,4615593541024685569,12744033491382650507,46672113127418877,9363582176006098946,16084541731579109120,18311058141780729569,17296217236851258075,1089290730089766273,15409666321480022047,17428690667527626997,34]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_37 : List (List Nat) := [[w195,w425,w8,w3,w15,w69],[w195,w102,w0,w8,w3,w15,w69],[w195,w0,w8,w3,w15,w69,w258],[w195,w73,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_37 : LevelN true s14_T 7 s14_d_7_37 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 254 [16145423115105541620,438085297958421026,16212976251898840068,307375210592607810,1175190952365851108,2157746855979603216,6749309294943669134,76842766543421915,16425063527145476528,1573393520849170705,16275754745435603998,18311057916583185209,12793324686951907723,12781321365412856092,121905847029994524,17643714798953815809,6130950439807749149,7207126226198920241,1963569729926874827,1249169575369778413,2468328915292409268,68]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_38 : List (List Nat) := [[w195,w0,w8,w20,w15,w69],[w195,w63,w0,w8,w15,w69],[w195,w0,w8,w15,w69,w157],[w195,w179,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_38 : LevelN true s14_T 7 s14_d_7_38 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 238 [258949323196400160,11699516323012730584,2015061826674187680,12691173444008145328,16055809976151683585,2990263871176298942,3373678745837445120,784153001280135214,15555480393498626560,16179170530905944078,2323728927301844775,53513162209878062,9250394673447437232,16161132125471408864,2469063590843391171,8647172066525699844,1157759647968768237,2159388589307134907,15109606554517757918,15145279795345936510,1946104734181957118,1964052398469153199,18617210391108532]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_39 : List (List Nat) := [[w195,w0,w8,w3,w137,w15,w69],[w195,w92,w0,w8,w3,w15,w69],[w374,w0,w8,w3,w15,w69],[w0,w8,w375,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_39 : LevelN true s14_T 7 s14_d_7_39 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 242 [2157421874843345220,77793688924771503,4630845301774566918,2612725784639259056,5054914594414396484,10055143572928272564,12894332574161838603,2454948881208057896,7345973808083299611,2468502634534486703,1159701531409145876,1517784654786271248,13526058138044077121,3666318298989683309,16082955926630580705,6944622180665740273,17365980632632550112,2158829582594199325,4649324519176384735,1058]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_40 : List (List Nat) := [[w430,w0,w8,w3,w15,w69],[w425,w0,w19,w8,w3,w15,w69],[w425,w0,w8,w20,w15,w69],[w63,w425,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_40 : LevelN true s14_T 7 s14_d_7_40 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 253 [2172165567331559074,317055334854296200,1973058320780796578,3103461893740848678,2611564490446213409,1591473898982229022,6896437315499391916,797646336673518353,2458321108518218259,4688722208382630673,12835560346213225489,17416026840357216801,3038278455987990301,2169364723464543022,16078046385166989026,5417268167806291953,3106956123368530608,2462327561940816418,2450433508938754602,191452497838624]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_41 : List (List Nat) := [[w425,w0,w8,w15,w69,w157],[w179,w425,w0,w8,w15,w69],[w2,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_41 : LevelN true s14_T 7 s14_d_7_41 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 172 [7377941164140680166,435074411081891842,16158922472498946566,1153679361271143953,12978041664020028993,1275860930759089985,4918410481263436318,4775984371368805441,16231451225384673604,16177035966599421505,3098479501263241346,3098524638758584320,6774263852603618528,1100282839299]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_42 : List (List Nat) := [[w0,w8,w3,w431,w15,w69],[w0,w8,w3,w432,w15,w69],[w433,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_42 : LevelN true s14_T 7 s14_d_7_42 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 248 [794375187475738704,6174438778773111472,6128085418484925859,37629721254252881,1564349984055450459,3745644766469404080,4890927131639460161,6562874963656065030,5859610913367397632,5207766458437027156,4612911998322454536,4611726307976544324,9621114872278351902,1375867347076124993,3111425514049444378,1519138046073701040,6558842177056757013,528865384140801]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_43 : List (List Nat) := [[w92,w0,w8,w3,w6,w15,w69],[w379,w0,w8,w3,w15,w69],[w0,w8,w3,w381,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_43 : LevelN true s14_T 7 s14_d_7_43 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 207 [12720501901456683440,1297054289994940424,9291225110760435986,12761148355191378097,2162027649601641135,16166515321870484744,3098479501263241345,4120846299016740864,206894407365507385,13669661672339393,12683983758396293211,6558844902040580096,3722651293304198576,619345638157650699,409837854064149936,5268658902043518384,17346123354803809785,12370277158812]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_44 : List (List Nat) := [[w0,w8,w3,w15,w69,w434],[w0,w8,w3,w435,w15,w69],[w7,w0,w8,w3,w137,w15,w69],[w92,w7,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_44 : LevelN true s14_T 7 s14_d_7_44 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 295 [12694249871805263888,6586796380978686722,3544635346277961744,6558842589369873688,12754335984144199681,3312706182430361989,16145424320738994512,1442279988383450691,16236748055105306715,5207766458435706433,4612911998322454536,4611726307976544324,797187659067767838,14141585443506094353,12748630895395404451,9228021962227364097,797503344763388033,187333868259946769,613847812061993728,9293372104010891403,13308436724943347595,12988431876288653992,1228094063631878328,4697875184061261]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_45 : List (List Nat) := [[w383,w0,w8,w3,w15,w69],[w0,w436,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_45 : LevelN true s14_T 7 s14_d_7_45 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 202 [12682277975363723744,5832338126508924421,3666000467037384704,4234471298124805856,6774837774681091291,15947525372040905439,2175767697244316676,313849307411136994,6779118573811173444,10030379726834377188,12793472100902359947,3544674833562774543,15722650213427515921,10025713375551574439,18015207269774963069,15000911741547950125,15143302107436723331,230705377916595223]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_46 : List (List Nat) := [[w385,w0,w8,w3,w15,w69],[w196,w0,w8,w3,w15,w69],[w0,w19,w178,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_46 : LevelN true s14_T 7 s14_d_7_46 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 201 [3474582234183459587,3328463028052105264,1374472791348028091,2464349778554724627,2454800309830228947,4991477401927434305,6091193281516161098,2166371145784534180,1289188532689378803,206959141566145630,12818161936995901263,1288625642860060989,1433166276563439906,1306362827923141150,1288616504092924450,4641]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_47 : List (List Nat) := [[w73,w0,w19,w3,w15,w69],[w0,w19,w8,w3,w15,w69,w157],[w0,w19,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_47 : LevelN true s14_T 7 s14_d_7_47 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 220 [2454793839532384805,2389821667809568125,12390317071324880690,10606983253461967835,1288614305064949077,11357304012385817121,9456217710141234099,10030736313470353464,2179463902599381727,13065879284071006976,18130739291668763571,4256204222691483195,1060293160602411962,4268306197742154595,15698635485895061790,12976371420947885561,16085453653572189886,3310991447941651970,6143241938611006257,3311030923731209787,12933840468423554385,55]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_48 : List (List Nat) := [[w179,w0,w19,w8,w15,w69],[w384,w0,w19,w8,w3,w15,w69],[w369,w0,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w437]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_48 : LevelN true s14_T 7 s14_d_7_48 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 262 [3711163146240570123,3725378387002339595,17370915308691462963,13524836423965069597,206941384242789147,2382722047231136572,3531116441563635323,12948153842160111867,798034451514960403,2090478450842796161,797456065711117377,589417423263383041,8155438384841099776,16068963033841418240,6751276022190967985,581772896817384529,11004749190685706689,6989974761660818109,1536102480777138513,2503326405708370241,16213381977034833341,24024411109465041]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_49 : List (List Nat) := [[w0,w8,w71,w3,w15,w69],[w102,w0,w178,w3,w15,w69],[w102,w0,w8,w3,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_49 : LevelN true s14_T 7 s14_d_7_49 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 193 [7206995272333068785,4747524640773316089,5859554001289520446,4631301600144868692,6255258308930586756,5265516391297180245,3553644744228819221,1878809452301341201,1921595710593809395,387483376192672026,13080793100108465493,6651822147693203795,15822770334404907743,14218210706325462108,12759229576815652341,13419499496276039952,183]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_50 : List (List Nat) := [[w102,w0,w8,w15,w69,w157],[w179,w102,w0,w8,w15,w69],[w92,w102,w0,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_50 : LevelN true s14_T 7 s14_d_7_50 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 160 [6148454612997596421,1359893918448375121,17429245272161476445,4494331703675642157,12818654310751868219,10484828195272724963,8904427424960942465,3310446009042440510,1454121821675617153,1707393254780965247,1259620207633182331,17443054833041329938,3310742839281984045,12260243902869402162,17595022982431514138,13772555084815765805,842303746350588]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_51 : List (List Nat) := [[w387,w0,w8,w3,w15,w69],[w284,w0,w178,w3,w15,w69],[w284,w0,w8,w3,w15,w69],[w0,w178,w8,w389,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_51 : LevelN true s14_T 7 s14_d_7_51 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 218 [36838588138148832,27022019441762464,15794651980358672448,3310217282976608545,1450792957827735666,16222776410527505939,2297994840760009025,4617902726291144224,11646644541494231364,2502627215164134673,4922805277390083261,4747158852409180645,5986480459914428692,3765359216145871125,16078383461176581704,1522521329794112034,5972967335848596757,484]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_52 : List (List Nat) := [[w0,w8,w389,w15,w69],[w391,w0,w178,w8,w15,w69],[w0,w178,w8,w3,w142,w69],[w113,w0,w178,w8,w3,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_52 : LevelN true s14_T 7 s14_d_7_52 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 183 [4623792397948563536,1532672160789715803,313850855494120885,12985036834877769144,12978087989033702165,4701267500444357709,3310741988422126366,13394853311091590354,16293515345137032013,16470277309455220291,4930582069193339057,2514156611366163220,16222427807796945982,3550203533068615201,16082886518399447521,1460523273969093154,38186262035]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_53 : List (List Nat) := [[w113,w0,w8,w3,w15,w69],[w113,w0,w8,w3,w69],[w0,w178,w3,w15,w69,w258],[w0,w178,w8,w20,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_53 : LevelN true s14_T 7 s14_d_7_53 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 229 [16330510959982567938,5900984739151489153,1287767285460935330,17501792048974132030,1239073820915309085,16297948924177813794,2594968331763970786,3310949761680688158,16078469553865175571,11471831818809766706,12853800225673703697,4697594005739664445,17537911905054573585,2171732875293258541,6150197529257120228,3548348196557025604,1459471196476412245,2175844600699269666,2486611388838978015,12258279774066257395,4481682934015861410,9767626093794]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_54 : List (List Nat) := [[w63,w0,w178,w8,w3,w15,w69],[w63,w0,w178,w8,w15,w69],[w0,w178,w8,w3,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_54 : LevelN true s14_T 7 s14_d_7_54 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 218 [12700356837020590011,1543947699695389472,121669912914703157,2531938832483688242,12295434471487832712,5463133744865140514,3616991049631610035,4557917919299826914,12827011698620309536,17531320576616106789,2315608896761418541,2527115277749694258,16078459982259076478,3892806496403988530,18137138896180612913,4612812229787841805,6139214588009989256,1301911227415501125,4747375998187689029,57304062112820]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_55 : List (List Nat) := [[w0,w178,w8,w15,w69,w157],[w179,w0,w178,w8,w15,w69],[w265,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_55 : LevelN true s14_T 7 s14_d_7_55 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 177 [1248950588407047172,3313738997965930978,4878589421445792995,3665723755011956516,4923864948091923967,2180113104080147796,2607008264268039138,4733815596374942001,4747390024495407839,2614256551151419710,4702287018947195615,9430678769524531310,17293879941017935872,11664250488603279362,13500583182610591755,307052919014152981,7218698186133790558,1]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_56 : List (List Nat) := [[w0,w8,w20,w15,w69,w258],[w63,w0,w8,w3,w15,w69,w258],[w63,w0,w8,w15,w69,w258],[w0,w8,w3,w15,w69,w258,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_56 : LevelN true s14_T 7 s14_d_7_56 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 280 [15167317041285904787,3581181132751317208,15677841962091225646,10629671560503335202,9048262275329786770,10077359089767324066,5240136298155824091,10428378528345010320,5446181375164648331,11002895501088662307,15028657882422872450,17922429719978158503,2997476828398855213,15187314389717016459,12884995141588962050,10055174376599508148,14029504810479977170,7936139355106882090,13640174211847847340,6940071556898404653,3338344203431939035,1779530081874665355,5802184778262548788,4275574307237721152,9823218381613908703,36591128581]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_57 : List (List Nat) := [[w0,w8,w15,w69,w258,w157],[w179,w0,w8,w15,w69,w258],[w92,w0,w8,w3,w15,w69,w258],[w0,w8,w3,w247,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_57 : LevelN true s14_T 7 s14_d_7_57 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 282 [17386849098797019621,17748779934916099101,6070378764120294701,1448768284212645726,4984908312244202997,5859961766861427423,1835630609470871825,6419409439046596910,15644926631666061697,4818592190859173666,16433988266456985109,1231648139949195539,6147715355229884795,3189357274805248530,11647805783110980164,1231751065455423883,5237986194308219924,1880844953684354066,13351765243776556977,15143308645762509839,10777499965556121367,5932837567926217413,18125030031893811733,16442063335872167312,1537160492522623711,17473159105709857482,99629]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_58 : List (List Nat) := [[w360,w0,w8,w3,w15,w69],[w0,w178,w8,w3,w15,w69],[w0,w8,w3,w249,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_58 : LevelN true s14_T 7 s14_d_7_58 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 178 [409828116114985952,10749512458273064990,17789239283006050304,16071061520435440157,5062118415810824786,4747390153361921600,9818977876534903102,6149330095993168356,4923864948093031729,2158101734402958676,3158729875592043398,12545358515703520210,13672122239717740568,279682021433882081]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_59 : List (List Nat) := [[w284,w73,w0,w3,w15,w69],[w284,w0,w8,w20,w15,w69],[w284,w63,w0,w8,w3,w15,w69],[w284,w63,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_59 : LevelN true s14_T 7 s14_d_7_59 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 246 [10583884573096932372,6072334569592398561,10055185449771877700,3690669375161114147,4049337107795358491,4121846141486839854,3645656007379696990,13633279131052614190,1153816658390998834,223772610965221643,9820943618649129762,1087916159782345379,1120062814951914428,5419153322177262412,2576325219584254770,5405169134739344131,11726584126431736619,18162785494775974818,3797857215475336493,3313540834111566366,3157634475241452261,15326352829407313803,48377122]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_60 : List (List Nat) := [[w284,w0,w8,w3,w15,w69,w157],[w284,w0,w8,w15,w69,w157],[w284,w179,w0,w8,w15,w69],[w284,w92,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_60 : LevelN true s14_T 7 s14_d_7_60 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 285 [1153203084831491680,24912000353285000,18137065253442686977,6144340431806118848,2021872351915094804,13903444577366585652,17385090925160567570,1537153793248059437,17450535227373916248,7124544854672341533,7124435256018801936,16079590045857698129,9309242680279507810,4689110410728943889,8318959380501442884,1468981834912312851,1243189069072772627,1446011808342351380,10022960075365851442,16260986570013717569,2455114155515653042,2612902719493448243,1446289976509677841]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_61 : List (List Nat) := [[w260,w8,w3,w15,w69],[w362,w0,w8,w3,w15,w69],[w362,w8,w3,w15,w69],[w0,w8,w438,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_61 : LevelN true s14_T 7 s14_d_7_61 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 205 [14655195421213051851,2736879439168554534,17488081409621169477,3312808940625225261,432351328143033478,7124424173589900808,1407392063815689,12136340630593755,13524837721460973040,11974491216341127773,361451531426199008,2157442122115113179,5841977937125523580,2366129203064343634,16113706701754346992,3315406134451634290,5766214682661628674,3311752203959925595,4649324519176384535,1058]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_62 : List (List Nat) := [[w0,w175,w8,w3,w15,w69],[w73,w0,w8,w20,w15,w69],[w63,w73,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_62 : LevelN true s14_T 7 s14_d_7_62 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 223 [13069111847263822338,3006185716785848255,9379346444105950238,2613589177119416360,4995148556618975786,4766009201912587541,16077328826339368484,10531712958204869218,11718967148387922655,2565138197425107682,2963994050546602846,12704758055156263202,7710098037424524064,8277404756907121660,2499974998991712804,9367522420177051650,11515644400074140200,16303867704047316889,20981101105]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_63 : List (List Nat) := [[w63,w73,w0,w8,w15,w69],[w73,w0,w8,w3,w15,w69,w157],[w73,w0,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_63 : LevelN true s14_T 7 s14_d_7_63 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 190 [6566289432006144514,8277612160213827762,9740708564419526599,2766018497506304658,11682950011266396190,3263785067219182242,13137050840095253037,22524081241851218,5891611308624402565,18229686464707284937,4748239750198548143,4908399013359648709,5788042386131405123,17739098520388034405,16092845063399519205,2442599119327197810,8277409723706197022,5180588483760082891,2613253549229288949,607294]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_64 : List (List Nat) := [[w179,w73,w0,w8,w15,w69],[w0,w8,w15,w69,w76],[w395,w0,w8,w3,w15,w69],[w0,w280,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_64 : LevelN true s14_T 7 s14_d_7_64 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 225 [16253934789796426900,7124442952353725985,4901937277134904904,17385093337295045697,2166814042174382409,2161674954165457636,15122843335649255218,8277588824657174010,2441990598610660863,3121803250521031391,17546832461851488991,16098167400521746477,23609300100560770,578713242164035632,16158915647689460234,13536618842706280638,135301551689347291,3675697084423495856,12685233531517950720,767213399766477570,13405985428125824442,1012052272168045440,3810245052280276404,12707751553972494126,135301551644935605]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_65 : List (List Nat) := [[w0,w8,w3,w15,w69,w90],[w0,w8,w3,w439,w15,w69],[w63,w0,w278,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_65 : LevelN true s14_T 7 s14_d_7_65 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 202 [409927624604451504,6967070834110135051,13092064175372765952,3509020489360584885,818351641028769035,6582855810682673920,8901286029016150200,13293403135146698682,4613449497908994215,4683765619889277702,11566057610897605956,409840054253683876,11863752455080641627,850621825418264708,5620700005401627392,579286531558080523,11758321248973622016,13146816300220760799,480]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_66 : List (List Nat) := [[w63,w395,w0,w8,w15,w69],[w63,w0,w8,w279,w15,w69],[w63,w0,w280,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_66 : LevelN true s14_T 7 s14_d_7_66 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 185 [12224373230452192,3098485382841893552,2164857034298630144,8587784220593483839,12733277059999079947,818248537735214517,194411433919100336,792645678842900656,49551735674309419,16090022310677098539,13405950221295598642,9430271585693469600,13092064175277203643,12746787837436756149,12731682424477145856,3112034806208180226,12682183841218756784,17357075323966589824,16083445749614626861,16192818763072199986,1]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_67 : List (List Nat) := [[w63,w0,w8,w15,w69,w90],[w0,w8,w15,w69,w90],[w128,w0,w8,w15,w69],[w63,w0,w8,w439,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_67 : LevelN true s14_T 7 s14_d_7_67 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 199 [13091976235822286256,8888833578253353141,6582867436616309504,193688298328338443,16695601038588162050,853482641197599521,13293403135146667310,2161166929982652583,15122843352845901650,795985043200613884,18105278788697817823,16071951829255247149,13238466875096543634,13092064563938309045,3100646660476613557,4260452542334042800,4264437018188968478,827355403048378398,3196280492481403,12115519348191323,801675965300214539,2585262529987685646,36233356122786590,254128]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_68 : List (List Nat) := [[w297,w0,w8,w3,w15,w69],[w0,w151,w8,w3,w15,w69],[w0,w151,w3,w15,w69],[w273,w0,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_68 : LevelN true s14_T 7 s14_d_7_68 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 257 [409828116651856864,9223419358972217374,12224394803830912,13528175253761876011,229505473786526653,34983358891266783,229686557414719587,193702074522797488,5766208802946482177,4708845409838248837,5764695876338811779,17668603155682751925,17668136107003461933,12688241430131087149,101663008946664885,3102152212529295403,12707757038573912752,17544104347195134197,6560917118201492432,16072519530198709680,12717313856997488786,3412327397490446530,3111425841569332052,6558419025518068400,18091033326229919152,1741535]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_69 : List (List Nat) := [[w0,w8,w3,w137,w15,w69,w157],[w92,w0,w8,w3,w15,w69,w157],[w0,w8,w3,w97,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_69 : LevelN true s14_T 7 s14_d_7_69 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 234 [10583283618740452588,1519192885557445571,4253729210869407548,4662423960405705856,13236281275204101356,827434976805601507,4251442587674805856,758991838266294784,5587712927804163002,12776009523659051743,10583330933202565912,2178520859674774297,12818284558531212299,13238959629007400440,6558842960038865664,12683872681191280320,12748664838897774595,11185977064922241797,17446447279561980341,9491401289123230765,12949449833593060096,2717275518698500099,11794927815173190576,3310677590095738939,15289]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_70 : List (List Nat) := [[w297,w0,w8,w15,w69,w157],[w150,w0,w8,w15,w69,w157],[w0,w151,w8,w15,w69,w157],[w0,w151,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_70 : LevelN true s14_T 7 s14_d_7_70 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 235 [16607035168674784,3142956221514908336,16126297375548386048,5971716898427817618,17955275435867503808,189959437835870943,445296914326594271,432352161397998848,3312362753988888584,1359904765913521953,445277276425367039,11736106450547405535,16112241162779045383,16197809521730386594,5766349175943856562,3099233192359690283,1867928527634448,4265961779276885491,12889093201326940895,16092789593319244672,1162737200096293298,5864494962440225503,16094551151911727839,12779858896590148530,410687775032684021,12694242930332971051,12889154996276670466,12334789501087591927,3313822197418640095,14640628115800284119,13813349208280642271,13623123181824650741,5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_71 : List (List Nat) := [[w273,w0,w8,w15,w69,w157],[w273,w0,w15,w69,w157],[w0,w8,w137,w15,w69,w157],[w92,w0,w8,w15,w69,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_71 : LevelN true s14_T 7 s14_d_7_71 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 245 [17316434146758120704,17678101149913197613,6581242870241770541,193702074603558144,17678142762326556929,12818675369554299949,6565703242540068341,410132911153857247,17689063946675478315,6563175792492514349,3099233192410067679,13559769767955521552,3390747628440253873,4279550373521135028,16085799009975919646,4747837724118239394,4270452455011905822,3331392534964843550,7089231978138297268,4261057609541218818,12947914386057585588,4746531382752918275,8582222566477915065,16087161415306748639,13559759524661687730,14042201845290742843,332778365887]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_72 : List (List Nat) := [[w0,w8,w97,w15,w69,w157],[w0,w8,w97,w15,w69],[w0,w8,w133,w15,w69],[w0,w8,w15,w69,w157],[w179,w0,w8,w137,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_72 : LevelN true s14_T 7 s14_d_7_72 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 234 [7111190593374192304,16069409376338721536,18204357859311551394,16112570717498707245,16078382511975952850,7723099081503798354,17705251414978256731,4251412079348243501,13745794677226784782,12948893122129050371,2161448404338982597,15194930935452786546,2158269663247412724,17428909795819011065,15195018896342179624,6137828078839999993,14415524720279773919,7634656637012032398,18104997795666596319,16698453373787815213,3310883627265548065,2443131135766236125,8901507901428224735,3310963435274166030,6944656592454318862,13093394878741852640,4268005339147489285,14131766493918050440,16229825458553992126,8882257547799249985,16437711222273795102,2172310144108465]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_73 : List (List Nat) := [[w179,w92,w0,w8,w15,w69],[w440,w0,w8,w3,w15,w69],[w0,w441,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_73 : LevelN true s14_T 7 s14_d_7_73 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 193 [4277056313785563259,5553232241054518075,5557691389649436283,1378701484893073979,1259303548294472222,1362255471530457023,377742612934377748,723390725278401280,194464574297112619,293087063884825806,6989659344314163437,193693129714458880,1375869342096294913,16147728022793951770,6558185830287158801,1144866768700848]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_74 : List (List Nat) := [[w0,w8,w442,w3,w15,w69],[w0,w8,w3,w137,w15,w443,w69],[w407,w0,w8,w3,w137,w15,w69],[w407,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_74 : LevelN true s14_T 7 s14_d_7_74 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 256 [3316373386283888656,5846324542546386955,4689391851229216859,9634237932764693083,169875244972523520,2717271763635406256,6986283762906608704,17730412322004018758,4734044256218459693,4918987096283292699,4918672560851652418,12953408823468794954,1271222541798891760,1244192120594559040,2323344986498678852,377744109458310210,723390725278401280,987098246153281629,1304832093806681454,135916533691990292,16932]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_75 : List (List Nat) := [[w444,w0,w8,w3,w15,w69],[w0,w8,w3,w137,w15,w410,w69],[w0,w8,w137,w15,w410,w69],[w0,w8,w15,w410,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_75 : LevelN true s14_T 7 s14_d_7_75 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 205 [1159699186361393409,1520599404553377808,5463477345269455425,4904776365144675345,4689445547895104051,3311274584925027564,4689406192093248590,4252540183309992417,827320120932320286,4270454484123050936,300404451853185978,17565100549871647556,2178409697804316205,17040288056451416545,267880813508092856,194464277999921921,4269715980771517364,2352406440116283]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_76 : List (List Nat) := [[w408,w0,w8,w137,w15,w69],[w92,w0,w8,w3,w137,w69],[w106,w92,w0,w8,w3,w15,w69],[w197,w92,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_76 : LevelN true s14_T 7 s14_d_7_76 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 175 [4317898581325114379,2166486179775413051,16696044360256566340,2180278455998959169,1288728212765389947,15123556665080930846,1459695549310089400,10025684072482742244,12734131015528931089,12835836356411383592,3312593413798035496,4746525670073442446,183343706250617390,17920278312447085346,13310583019705183789,10042227488569895088,12804341437871302242,9293352851578466849,6468794184226]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_77 : List (List Nat) := [[w445,w0,w8,w3,w15,w69],[w385,w92,w0,w8,w3,w15,w69],[w415,w92,w0,w8,w3,w15,w69],[w0,w446,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_77 : LevelN true s14_T 7 s14_d_7_77 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 235 [409828116651856864,11529250920319715358,16306973500497748128,10038824706785542661,10019140064945682447,12879025173118913419,17920424564413829672,2395388413555695149,2225586460299567378,1262465788232698641,2455118279055936445,1301874418746335897,171702008385970734,2386383214581199714,2450621212064424466,1643569953503265160,1306909290083789348,2395388477980152097,19009822]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_78 : List (List Nat) := [[w107,w92,w0,w8,w15,w69],[w128,w92,w0,w8,w3,w15,w69],[w128,w92,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_78 : LevelN true s14_T 7 s14_d_7_78 := levelStep_fast (nl := 610) (nx := s14_x_6) (decHints s14_P 178 [13029112530443941074,3312314889498834128,2946162450685547022,8872814891440937762,2157525348478216114,8871565595196383138,16695542137984573230,3312599902835945650,17920138674470357775,17561982614399561517,12694275689391307053,801643263594498856,5570261744536664866,16407777684585548683,8884793802190109473,16102043084286779256,16109144933141444338,14042007786740759026,2459009066630045487,3310747013719654955,16084590554427106046,2441999655943139857,4259883129242532638,189362]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_7 : List (List Nat) := ((((((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ s14_d_7_3)) ++ ((s14_d_7_4 ++ s14_d_7_5) ++ (s14_d_7_6 ++ (s14_d_7_7 ++ s14_d_7_8)))) ++ (((s14_d_7_9 ++ s14_d_7_10) ++ (s14_d_7_11 ++ (s14_d_7_12 ++ s14_d_7_13))) ++ ((s14_d_7_14 ++ s14_d_7_15) ++ (s14_d_7_16 ++ (s14_d_7_17 ++ s14_d_7_18))))) ++ ((((s14_d_7_19 ++ s14_d_7_20) ++ (s14_d_7_21 ++ (s14_d_7_22 ++ s14_d_7_23))) ++ ((s14_d_7_24 ++ s14_d_7_25) ++ (s14_d_7_26 ++ (s14_d_7_27 ++ s14_d_7_28)))) ++ (((s14_d_7_29 ++ s14_d_7_30) ++ (s14_d_7_31 ++ (s14_d_7_32 ++ s14_d_7_33))) ++ ((s14_d_7_34 ++ s14_d_7_35) ++ (s14_d_7_36 ++ (s14_d_7_37 ++ s14_d_7_38)))))) ++ (((((s14_d_7_39 ++ s14_d_7_40) ++ (s14_d_7_41 ++ (s14_d_7_42 ++ s14_d_7_43))) ++ ((s14_d_7_44 ++ s14_d_7_45) ++ (s14_d_7_46 ++ (s14_d_7_47 ++ s14_d_7_48)))) ++ (((s14_d_7_49 ++ s14_d_7_50) ++ (s14_d_7_51 ++ (s14_d_7_52 ++ s14_d_7_53))) ++ ((s14_d_7_54 ++ s14_d_7_55) ++ (s14_d_7_56 ++ (s14_d_7_57 ++ s14_d_7_58))))) ++ ((((s14_d_7_59 ++ s14_d_7_60) ++ (s14_d_7_61 ++ (s14_d_7_62 ++ s14_d_7_63))) ++ ((s14_d_7_64 ++ s14_d_7_65) ++ (s14_d_7_66 ++ (s14_d_7_67 ++ s14_d_7_68)))) ++ (((s14_d_7_69 ++ s14_d_7_70) ++ (s14_d_7_71 ++ (s14_d_7_72 ++ s14_d_7_73))) ++ ((s14_d_7_74 ++ s14_d_7_75) ++ (s14_d_7_76 ++ (s14_d_7_77 ++ s14_d_7_78)))))))
set_option maxRecDepth 16384 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) (LevelN_append s14_l_7_2 s14_l_7_3)) (LevelN_append (LevelN_append s14_l_7_4 s14_l_7_5) (LevelN_append s14_l_7_6 (LevelN_append s14_l_7_7 s14_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_9 s14_l_7_10) (LevelN_append s14_l_7_11 (LevelN_append s14_l_7_12 s14_l_7_13))) (LevelN_append (LevelN_append s14_l_7_14 s14_l_7_15) (LevelN_append s14_l_7_16 (LevelN_append s14_l_7_17 s14_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_19 s14_l_7_20) (LevelN_append s14_l_7_21 (LevelN_append s14_l_7_22 s14_l_7_23))) (LevelN_append (LevelN_append s14_l_7_24 s14_l_7_25) (LevelN_append s14_l_7_26 (LevelN_append s14_l_7_27 s14_l_7_28)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_29 s14_l_7_30) (LevelN_append s14_l_7_31 (LevelN_append s14_l_7_32 s14_l_7_33))) (LevelN_append (LevelN_append s14_l_7_34 s14_l_7_35) (LevelN_append s14_l_7_36 (LevelN_append s14_l_7_37 s14_l_7_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_39 s14_l_7_40) (LevelN_append s14_l_7_41 (LevelN_append s14_l_7_42 s14_l_7_43))) (LevelN_append (LevelN_append s14_l_7_44 s14_l_7_45) (LevelN_append s14_l_7_46 (LevelN_append s14_l_7_47 s14_l_7_48)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_49 s14_l_7_50) (LevelN_append s14_l_7_51 (LevelN_append s14_l_7_52 s14_l_7_53))) (LevelN_append (LevelN_append s14_l_7_54 s14_l_7_55) (LevelN_append s14_l_7_56 (LevelN_append s14_l_7_57 s14_l_7_58))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_59 s14_l_7_60) (LevelN_append s14_l_7_61 (LevelN_append s14_l_7_62 s14_l_7_63))) (LevelN_append (LevelN_append s14_l_7_64 s14_l_7_65) (LevelN_append s14_l_7_66 (LevelN_append s14_l_7_67 s14_l_7_68)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_69 s14_l_7_70) (LevelN_append s14_l_7_71 (LevelN_append s14_l_7_72 s14_l_7_73))) (LevelN_append (LevelN_append s14_l_7_74 s14_l_7_75) (LevelN_append s14_l_7_76 (LevelN_append s14_l_7_77 s14_l_7_78)))))))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 284 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := [[w4,w0,w8,w3,w15,w69],[w0,w8,w37,w3,w15,w69],[w5,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelN true s14_T 8 s14_d_8_0 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 245 [409969178866401472,8212888332438372443,4540261545419932975,864916239321875443,3386955342367689907,801582490422281926,3947474561670100799,9154745783444524812,10732141954332118847,13171708863989199859,14684950542322551996,14655110246129081193,10517588865970801750,13282726477978473749,12618159993970349567,12713552578100710232,10345207234170923922,11164634666497077522,769934168536431797,11575674961582407771,1207172443610058747,3314861448626963855,13042584004556686607,5777855286592521471,101595495079152721,1328369411338246031]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := [[w11,w0,w8,w3,w15,w69],[w0,w8,w3,w12,w15,w69],[w13,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelN true s14_T 8 s14_d_8_1 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 224 [6573119859897187510,18210984856864175542,18211631340464158344,14655570870075700120,13131773377476464411,15196099999001439420,3150535173028908083,17650612935691137715,7201322960070479659,433163992233195014,16786525887587026438,3601823124294403504,17464702023839904543,9635598406208161894,13092146335173270408,17703816117252818677,12720561317580316627,6596207042396997045,12733635175823137544,17363898524022207925,9635601661949909985,16724963497049436296,15491745481830497713,9825596937243357147,1213130496533496]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := [[w17,w0,w8,w3,w15,w69],[w21,w0,w8,w3,w15,w69],[w424,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelN true s14_T 8 s14_d_8_2 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 214 [15783991677635463850,14674985640786399087,17316059639434919690,5749703325880721372,916305557355896334,2211002438778978251,17362478849651277787,13136613888089856496,13286357548335680700,14657751860104619441,13749432261851275211,7040845627956556540,13171728530514291898,17554783552350106044,17487956649601966042,3814582568507874137,11461872209868293791,12695680290877540359,733874570091683589,914249191830634282,14684854085491318574,1153818479591098527,675314492971753947,11093262696890728194,270912]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_3 : List (List Nat) := [[w0,w8,w3,w15,w69,w191],[w195,w0,w8,w3,w15,w69],[w425,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_3 : LevelN true s14_T 8 s14_d_8_3 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 238 [1973065605047853003,14666531548947115190,3110610529734670027,18433156243798007579,14628006045761396765,7833485014534787551,17416283836853832651,17487957286333393865,7329188048158006103,12741456358809121208,14672970263010811388,17343676570820982431,13915557359222840115,6702746579507720320,17059092091509799434,3315898143533907712,2157765951356711005,16095123842447502833,2440910393917157409,2440685810414911186,7070087181391302356,7338652836029406704,16076924932943432651,11681763199253244193,12007383206420657590,14677545631777693170,2744940356979242518,17374307836934966454,1446249362141393179,2157983078375430977,4881651247791387874,16932]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_4 : List (List Nat) := [[w0,w8,w3,w6,w15,w69],[w7,w0,w8,w3,w15,w69],[w0,w19,w8,w3,w15,w69],[w102,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_4 : LevelN true s14_T 8 s14_d_8_4 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 280 [6557577366307614800,193702074532955568,1519178942070333057,9825596937242785925,6560156550560609720,302267934253981169,914330785484353883,12719768334231269467,6559266217673139637,3593691474202582875,193804891884554505,9837471856037376043,13296230186859336595,3593763626057435269,16139717971511844091,5763476692300151857,11518834161045730108,6573068161222835642,18428341796915918259,2176857081673671453,11527877725309158378,17415191814523272879,14750919407128668714,13068206258919841264,9520030222683777173,6157811337706541253,1291016243850578956,911298949650709407,16864944152689709802,11640671972760870675,2923552542]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_5 : List (List Nat) := [[w0,w178,w8,w3,w15,w69],[w0,w8,w3,w15,w69,w258],[w284,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_5 : LevelN true s14_T 8 s14_d_8_5 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 245 [5711091937593500148,6265404485318996939,15851813318150697947,2158213872672685844,2158168991135128357,12273749288612563013,12391462919649227428,4399756376494096580,16072250040396158655,11897933024685136209,15356699392615767842,883308388962685407,15168015170442693717,2440915942274430935,13890732171793992721,870739952987905200,868157635417428447,2215531451871255545,10477094539397194207,2287684667987811160,1908695399244357627,12955469915183206879,11969997983780560668,11635035899241542019,1238701835743523235,11510564971959443251,1374463329757683476,3589100694144807187,2161272482594382303,16082760947027800566,1292714971761]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_6 : List (List Nat) := [[w73,w0,w8,w3,w15,w69],[w0,w8,w20,w15,w69],[w63,w0,w8,w3,w15,w69],[w63,w0,w8,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_6 : LevelN true s14_T 8 s14_d_8_6 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 228 [14750774348641001669,889023180505477312,13075952984163714316,16080764516279258261,17866002243481520241,6890066967979101269,2440670751232815656,11527881293723531586,17348160780633920095,2160164174443641116,16113160247733777591,3388668788938657393,14553768255994509560,2207301281531503071,4394776425479688671,2209166212166355592,36555487529600432,1737815191926365019,180671043533400232,9417074114895502171,193688493123722120,17431895234357790763,16133615641962722589,13296978223975795313,2158830066285092517,8655344223087713112,13367210944723531912,17334253791383341813,16089095921105407848,13815902273007383585,8632754878422526]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_7 : List (List Nat) := [[w0,w8,w3,w15,w69,w157],[w0,w8,w15,w69,w157],[w179,w0,w8,w15,w69],[w384,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_7 : LevelN true s14_T 8 s14_d_8_7 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 224 [9825594039643865776,2157271512056005552,6595676343353323720,4746577659142112696,512834633794395643,14941773811920171487,2158825959597300484,13107827357345417464,13100754751387449477,11796529000897967539,17955703218240813192,17690040335691627289,6573318112746099229,13779672403109076827,16075350327387561463,13093813355085167985,11033247967530786293,10511323593599987515,2161138737566036924,17478386584798595289,17460310051687190484,1942106292457209753,17753717273215859579,8933204314535438109,6560812662189498847,1562762357985910256,12747753172773282271,9836883991794329013,3099233145581645840,9516459098320791616,4766084413572799278]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_8 : List (List Nat) := [[w0,w8,w3,w137,w15,w69],[w92,w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_8 : LevelN true s14_T 8 s14_d_8_8 := levelStep_fast (nl := 284) (nx := s14_x_7) (decHints s14_P 136 [16428357302201949487,2160800528571036908,13781554493514702682,1887535042082774513,884853831232514548,6596117556368589290,2159736236715647455,17334881923513403578,12104074436457306397,359621527272420842,18022828241426709682,1953982531375247839,9489611412375204364,2643432420765817640,8014431854141276072,16883245081846158322,5473230903452024609,3333190590658195935,12636241005317521343,3362640405716661461]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_8 : List (List Nat) := (((s14_d_8_0 ++ s14_d_8_1) ++ (s14_d_8_2 ++ s14_d_8_3)) ++ ((s14_d_8_4 ++ s14_d_8_5) ++ (s14_d_8_6 ++ (s14_d_8_7 ++ s14_d_8_8))))
set_option maxRecDepth 16384 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := (LevelN_append (LevelN_append (LevelN_append s14_l_8_0 s14_l_8_1) (LevelN_append s14_l_8_2 s14_l_8_3)) (LevelN_append (LevelN_append s14_l_8_4 s14_l_8_5) (LevelN_append s14_l_8_6 (LevelN_append s14_l_8_7 s14_l_8_8))))
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 29 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w0,w8,w3,w15,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 29) (nx := s14_x_8) (decHints s14_P 44 [15130021022586239791,17671918206584848959,10024857706688290659,9192963185282033471,12968484058865108223,3425829053369668344,10514350]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 3688491457674487744
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,10,26),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1431655765,7,[4,2,1,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,10,[1,0,5,2,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(1431655765,7,[4,2,1,3],false),(281470681808895,10,[1,0,5,2,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[6,7,10,22,24,36,38,45,60],[2,3,4,11,14,15,16,18,26,32,39,44,47,54])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,1024,4194304,16777216,68719476736,274877906944,35184372088832,1152921504606846976]
def stop_QM : List Nat := [4,8,16,2048,16384,32768,65536,262144,67108864,4294967296,549755813888,17592186044416,140737488355328,18014398509481984]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w15,w69,w447]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 45 [2162010399937986817,16145406442271211521,1157425181007929365,256]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3688491457674487744
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 12) (p2 := 13) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130270__k13

theorem PEqualNP.Outside.V_meta_130270__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688491457674487744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688491457674487744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130270__k13.upper, PEqualNP.Outside.V_meta_130270__k13.lower⟩
