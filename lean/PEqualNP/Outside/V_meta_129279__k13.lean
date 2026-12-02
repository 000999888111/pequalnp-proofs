import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129279__k13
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
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xd0d0d0d0d0d0d0d0
def w4 : Nat := 0x8a8a8a8a8a8a8a8a
def w5 : Nat := 0x8888888888888888
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0xc0c0c0c0c0c0c0c0
def w8 : Nat := 0x3030303030303030
def w9 : Nat := 0xeeeeeeeeeeeeeeee
def w10 : Nat := 0xf2f2f2f2f2f2f2f2
def w11 : Nat := 0xf4f4f4f4f4f4f4f4
def w12 : Nat := 0xb0b0b0b0b0b0b0b0
def w13 : Nat := 0xa0a0a0a0a0a0a0a0
def w14 : Nat := 0xfafafafafafafafa
def w15 : Nat := 0xcececececececece
def w16 : Nat := 0xc4c4c4c4c4c4c4c4
def w17 : Nat := 0xdcdcdcdcdcdcdcdc
def w18 : Nat := 0x8c8c8c8c8c8c8c8c
def w19 : Nat := 0xfcfcfcfcfcfcfcfc
def w20 : Nat := 0xaeaeaeaeaeaeaeae
def w21 : Nat := 0xa2a2a2a2a2a2a2a2
def w22 : Nat := 0xbabababababababa
def w23 : Nat := 0x4444444444444444
def w24 : Nat := 0xa0a0a0a0a0a0a0a
def w25 : Nat := 0x5050505050505050
def w26 : Nat := 0xc0c0c0c0c0c0c0c
def w27 : Nat := 0xa8a8a8a8a8a8a8a8
def w28 : Nat := 0xc8c8c8c8c8c8c8c8
def w29 : Nat := 0xff00ff00ff00ff00
def w30 : Nat := 0xfa00fa00fa00fa00
def w31 : Nat := 0xf000f000f000f000
def w32 : Nat := 0xfcccfcccfcccfccc
def w33 : Nat := 0xccc0ccc0ccc0ccc
def w34 : Nat := 0xaa00aa00aa00aa00
def w35 : Nat := 0x5500550055005500
def w36 : Nat := 0xf000f000f000f00
def w37 : Nat := 0xfc00fc00fc00fc
def w38 : Nat := 0x3330333033303330
def w39 : Nat := 0xfff0fff0fff0fff0
def w40 : Nat := 0xf000f000f000f0
def w41 : Nat := 0xaafaaafaaafaaafa
def w42 : Nat := 0xffccffccffccffcc
def w43 : Nat := 0xffff0000ffff0000
def w44 : Nat := 0xffaa0000ffaa0000
def w45 : Nat := 0xfc00fc00fc00fc00
def w46 : Nat := 0xf5f0f5f0f5f0f5f0
def w47 : Nat := 0xfd00fd00fd00fd00
def w48 : Nat := 0xff0a0000ff0a0000
def w49 : Nat := 0x55aa55aa55aa55aa
def w50 : Nat := 0x3300330033003300
def w51 : Nat := 0x3322000033220000
def w52 : Nat := 0xaaaa0000aaaa0000
def w53 : Nat := 0xfdfcfdfcfdfcfdfc
def w54 : Nat := 0x3333000033330000
def w55 : Nat := 0xfa00fa00fa00fa
def w56 : Nat := 0xff0aff0aff0aff0a
def w57 : Nat := 0xf500f500f500f500
def w58 : Nat := 0xfaf0faf0faf0faf0
def w59 : Nat := 0xffaaffaaffaaffaa
def w60 : Nat := 0xf0a0f0a0f0a0f0a
def w61 : Nat := 0xf0faf0faf0faf0fa
def w62 : Nat := 0xaa00aa00aa00aa
def w63 : Nat := 0x77aa000077aa0000
def w64 : Nat := 0xcc00cc00cc00cc00
def w65 : Nat := 0x8855000088550000
def w66 : Nat := 0xcc000000cc00
def w67 : Nat := 0x77ff000077ff0000
def w68 : Nat := 0xaaff0000aaff0000
def w69 : Nat := 0xdd550000dd550000
def w70 : Nat := 0x33ff000033ff0000
def w71 : Nat := 0xfff0f0f0fff0f0f0
def w72 : Nat := 0x5550f0f05550f0f0
def w73 : Nat := 0x4400cc004400cc00
def w74 : Nat := 0x77aa77aa77aa77aa
def w75 : Nat := 0x8800880088008800
def w76 : Nat := 0x30f0f0f030f0f0f0
def w77 : Nat := 0x33aaffaa33aaffaa
def w78 : Nat := 0xffaa33aaffaa33aa
def w79 : Nat := 0x50f0f00050f0f0
def w80 : Nat := 0x22aa22aa22aa22aa
def w81 : Nat := 0xaaff8800aaff8800
def w82 : Nat := 0xf0f0c000f0f0c000
def w83 : Nat := 0x5500ff005500ff00
def w84 : Nat := 0xfafaf0f0fafaf0f0
def w85 : Nat := 0xff000000ff000000
def w86 : Nat := 0xc8c8c0c0c8c8c0c0
def w87 : Nat := 0xfafa0000fafa0000
def w88 : Nat := 0xfaf0f000faf0f0
def w89 : Nat := 0xffaaff00ffaaff00
def w90 : Nat := 0xcc88cc00cc88cc00
def w91 : Nat := 0xeeaacc00eeaacc00
def w92 : Nat := 0xcc00cccccc00cccc
def w93 : Nat := 0x5550fff05550fff0
def w94 : Nat := 0xfff00000fff00000
def w95 : Nat := 0xafaa0f00afaa0f00
def w96 : Nat := 0x5555000055550000
def w97 : Nat := 0xffffcc00ffffcc00
def w98 : Nat := 0xffaa22aaffaa22aa
def w99 : Nat := 0x3ff03ff03ff03ff0
def w100 : Nat := 0x33f0fff033f0fff0
def w101 : Nat := 0xffcc0000ffcc00
def w102 : Nat := 0xf0f0f000f0f0f0
def w103 : Nat := 0xcc000c00cc000c00
def w104 : Nat := 0xfff00f00fff00f00
def w105 : Nat := 0xaa000000aa000000
def w106 : Nat := 0xaaaaaa00aaaaaa
def w107 : Nat := 0xcc000000cc000000
def w108 : Nat := 0xcccccc00cccccc
def w109 : Nat := 0xf00ff000f00ff00
def w110 : Nat := 0xcc88cc88cc88cc88
def w111 : Nat := 0x5050f0f05050f0f0
def w112 : Nat := 0x8888cccc8888cccc
def w113 : Nat := 0xff000000ff0000
def w114 : Nat := 0xccc0ccc0ccc0ccc0
def w115 : Nat := 0xff005500ff005500
def w116 : Nat := 0xcc004400cc004400
def w117 : Nat := 0xc000c000c000c000
def w118 : Nat := 0x30f030f030f030f0
def w119 : Nat := 0xd050d050d050d050
def w120 : Nat := 0x8a0a8a0a8a0a8a0a
def w121 : Nat := 0xfcf0f0f0fcf0f0f0
def w122 : Nat := 0xaaaa8800aaaa8800
def w123 : Nat := 0xaaaa22aaaaaa22aa
def w124 : Nat := 0xf0f00000f0f0
def w125 : Nat := 0xf0ff0000f0ff0000
def w126 : Nat := 0xf0f00000f0f00000
def w127 : Nat := 0xc00cc000c00cc00
def w128 : Nat := 0xaaaa0a0aaaaa0a0a
def w129 : Nat := 0xff000f00ff000f00
def w130 : Nat := 0xaaaa00aaaaaa00aa
def w131 : Nat := 0xcc00cc00cc00cc
def w132 : Nat := 0xf5f50000f5f50000
def w133 : Nat := 0xcc44cc44cc44cc44
def w134 : Nat := 0xf050f050f050f050
def w135 : Nat := 0xff550000ff550000
def w136 : Nat := 0xaaaa0000aaaa
def w137 : Nat := 0xff000000ff00
def w138 : Nat := 0xaa0aaa0aaa0aaa0a
def w139 : Nat := 0xcc0ccc0ccc0ccc0c
def w140 : Nat := 0xaaaaa0a0aaaaa0a0
def w141 : Nat := 0x5555505055555050
def w142 : Nat := 0xccccc0c0ccccc0c0
def w143 : Nat := 0xff00f000ff00f000
def w144 : Nat := 0xff00f000ff00f0
def w145 : Nat := 0xaaaafafaaaaafafa
def w146 : Nat := 0xaaaaaa00aaaaaa00
def w147 : Nat := 0x5555550055555500
def w148 : Nat := 0xcccccc00cccccc00
def w149 : Nat := 0xf0f0f000f0f0f000
def w150 : Nat := 0xf0f0f000f0f0f00
def w151 : Nat := 0xaaaaffaaaaaaffaa
def w152 : Nat := 0xffffaaaaffffaaaa
def w153 : Nat := 0xfffff0f0fffff0f0
def w154 : Nat := 0xf0f00000f0f0000
def w155 : Nat := 0xffffff00ffffff00
def w156 : Nat := 0x8800ff008800ff00
def w157 : Nat := 0x6666000066660000
def w158 : Nat := 0x7777000077770000
def w159 : Nat := 0xeeee0000eeee0000
def w160 : Nat := 0x7722000077220000
def w161 : Nat := 0x9999000099990000
def w162 : Nat := 0x88dd000088dd0000
def w163 : Nat := 0xdd00dd00dd00dd00
def w164 : Nat := 0xbbbb0000bbbb0000
def w165 : Nat := 0xdddd0000dddd0000
def w166 : Nat := 0xbbaa3322bbaa3322
def w167 : Nat := 0x4444cccc4444cccc
def w168 : Nat := 0x7733000077330000
def w169 : Nat := 0x88cc88cc88cc88cc
def w170 : Nat := 0xff00cc00ff00cc00
def w171 : Nat := 0x88cc00cc88cc00cc
def w172 : Nat := 0xeeeecccceeeecccc
def w173 : Nat := 0xbbaa3300bbaa3300
def w174 : Nat := 0xbb003300bb003300
def w175 : Nat := 0xff330000ff330000
def w176 : Nat := 0xf3f0f3f0f3f0f3f0
def w177 : Nat := 0x33cc33cc33cc33cc
def w178 : Nat := 0xaaee00ccaaee00cc
def w179 : Nat := 0x5010f0305010f030
def w180 : Nat := 0x5054f0fc5054f0fc
def w181 : Nat := 0xc0f0c0f0c0f0c0f0
def w182 : Nat := 0xfbfaf3f0fbfaf3f0
def w183 : Nat := 0x4050c0f04050c0f0
def w184 : Nat := 0x88aa000088aa0000
def w185 : Nat := 0x5150f3f05150f3f0
def w186 : Nat := 0xdd00cc00dd00cc00
def w187 : Nat := 0xd0d0c0c0d0d0c0c0
def w188 : Nat := 0x7755330077553300
def w189 : Nat := 0xbbaa0000bbaa0000
def w190 : Nat := 0xffccccccffcccccc
def w191 : Nat := 0x5010f0f05010f0f0
def w192 : Nat := 0xaaee0000aaee0000
def w193 : Nat := 0xaaee2222aaee2222
def w194 : Nat := 0x3300ff003300ff00
def w195 : Nat := 0xaa22aa22aa22aa22
def w196 : Nat := 0x50d0f0f050d0f0f0
def w197 : Nat := 0xaa220000aa220000
def w198 : Nat := 0xaa222222aa222222
def w199 : Nat := 0xffff3300ffff3300
def w200 : Nat := 0xccff0000ccff0000
def w201 : Nat := 0x4050f0f04050f0f0
def w202 : Nat := 0x7755000077550000
def w203 : Nat := 0x88aa88aa88aa88aa
def w204 : Nat := 0x88aaffaa88aaffaa
def w205 : Nat := 0x6666aaaa6666aaaa
def w206 : Nat := 0x2222aaaa2222aaaa
def w207 : Nat := 0xbb00ff00bb00ff00
def w208 : Nat := 0x88aa00aa88aa00aa
def w209 : Nat := 0xfcfcf0f0fcfcf0f0
def w210 : Nat := 0x33ccff0033ccff00
def w211 : Nat := 0xaa22aaaaaa22aaaa
def w212 : Nat := 0x33cccccc33cccccc
def w213 : Nat := 0x88aaaaaa88aaaaaa
def w214 : Nat := 0x7700000077000000
def w215 : Nat := 0x88ff000088ff0000
def w216 : Nat := 0x7700770077007700
def w217 : Nat := 0xcccc0000cccc0000
def w218 : Nat := 0x6666666666666666
def w219 : Nat := 0x7722772277227722
def w220 : Nat := 0xff888888ff888888
def w221 : Nat := 0xff22ff22ff22ff22
def w222 : Nat := 0xcccc0000cccc
def w223 : Nat := 0xdd000000dd000000
def w224 : Nat := 0xdd000000dd00
def w225 : Nat := 0x2200ff002200ff00
def w226 : Nat := 0xff222222ff222222
def w227 : Nat := 0xcd00cd00cd00cd00
def w228 : Nat := 0x3322332233223322
def w229 : Nat := 0xcc880000cc880000
def w230 : Nat := 0xccdd0000ccdd0000
def w231 : Nat := 0x3322ffaa3322ffaa
def w232 : Nat := 0x44cccc0044cccc
def w233 : Nat := 0xcceecceecceeccee
def w234 : Nat := 0xccee0000ccee0000
def w235 : Nat := 0xcc440000cc440000
def w236 : Nat := 0x88cccc0088cccc
def w237 : Nat := 0xccee00aaccee00aa
def w238 : Nat := 0xddccddccddccddcc
def w239 : Nat := 0xddcc0000ddcc0000
def w240 : Nat := 0x88cc000088cc0000
def w241 : Nat := 0xffffccccffffcccc
def w242 : Nat := 0x4400cccc4400cccc
def w243 : Nat := 0xddcc5500ddcc5500
def w244 : Nat := 0x7733550077335500
def w245 : Nat := 0xcc00ff00cc00ff00
def w246 : Nat := 0xee00cc00ee00cc00
def w247 : Nat := 0x1100330011003300
def w248 : Nat := 0x3322330033223300
def w249 : Nat := 0xddccffccddccffcc
def w250 : Nat := 0x5544ffcc5544ffcc
def w251 : Nat := 0xf0fcf0fcf0fcf0fc
def w252 : Nat := 0xddddccccddddcccc
def w253 : Nat := 0xbbaabbaabbaabbaa
def w254 : Nat := 0xffcc0000ffcc0000
def w255 : Nat := 0xaaeeaaeeaaeeaaee
def w256 : Nat := 0x4455000044550000
def w257 : Nat := 0xf8f8f0f0f8f8f0f0
def w258 : Nat := 0x8888000088880000
def w259 : Nat := 0xeeeeaaaaeeeeaaaa
def w260 : Nat := 0x4444000044440000
def w261 : Nat := 0xf4f4f0f0f4f4f0f0
def w262 : Nat := 0xff44ff00ff44ff00
def w263 : Nat := 0xffccff00ffccff00
def w264 : Nat := 0xaaeeaaaaaaeeaaaa
def w265 : Nat := 0xf0fcf0f0f0fcf0f0
def w266 : Nat := 0xcc000000cc0000
def w267 : Nat := 0xbbaaffaabbaaffaa
def w268 : Nat := 0x3300000033000000
def w269 : Nat := 0xaaeeeeeeaaeeeeee
def w270 : Nat := 0x3232323232323232
def w271 : Nat := 0xbbbbaaaabbbbaaaa
def w272 : Nat := 0x8888aaaa8888aaaa
def w273 : Nat := 0xcfcccfcccfcccfcc
def w274 : Nat := 0xc0ccc0ccc0ccc0cc
def w275 : Nat := 0xccffccccccffcccc
def w276 : Nat := 0x504ffcc0504ffcc
def w277 : Nat := 0xfffc0000fffc0000
def w278 : Nat := 0xfffcf0f0fffcf0f0
def w279 : Nat := 0xefeecfccefeecfcc
def w280 : Nat := 0xeeccffcceeccffcc
def w281 : Nat := 0xaa00ff00aa00ff00
def w282 : Nat := 0xff55ff00ff55ff00
def w283 : Nat := 0xaa88ffccaa88ffcc
def w284 : Nat := 0xf050f000f050f000
def w285 : Nat := 0xffddffccffddffcc
def w286 : Nat := 0xffcc00ccffcc00cc
def w287 : Nat := 0xffff0000ffff00
def w288 : Nat := 0xf0f00000f0f00
def w289 : Nat := 0xfac8fac8fac8fac8
def w290 : Nat := 0xfeccfeccfeccfecc
def w291 : Nat := 0xfefeccccfefecccc
def w292 : Nat := 0x500ff000500ff00
def w293 : Nat := 0xffeeccccffeecccc
def w294 : Nat := 0xccccffccccccffcc
def w295 : Nat := 0xfffcfffcfffcfffc
def w296 : Nat := 0xf0c0f0c0f0c0f0c
def w297 : Nat := 0x33000000330000
def w298 : Nat := 0xff00aa00ff00aa00
def w299 : Nat := 0xffccaa88ffccaa88
def w300 : Nat := 0xffcceeccffcceecc
def w301 : Nat := 0xffcc0000ffcc
def w302 : Nat := 0xffeeffeeffeeffee
def w303 : Nat := 0xffee0000ffee0000
def w304 : Nat := 0xaabb0000aabb0000
def w305 : Nat := 0x5544554455445544
def w306 : Nat := 0xffffffccffffffcc
def w307 : Nat := 0xf0f30000f0f30000
def w308 : Nat := 0xffccf0c0ffccf0c0
def w309 : Nat := 0x30f0f00030f0f0
def w310 : Nat := 0x5555554455555544
def w311 : Nat := 0xf0f0f0c0f0f0f0c
def w312 : Nat := 0xaaaaffeeaaaaffee
def w313 : Nat := 0xfffcccccfffccccc
def w314 : Nat := 0xffccfcccffccfccc
def w315 : Nat := 0xf0c0c0c0f0c0c0c
def w316 : Nat := 0xff00aa00ff00aa
def w317 : Nat := 0xf0fff0f0f0fff0f0
def w318 : Nat := 0xaaaa0a0a02020a0a
def w319 : Nat := 0xffffff00ff00ff00
def w320 : Nat := 0xffffffff00000000
def w321 : Nat := 0x55550000ffff0000
def w322 : Nat := 0xffaaffaaff00ff00
def w323 : Nat := 0xffaaff00ff00
def w324 : Nat := 0x54545050fcfcf0f0
def w325 : Nat := 0xffffaaaaffff0000
def w326 : Nat := 0xfcfcf8f8fcfcf0f0
def w327 : Nat := 0xaaaaaaaa00000000
def w328 : Nat := 0xfafffafaf0fff0f0
def w329 : Nat := 0x55555500ff00ff00
def w330 : Nat := 0xfafafafaf0f0f0f0
def w331 : Nat := 0xfcfc0000fcfc0000
def w332 : Nat := 0xfffff0f0f0f0f0f0
def w333 : Nat := 0xffff000000000000
def w334 : Nat := 0xfffffffffcfc0000
def w335 : Nat := 0xfcfc000000000000
def w336 : Nat := 0xfffff0f0fcfcf0f0
def w337 : Nat := 0xf0f0fcfcf0f0
def w338 : Nat := 0x3030f0f00000000
def w339 : Nat := 0xff00ff00ff00
def w340 : Nat := 0xaaaa555500000000
def w341 : Nat := 0xffffaaaa00000000
def w342 : Nat := 0x5500ff00ff00
def w343 : Nat := 0xfffffafaf0f0f0f0
def w344 : Nat := 0xaaaaffff00000000
def w345 : Nat := 0xffff555500000000
def w346 : Nat := 0xf5f5f0f0fffff0f0
def w347 : Nat := 0x50500000f0f0000
def w348 : Nat := 0xaaaaffaa0000ff00
def w349 : Nat := 0xcc88cc88cc00cc00
def w350 : Nat := 0xf0f0f0f00000000
def w351 : Nat := 0xffaa0000ff000000
def w352 : Nat := 0xffaa0000ff00
def w353 : Nat := 0xffaaffaa00000000
def w354 : Nat := 0xffff00000000
def w355 : Nat := 0xfffafffaf0f0f0f0
def w356 : Nat := 0x550000ffff0000
def w357 : Nat := 0x55005500ff00ff00
def w358 : Nat := 0xff55ff0000000000
def w359 : Nat := 0xaaffaaaa00ff0000
def w360 : Nat := 0xf0f5f0f0f0fff0f0
def w361 : Nat := 0xf5f5f0f0f0f0f0f0
def w362 : Nat := 0xff55ff00ff00ff00
def w363 : Nat := 0xffffff0000000000
def w364 : Nat := 0xf5f5f5f0fffffff0
def w365 : Nat := 0x50505000f0f0f00
def w366 : Nat := 0x55555500ffffff00
def w367 : Nat := 0xa0f0a0a000f0000
def w368 : Nat := 0x5555555500000000
def w369 : Nat := 0xfafaf0f0f0f0f0f0
def w370 : Nat := 0x5555aaaaaaaaaaaa
def w371 : Nat := 0xaaaa000000000000
def w372 : Nat := 0xfffffffff0f0f0f0
def w373 : Nat := 0x5555ff00ff00ff00
def w374 : Nat := 0xaaaaaaaaaaaa
def w375 : Nat := 0xf3f3f0f0f3f3f0f0
def w376 : Nat := 0xffaa0000ffaa
def w377 : Nat := 0xffaa000000000000
def w378 : Nat := 0xffff005500000000
def w379 : Nat := 0xffaaffaaffaa
def w380 : Nat := 0xffff00aa00000000
def w381 : Nat := 0xff55000000000000
def w382 : Nat := 0xaa0000ffff0000
def w383 : Nat := 0xff55ff5500000000
def w384 : Nat := 0xffff00aa00aa00aa
def w385 : Nat := 0x5555aaaa5555aaaa
def w386 : Nat := 0xffff0000
def w387 : Nat := 0xaaaaffffaaaa
def w388 : Nat := 0xffffaaaa0000aaaa
def w389 : Nat := 0xff00ffaaff00ffaa
def w390 : Nat := 0xffff5555ffff0000
def w391 : Nat := 0xaaaa0000ffff0000
def w392 : Nat := 0xcccc8888cccc0000
def w393 : Nat := 0xfffffafafffff0f0
def w394 : Nat := 0xf0f0a0a0f0f0000
def w395 : Nat := 0xff55ff00ffffff00
def w396 : Nat := 0x55000000ff0000
def w397 : Nat := 0x5555000000000000
def w398 : Nat := 0xff00ffff00000000
def w399 : Nat := 0xffaaff00ff00ff00
def w400 : Nat := 0xffffaaaaaaaaaaaa
def w401 : Nat := 0xcccccc00cc00cc00
def w402 : Nat := 0x3333330033003300
def w403 : Nat := 0xf0f000000000000
def w404 : Nat := 0xffffffff0000
def w405 : Nat := 0xffff00aaffff00aa
def w406 : Nat := 0x5555ffff00000000
def w407 : Nat := 0xffff0000aaaa0000
def w408 : Nat := 0xffff0000aaaa
def w409 : Nat := 0xffff0000ffffaaaa
def w410 : Nat := 0xffff000055550000
def w411 : Nat := 0xaaaaaaaaaa00aa00
def w412 : Nat := 0x5555555555005500
def w413 : Nat := 0xffff0000ff000000
def w414 : Nat := 0xffff0000ff00
def w415 : Nat := 0xff000000000000
def w416 : Nat := 0xffffffffffff0000
def w417 : Nat := 0xaaaaaaaaaaaa0000
def w418 : Nat := 0x5555555555550000
def w419 : Nat := 0xff00ff00ff0000
def w420 : Nat := 0xaaaaaaaaffffaaaa
def w421 : Nat := 0xaaaaaaaa0000aaaa
def w422 : Nat := 0xffffffffaaaaaaaa
def w423 : Nat := 0xaaaaaaaa
def w424 : Nat := 0xffffffffff00ff00
def w425 : Nat := 0xff00ff00000000

def s0_T : Nat := 0xcacacacacacacaca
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
def s0_PM : List Nat := [0x2,0x8,0x40,0x80]
def s0_QM : List Nat := [0x1,0x4,0x10,0x20]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x7a7a7a7a7a7a7a7a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s1_QM : List Nat := [0x1,0x4,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w3],[w4,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w7,w2],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x7e7e7e7e7e7e7e7e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40]
def s2_QM : List Nat := [0x1,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s2_d_2 : List (List Nat) := [[w5,w9,w2],[w0,w1,w10],[w0,w1,w3],[w0,w1,w11],[w0,w12,w1],[w13,w1,w14],[w0,w15,w2],[w0,w16,w2],[w0,w17,w2],[w18,w0,w2],[w0,w7,w19],[w20,w1,w2],[w21,w1,w2],[w22,w1,w2],[w4,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w0,w1,w2],[w0,w1,w9,w2],[w6,w0,w1,w2],[w23,w0,w1,w2],[w13,w0,w1,w2],[w0,w1,w2,w14],[w24,w0,w1,w2],[w25,w0,w1,w2],[w0,w7,w1,w2],[w0,w1,w2,w19],[w26,w0,w1,w2],[w8,w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0xb22a98711654300,0x3b2b1b]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0xb2a987165430]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 0x5e5e5e5e5e5e5e5e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s3_QM : List Nat := [0x1,0x20,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w0,w11],[w20,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w9,w2],[w23,w0,w2],[w0,w2,w19],[w26,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [0x10]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x7c7c7c7c7c7c7c7c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x2,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w12,w1],[w18,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w5,w1,w2],[w23,w1,w2],[w13,w1,w2],[w25,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x1e1e1e1e1e1e1e1e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x4,0x8,0x10]
def s5_QM : List Nat := [0x1,0x20,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1 : List (List Nat) := [[w9,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w9,w2],[w1,w9,w2],[w9,w2],[w6,w1,w2],[w23,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0x0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0x5c5c5c5c5c5c5c5c
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x4,0x8,0x10,0x40]
def s6_QM : List Nat := [0x1,0x2,0x20,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0x5858585858585858
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x8,0x10,0x40]
def s7_QM : List Nat := [0x1,0x2,0x4,0x20,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w0,w10],[w27,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w5,w0,w2],[w6,w0,w2],[w0,w2,w19],[w26,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x6060606060606060
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x20,0x40]
def s8_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w13,w7],[w8,w25]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w13,w1,w2],[w25,w1,w2],[w0,w7,w2],[w8,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [0x1010]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xe2e2e2e2e2e2e2e2
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x2,0x20,0x40,0x80]
def s9_QM : List Nat := [0x1,0x4,0x8,0x10]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 0x7272727272727272
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x10,0x20,0x40]
def s10_QM : List Nat := [0x1,0x4,0x8,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 0x7878787878787878
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x8,0x10,0x20,0x40]
def s11_QM : List Nat := [0x1,0x2,0x4,0x80]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4]]
def s11_d_1 : List (List Nat) := [[w5,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w5,w0,w2],[w5,w1,w2],[w5,w2],[w6,w0,w2],[w23,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 2 [0x0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 5 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 5) (nx := s11_x_2) (decHints s11_P 5 [0x43210]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x3e3e3e3e3e3e3e3e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x10,0x20]
def s12_QM : List Nat := [0x1,0x40,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w1,w10],[w15,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w1,w9,w2],[w6,w1,w2],[w1,w2,w14],[w24,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [0x10]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [0x3210]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0xe8e8e8e8e8e8e8e8
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x8,0x20,0x40,0x80]
def s13_QM : List Nat := [0x1,0x2,0x4,0x10]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x3838383838383838
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x8,0x10,0x20]
def s14_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w1,w11],[w28,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w5,w1,w2],[w23,w1,w2],[w1,w2,w14],[w24,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [0x10]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [0x3210]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0xe0cce0cce0cce0cc
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,13,14,15],[0,1,4,5,8,9,10,11,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x4,0x8,0x40,0x80,0x2000,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x800,0x1000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x57fa57fa57fa57fa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0x3333333333333333,5,[0,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,14],[0,2,11,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x4000]
def s16_QM : List Nat := [0x1,0x4,0x800,0x2000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0xcfe0]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 0x77fa77fa77fa77fa
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,13,14],[0,2,11,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s17_QM : List Nat := [0x1,0x4,0x800,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 12 4 16 18764998447377 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x5e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 0x77fe77fe77fe77fe
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,12,13,14],[0,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s18_QM : List Nat := [0x1,0x800,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 7 13 3 8 78536544841 549755813887 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0xcfe0]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0x55fe55fe55fe55fe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,8,10,12,14],[0,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000]
def s19_QM : List Nat := [0x1,0x200,0x800,0x2000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xae0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x57fc57fc57fc57fc
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,8,9,10,12,14],[0,1,11,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x800,0x2000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x4e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x77c077c077c077c0
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,7,8,9,10,12,13,14],[0,1,2,3,4,5,11,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s21_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x800,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x5e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x11e011e011e011e0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,6,7,8,12],[0,1,2,3,4,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x20,0x40,0x80,0x100,0x1000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x4e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x7a007a007a007a00
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[9,11,12,13,14],[0,1,2,3,4,5,6,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x200,0x800,0x1000,0x2000,0x4000]
def s23_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x7e0c7e0c7e0c7e0c
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,9,10,11,12,13,14],[0,1,4,5,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x8,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s24_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x8fe0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 0x5e0c5e0c5e0c5e0c
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,9,10,11,12,14],[0,1,4,5,6,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x8,0x200,0x400,0x800,0x1000,0x4000]
def s25_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x2000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w30],[w0,w17,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w14,w29],[w25,w0,w1,w2,w29],[w0,w2,w19,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 8 [0x11441302]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 15 [0xe16113e035251e1,0x5e0]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0x1f0c1f0c1f0c1f0c
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,8,9,10,11,12],[0,1,4,5,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x8,0x100,0x200,0x400,0x800,0x1000]
def s26_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 0x7fc07fc07fc07fc0
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,8,9,10,11,12,13,14],[0,1,2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x8e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 0x7fcc7fcc7fcc7fcc
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14],[0,1,4,5,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s28_QM : List Nat := [0x1,0x2,0x10,0x20,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0xae0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x5ffc5ffc5ffc5ffc
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,14],[0,1,13,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s29_QM : List Nat := [0x1,0x2,0x2000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 15 12 4 16 18764998447377 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x5e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0x1fec1fec1fec1fec
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12],[0,1,4,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x4,0x8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000]
def s30_QM : List Nat := [0x1,0x2,0x10,0x2000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2]]
def s30_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 12 [0x1e11e01e23e03e1,0x1e]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0x5ec05ec05ec05ec0
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(0,0,2)]),(2,[(0,0,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[6,7,9,10,11,12,14],[0,1,2,3,4,5,8,13,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x40,0x80,0x200,0x400,0x800,0x1000,0x4000]
def s31_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x100,0x2000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,3,4,1,2,5,6,7,8,9,12,13,10,11,14,15]]
def s31_d_4 : List (List Nat) := [[w0,w31,w2,w32,w29],[w33,w0,w31,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x43]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 2 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w34,w1,w2,w29],[w35,w1,w2,w29],[w0,w1,w31,w2,w29],[w36,w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 2) (nx := s31_x_4) (decHints s31_P 62 [0x5e25e076760107e1,0x21215e09898010,0x5001b1b430b34a43,0x5003443122151e0,0xe0552b0e]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 4 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 4) (nx := s31_x_5) (decHints s31_P 26 [0x30b200a121213443,0x4b003b4003434]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 0xfc80fc80fc80fc80
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s32_B s13_B s13_L (by decide +kernel)
def s32_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[7,10,11,12,13,14,15],[0,1,2,3,4,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x100,0x200]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x3e0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x5f805f805f805f80
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[7,8,9,10,11,12,14],[0,1,2,3,4,5,6,13,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x2000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x8e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0xa030a030a030a030
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,13,15],[0,1,2,3,6,7,8,9,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x10,0x20,0x2000,0x8000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 0xfe8afe8afe8afe8a
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
def s35_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,7,9,10,11,12,13,14,15],[0,2,4,5,6,8])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x2,0x8,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 0x5f8a5f8a5f8a5f8a
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s36_B s7_B s7_L (by decide +kernel)
def s36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,7,8,9,10,11,12,14],[0,2,4,5,6,13,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def s36_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x2000,0x8000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x5e0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 0xfecafecafecafeca
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s37_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s37_B s0_B s0_L (by decide +kernel)
def s37_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,6,7,9,10,11,12,13,14,15],[0,2,4,5,8])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x2,0x8,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s37_QM : List Nat := [0x1,0x4,0x10,0x20,0x100]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s37_d_2 : List (List Nat) := [[w37,w1,w14],[w38,w14,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_2 : LevelN true s37_T 2 s37_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 1) rfl rfl (by decide +kernel)
def s37_x_2 := toC16 s37_d_2
theorem s37_n_2 : 2 = s37_d_2.length := rfl
def s37_d_3 : List (List Nat) := [[w1,w14,w19,w29],[w8,w1,w14,w29],[w1,w14,w29,w39],[w40,w1,w14,w29],[w37,w0,w1,w2],[w22,w1,w2,w29],[w38,w0,w2,w29],[w41,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 2) (nx := s37_x_2) (decHints s37_P 4 [0x3232]) s37_cfg s37_l_2 s37_n_2 rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 8 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w1,w2,w14,w29],[w0,w1,w2,w19,w29],[w8,w0,w1,w2,w29],[w0,w1,w2,w29,w42],[w0,w1,w2,w29,w39],[w40,w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 8) (nx := s37_x_3) (decHints s37_P 19 [0x9151308742650032,0x60a]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 6 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 6) (nx := s37_x_4) (decHints s37_P 17 [0x4416151314e023e0,0x487]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 0xfca0fca0fca0fca
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s38_B s12_B s12_L (by decide +kernel)
def s38_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,3,6,7,8,9,10,11],[0,2,4,5,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x8,0x40,0x80,0x100,0x200,0x400,0x800]
def s38_QM : List Nat := [0x1,0x4,0x10,0x20,0x1000,0x2000,0x4000,0x8000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w0,w1,w2,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x5e0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 0x5757fffa5757fffa
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s39_B s16_B s16_L (by decide +kernel)
def s39_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,22,24,25,26,28,30],[0,2,19,21,23,27,29,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s39_QM : List Nat := [0x1,0x4,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [0x22fe0]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 0x5757fc005757fc00
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s40_B s20_B s20_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[10,11,12,13,14,15,16,17,18,20,22,24,25,26,28,30],[0,1,2,3,4,5,6,7,8,9,19,21,23,27,29,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x6e0]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 0x57fa00f057fa00f0
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,16,17),(1,25,27),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s41_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s41_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s41_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s41_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s41_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s41_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_8 : SliceProp true s41_R s41_T (0x2222222222222222,3,[2,3,4],false) := mkSlice (w := 1) s41_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_9 : SliceProp true s41_R s41_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s41_B s9_B s9_L (by decide +kernel)
def s41_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0x3333333333333333,6,[0,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0x2222222222222222,3,[2,3,4],false),(0x1111111111111111,3,[2,3,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_9
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,0,3)]),(0,[(1,0,3)]),(2,[(1,0,2)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(2,[(3,0,2)]),(1,[(1,1,2)]),(2,[(1,1,2)]),(1,[(3,1,2)])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[4,5,6,7,17,19,20,21,22,23,24,25,26,28,30],[0,1,2,3,8,9,10,11,12,13,14,15,16,18,27,29,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x10,0x20,0x40,0x80,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s41_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x8000000,0x20000000,0x80000000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 19 19 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[4,3,1,7,0,2,5,8,6,9,19,20,21,11,24,25],[34,22,23,26,27,14,16,18,28,29,10,12,13,31,15,30],[32,33,17]]
def s41_d_3 : List (List Nat) := [[w27,w2,w29,w44],[w0,w2,w45,w44],[w0,w46,w47,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
def s41_x_3 := toC16 s41_d_3
theorem s41_n_3 : 3 = s41_d_3.length := rfl
def s41_d_4 : List (List Nat) := [[w0,w1,w2,w29,w48],[w49,w1,w2,w29,w43],[w34,w1,w2,w29,w44],[w0,w2,w19,w29,w44],[w50,w0,w2,w29,w44],[w51,w0,w2,w29,w44],[w0,w46,w19,w29,w43],[w52,w1,w46,w29,w43],[w0,w46,w53,w29,w43],[w50,w0,w46,w29,w43],[w54,w0,w46,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 3) (nx := s41_x_3) (decHints s41_P 3 [0x1b0ba]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 11 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w34,w1,w2,w14,w29,w43],[w0,w1,w2,w30,w29,w43],[w55,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w56,w43],[w0,w1,w2,w57,w29,w43],[w24,w35,w1,w2,w29,w43],[w24,w0,w1,w29,w39,w43],[w0,w1,w2,w58,w29,w43],[w34,w1,w2,w29,w59,w43],[w60,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w44],[w0,w1,w2,w61,w29,w43],[w62,w35,w1,w2,w29,w43],[w0,w1,w2,w46,w29,w43],[w0,w1,w46,w29,w43],[w36,w0,w1,w29,w39,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 11) (nx := s41_x_4) (decHints s41_P 57 [0x9254a5291325152,0x1b00521b0b523081,0xb253b77b776b02b0,0xb779b08b002574b0,0x48eb7d]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 16 = s41_d_5.length := rfl
def s41_d_6 : List (List Nat) := [[w0,w1,w2,w14,w29,w43],[w24,w0,w1,w2,w29,w43],[w34,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w59,w43],[w62,w0,w1,w2,w29,w43],[w35,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w39,w43],[w36,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 16) (nx := s41_x_5) (decHints s41_P 285 [0x211060a0e101100,0xb00b016687505252,0x2558522311044601,0x18364467b36b310,0x14b668911663b311,0x138b125535220e3,0x3039b03a33fb4430,0x1e09b0e0393993fb,0x5252020c770c02b,0xeb2b003db1012b75,0x12230e5323304404,0xe31c44300134c,0x502003939931c32c,0x11006c5c012200e,0x2c0e03b0e0ab4403,0x18bbab73c773c0ab,0xbb117c186603034b,0xb0e166585252bb28,0x3003644611615b15,0x460e15b2558522cb,0xb1668cb11668cb64,0x115]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 8 = s41_d_6.length := rfl
def s41_d_7 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 8) (nx := s41_x_6) (decHints s41_P 28 [0x7b6b1b10ba1251e2,0x13e455e25223e43b,0x5e48b14b]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 8 := lowSearch s41_B s41_l_7 (by decide +kernel)

def s42_T : Nat := 0x57fffcf057fffcf0
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,26,27),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s42_B s30_B s30_L (by decide +kernel)
def s42_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,30],[0,1,2,3,8,9,27,29,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s42_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x8000000,0x20000000,0x80000000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_6 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x1efe0]) s42_cfg (LevelN_nil true s42_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 7 := lowSearch s42_B s42_l_6 (by decide +kernel)

def s43_T : Nat := 0x77fac00077fac000
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xcccccccccccccccc,7,[0,2,3,4],false) := mkSlice (w := 2) s43_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s43_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s43_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s43_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s43_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s43_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s43_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_7 : SliceProp true s43_R s43_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_8 : SliceProp true s43_R s43_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false) := mkSlice (w := 6) s43_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_9 : SliceProp true s43_R s43_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s43_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_10 : SliceProp true s43_R s43_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s43_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_11 : SliceProp true s43_R s43_T (0x4444444444444444,4,[2,3,4],false) := mkSlice (w := 2) s43_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_12 : SliceProp true s43_R s43_T (0x8888888888888888,4,[2,3,4],false) := mkSlice (w := 3) s43_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_13 : SliceProp true s43_R s43_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s43_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_14 : SliceProp true s43_R s43_T (0xcccc0000cccc0000,4,[0,2,3],false) := mkSlice (w := 18) s43_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_15 : SliceProp true s43_R s43_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s43_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_16 : SliceProp true s43_R s43_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s43_B s6_B s6_L (by decide +kernel)
def s43_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xf000f000f000f000,4,[0,1,4],false),(0x4444444444444444,4,[2,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_16
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(9,[(0,0,1)]),(7,[(0,1,2)]),(10,[(0,0,2)]),(7,[(0,0,1)]),(0,[(3,0,3)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(0,0,3),(1,1,2)]),(8,[(0,0,2)]),(10,[(0,0,1)]),(14,[(1,1,2)]),(14,[(2,1,2)]),(0,[(0,2,3),(2,1,2)]),(0,[(0,2,3)]),(13,[(2,1,2)]),(0,[(3,2,3)])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[14,15,17,19,20,21,22,23,24,25,26,28,29,30],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,18,27,31])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s43_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x8000000,0x80000000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 33 33 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[1,4,2,5,7,11,3,8,13,6,10,9,12,14,0,18],[17,15,16,19,30,34,43,37,33,35,56,36,38,39,31,50],[53,55,84,22,45,49,51,58,64,66,67,40,41,42,44,46],[48,52,54,57,59,63,68,70,73,75,77,78,79,81,82,83],[85,47,60,61,62,69,71,74,76,21,25,65,80,86,87,89],[90,91,92,98,120,72,88,94,95,96,97,101,102,103,104,106],[110,111,112,115,117,118,119,121,123,20,24,93,99,100,105,107],[108,109,113,114,116,122,125,126,128,129,130,131,132,133,134,135],[136,137,138,139,140,141,32,23,26,27,28,29,124,127,142,143],[144,145,146,147,148,149,150]]
def s43_d_3 : List (List Nat) := [[w63,w64,w2,w43],[w65,w64,w2,w43],[w66,w67,w2,w59],[w67,w64,w2,w44],[w68,w64,w69,w2],[w70,w52,w64,w71],[w72,w52,w64,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
def s43_x_3 := toC16 s43_d_3
theorem s43_n_3 : 7 = s43_d_3.length := rfl
def s43_d_4 : List (List Nat) := [[w73,w64,w2,w59,w43],[w52,w64,w2,w44,w43],[w74,w64,w2,w43],[w67,w64,w2,w59,w43],[w66,w75,w2,w59,w43],[w75,w64,w2,w44,w43],[w76,w0,w64,w59,w43],[w77,w0,w64,w2,w43],[w0,w64,w2,w78,w43],[w79,w0,w64,w44,w43],[w52,w68,w64,w2,w43],[w80,w68,w64,w2,w43],[w35,w64,w69,w2,w43],[w76,w35,w0,w64,w43],[w0,w81,w64,w2,w43],[w35,w0,w64,w82,w43],[w83,w64,w84,w43],[w83,w1,w84,w85,w43],[w52,w86,w87,w29,w43],[w73,w64,w84,w29,w43],[w52,w64,w84,w85,w43],[w88,w52,w1,w29,w43],[w73,w64,w2,w89,w43],[w52,w90,w2,w85,w43],[w83,w64,w91,w2,w43],[w83,w52,w92,w2,w43],[w70,w52,w64,w2,w85],[w93,w52,w64,w2,w43],[w52,w64,w2,w94],[w52,w95,w64,w2,w43],[w52,w64,w85,w71,w43],[w52,w64,w71,w43],[w72,w52,w1,w29,w43],[w70,w96,w64,w2,w85],[w96,w64,w85,w71,w43],[w66,w67,w0,w2,w29],[w67,w0,w64,w2,w85],[w75,w0,w82,w29,w43],[w75,w0,w2,w85,w97],[w0,w64,w2,w98,w43],[w99,w0,w64,w43],[w100,w0,w64,w2,w43],[w0,w64,w85,w71,w97],[w101,w0,w64,w2,w85],[w70,w0,w64,w71,w43],[w70,w0,w64,w85,w71],[w102,w70,w0,w64,w85],[w0,w103,w64,w39,w43],[w0,w64,w104,w43],[w105,w0,w64,w71,w43],[w106,w0,w64,w71,w43],[w0,w107,w64,w71,w43],[w108,w0,w64,w71,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 7) (nx := s43_x_3) (decHints s43_P 75 [0xb1b7b5babdb5b1b5,0x7b50cdbeb1b0cebd,0x5bab1b5b5b771b5b,0x8b8b5b5b2bcbabcb,0xb1b1c8b545b5b50b,0xb5b5b4b1b1b4b5b5,0xb1c4b1e5b2c5b5b4,0x1b5b4b77beb2c5b5,0x6b3c5b4b6b71c]) s43_cfg s43_l_3 s43_n_3 rfl (by decide +kernel)
def s43_x_4 := toC16 s43_d_4
theorem s43_n_4 : 53 = s43_d_4.length := by decide +kernel
def s43_d_5_0 : List (List Nat) := [[w52,w28,w2,w29,w43],[w109,w34,w0,w1,w2,w43],[w52,w64,w2,w59,w43],[w52,w110,w2,w29,w43],[w52,w1,w2,w29,w44,w43],[w75,w64,w2,w59,w43],[w0,w107,w64,w2,w59,w43],[w66,w0,w64,w2,w59,w43],[w0,w64,w2,w44,w43],[w79,w0,w1,w29,w44,w43],[w52,w68,w1,w2,w29,w43],[w0,w68,w64,w2,w43],[w35,w52,w64,w2,w43],[w80,w35,w64,w2,w43],[w35,w0,w107,w64,w2,w43],[w35,w0,w64,w2,w43,w97],[w66,w35,w0,w64,w2,w43],[w70,w35,w0,w64,w2,w43],[w111,w0,w64,w29,w43],[w83,w0,w64,w2,w43],[w83,w0,w1,w2,w85,w43],[w112,w52,w2,w29,w43],[w73,w0,w64,w2,w29,w43],[w52,w0,w64,w2,w85,w43],[w52,w86,w2,w29,w43],[w83,w1,w84,w29,w43],[w52,w86,w84,w29,w43],[w52,w64,w84,w29,w43],[w52,w1,w87,w84,w29,w43],[w52,w1,w84,w85,w29,w43],[w111,w52,w64,w29,w43],[w52,w64,w2,w89,w43],[w52,w90,w2,w29,w43],[w52,w1,w2,w85,w89,w43],[w83,w52,w64,w2,w29,w43],[w83,w52,w64,w2,w43],[w83,w52,w1,w2,w85,w43],[w113,w83,w52,w1,w2,w43],[w52,w64,w91,w2,w29,w43],[w73,w52,w64,w2,w29,w43],[w52,w107,w64,w2,w29,w43],[w70,w52,w64,w2,w29,w43],[w52,w64,w2,w39,w43],[w36,w52,w64,w2,w43],[w52,w64,w2,w85,w29,w43],[w52,w64,w2,w85,w43],[w113,w52,w64,w2,w43],[w93,w52,w1,w2,w29,w43],[w52,w114,w2,w29,w43],[w52,w1,w2,w29,w94],[w52,w95,w1,w2,w29,w43],[w52,w1,w85,w29,w71,w43],[w52,w1,w29,w71,w43],[w52,w92,w2,w29,w43],[w0,w64,w2,w115,w43],[w0,w116,w64,w2,w29,w43],[w96,w107,w64,w2,w29,w43],[w70,w96,w64,w2,w29,w43],[w96,w64,w2,w85,w43],[w96,w1,w85,w29,w71,w43],[w67,w0,w64,w2,w29,w43],[w75,w0,w117,w2,w29,w43],[w118,w75,w0,w2,w29,w43],[w75,w0,w2,w29,w43,w97],[w66,w75,w0,w2,w29,w43],[w75,w0,w64,w2,w85,w43],[w0,w64,w119,w29,w43],[w0,w64,w69,w2,w29,w43],[w80,w0,w117,w2,w29,w43],[w66,w80,w0,w2,w29,w43],[w80,w0,w64,w2,w85,w43],[w0,w117,w64,w39,w43],[w120,w64,w2,w29,w43],[w36,w118,w0,w64,w43],[w0,w107,w64,w121,w29,w43],[w76,w0,w107,w64,w29,w43],[w76,w0,w64,w29,w43],[w0,w107,w64,w2,w39,w43],[w36,w0,w107,w64,w2,w43],[w113,w0,w107,w64,w2,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_5_0 : LevelN true s43_T 5 s43_d_5_0 := levelStep_fast (nl := 53) (nx := s43_x_4) (decHints s43_P 632 [0xb0e5db521b89950b,0xb1bab5b1b551b51,0xb51b540bab955995,0xcb7b557b5b0c5eb1,0xd2ca1b51b1c5b1b,0xe1bab1b1ccb1d51b,0x7a77b7b551e1bab0,0x90b2d0b4600aa72d,0x5b1b3d1b1b00bbbb,0xe1b772b2b1e1bbb,0xa557bbb1b1b5b0e5,0xa51b5eb1b51b550e,0xb57b5b3d1b9c550e,0x1b560f52b4da51b1,0x52b3b2b51b1b5a5d,0x554b0e56b6b56b1b,0x1b773b3b50084b4b,0x1b851b3b8558581b,0xadb55995851e0b55,0xe0b50b5b80e1b04b,0x50be2f8b0b8b8b50,0xc8b558b0b0b33445,0x5e2f58b4c8b8b55a,0x8b8b0b50b0b8b50b,0xe54b56d50bbc8b0b,0x5b558b8b5b5ac8b0,0xc0b3bc0b448b5c5b,0xe54b4b54b7d0b5c4,0x80e56c54b4b554b0,0x580e51bab5b85585,0x5b0e5888bfb38fb5,0xe5ac8b558dbb1b5b,0xd0e58d58bcc4c180,0xb5b9d852b4b8b6c6,0xb8c4f5b4b8870f84,0xf8880f4b84b5b85,0x84b5b4b5b88555b9,0x5c84b8b5b4b4b5b8,0x5b9d2b55881bab4b,0xbb882b4b5b4bdcad,0x84b8b2b885b2b81b,0xb0b4b0b70f0b1938,0xf8f0f0b49940b550,0xf30b40b0b0e48880,0xf0f40b01f0b4ad90,0xb440b0b8b8bdc8b,0x85005588cc84b8b4,0x52b4b5b500773b3b,0x1b2b81b1b88ec2b8,0x85b4b5bfc5bec2b5,0xfbd50c00e1b4fc8,0x7b7b51b5b5bd4f7a,0x1bcbbd1b5b0fcd1b,0x55bb0f51ba0f2b1b,0x1b7b4b6b6b554b0e,0x1b7b5b7702b1b59c,0xb7b51b2ba1f4ba2b,0x6b775b4b5b77b5b5,0x4b7b4b76b6b4bdd7,0x7b4b6b6b554b0e57,0x6b776b0e86bdd6b7,0xbf4f7e4f6b5b4b4b,0xb6b6b4b4b4d2c1e6,0x2b05f4bc0f6b74b4,0x4ba2b3b6b72b7]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5_1 : List (List Nat) := [[w122,w64,w2,w29,w43],[w0,w64,w82,w29,w43],[w0,w64,w2,w85,w97],[w123,w64,w2,w29,w43],[w36,w70,w0,w64,w2,w43],[w70,w0,w64,w2,w85,w43],[w70,w0,w64,w2,w85],[w124,w0,w64,w39,w43],[w0,w64,w2,w94,w43],[w0,w64,w2,w125,w43],[w36,w0,w64,w126,w43],[w127,w0,w64,w2,w29,w43],[w109,w0,w64,w2,w43],[w128,w64,w2,w29,w43],[w0,w103,w64,w2,w29,w43],[w0,w64,w2,w129,w43],[w102,w0,w64,w85,w29,w43],[w102,w0,w64,w29,w43],[w105,w0,w64,w2,w85,w43],[w106,w0,w64,w2,w85,w43],[w0,w64,w85,w71,w43],[w0,w64,w71,w43],[w102,w0,w64,w85,w43],[w130,w64,w2,w29,w43],[w0,w1,w29,w104,w43],[w105,w0,w1,w29,w71,w43],[w102,w105,w0,w1,w29,w43],[w106,w0,w1,w29,w71,w43],[w106,w102,w0,w1,w29,w43],[w0,w107,w1,w29,w71,w43],[w108,w0,w1,w29,w71,w43],[w0,w64,w1,w85,w71,w43],[w102,w0,w107,w1,w29,w43],[w108,w102,w0,w1,w29,w43],[w102,w0,w64,w1,w85,w43],[w131,w102,w0,w1,w85,w43],[w102,w50,w0,w85,w29,w43],[w0,w107,w92,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_5_1 : LevelN true s43_T 5 s43_d_5_1 := levelStep_fast (nl := 53) (nx := s43_x_4) (decHints s43_P 269 [0xd2b2b4b7b551b0e5,0xb6b6b3e2b5d7b7bc,0x2b7b2b2b7bb0f2b2,0x2e52bd0f2b2b4bed,0x2b3b2b2b4b4b551b,0xe2bec9d03b76b2b,0x2b7b7b4b002b2bfd,0x76b11f0e6b10f00f,0xb76b5b4b5b0e720f,0x4b8880f4b81b1b74,0xe74b0e77b7b6b6b7,0x2b5b4b1b1b0074b0,0x4b8820f6b2e7002b,0x3b1b1b6b776b7b5b,0x51b2e54b4b77003b,0x11f2b6b2b2b6b6b5,0x3b6ba2b2b1b1b6ba,0x6ba700a2b06ba03b,0xba6b4b4b3ca6ba6b,0xf1b30f881b4baa4,0xcfcad5b40f5b30f4,0xea4b00fedaa74b77,0x1e5bdc5b1e71e5b0,0x4b1e7fd4b4b7c3e7,0xb6b4b4b3c3c7aa4b,0x8551b2e5aa10f4b6,0x3c7720fa74482b4b,0x50f77c6b40f0b30f,0x74b6b40e750f77c4,0x2b4ba4b7]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5 : List (List Nat) := (s43_d_5_0 ++ s43_d_5_1)
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := (LevelN_append s43_l_5_0 s43_l_5_1)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 118 = s43_d_5.length := by decide +kernel
def s43_d_6_0 : List (List Nat) := [[w13,w0,w64,w2,w29,w43],[w52,w1,w2,w14,w29,w43],[w0,w28,w2,w29,w43],[w124,w0,w1,w14,w29,w43],[w0,w1,w2,w87,w29,w43],[w0,w1,w2,w132,w29,w43],[w34,w0,w1,w126,w2,w29,w43],[w124,w34,w0,w1,w2,w29,w43],[w52,w1,w2,w29,w59,w43],[w0,w64,w2,w59,w43],[w0,w110,w2,w29,w43],[w0,w1,w2,w29,w44,w43],[w0,w133,w2,w29,w43],[w0,w1,w61,w29,w43],[w0,w1,w134,w29,w43],[w0,w1,w2,w29,w135,w43],[w0,w68,w1,w2,w29,w43],[w35,w52,w1,w2,w29,w43],[w35,w0,w64,w2,w43],[w0,w1,w84,w29,w43],[w111,w0,w1,w29,w43],[w83,w0,w1,w2,w29,w43],[w96,w52,w1,w2,w29,w43],[w96,w52,w1,w2,w29],[w52,w0,w64,w2,w29,w43],[w52,w0,w1,w2,w85,w29,w43],[w52,w1,w2,w84,w29,w43],[w52,w1,w84,w29,w43],[w111,w52,w1,w29,w43],[w52,w1,w2,w29,w89,w43],[w83,w52,w1,w2,w29,w43],[w52,w64,w2,w29,w43],[w52,w1,w2,w29,w39,w43],[w36,w52,w1,w2,w29,w43],[w52,w1,w2,w85,w29,w43],[w113,w52,w1,w2,w29,w43],[w0,w1,w2,w115,w29,w43],[w136,w0,w64,w2,w29,w43],[w112,w0,w2,w29,w43],[w96,w112,w2,w29,w43],[w96,w64,w2,w29,w43],[w96,w1,w2,w85,w29,w43],[w75,w0,w64,w2,w29,w43],[w80,w0,w64,w2,w29,w43],[w0,w117,w64,w2,w29,w43],[w118,w0,w64,w2,w29,w43],[w0,w107,w64,w2,w29,w43],[w0,w64,w2,w29,w43,w97],[w66,w0,w64,w2,w29,w43],[w70,w0,w64,w2,w29,w43],[w0,w64,w2,w39,w43],[w36,w0,w64,w2,w43],[w0,w64,w126,w2,w29,w43],[w124,w0,w64,w2,w29,w43],[w0,w64,w2,w85,w29,w43],[w0,w64,w2,w85,w43],[w137,w0,w64,w2,w29,w43],[w113,w0,w64,w2,w43],[w0,w114,w2,w29,w43],[w124,w0,w1,w29,w39,w43],[w0,w1,w2,w29,w94,w43],[w41,w1,w2,w29,w43],[w138,w1,w2,w29,w43],[w0,w139,w2,w29,w43],[w0,w1,w2,w125,w29,w43],[w36,w0,w1,w126,w29,w43],[w109,w0,w1,w2,w29,w43],[w140,w1,w2,w29,w43],[w141,w1,w2,w29,w43],[w0,w142,w2,w29,w43],[w0,w1,w2,w143,w43],[w144,w0,w1,w2,w43],[w145,w1,w2,w29,w43],[w128,w1,w2,w29,w43],[w0,w1,w2,w129,w29,w43],[w105,w0,w1,w2,w85,w29,w43],[w106,w0,w1,w2,w85,w29,w43],[w0,w1,w85,w29,w71,w43],[w0,w1,w29,w71,w43],[w102,w0,w1,w85,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6_0 : LevelN true s43_T 6 s43_d_6_0 := levelStep_fast (nl := 118) (nx := s43_x_5) (decHints s43_P 2366 [0x50e00ea55b57b577,0x55a577a5b52b55ba,0x932233253a4b1e78,0x59599db950b49383,0x1149898440b43358,0xe61e9db2e91e62e9,0x30e21ea5e65e7a71,0xba227762a262723,0x41669764a67a6644,0x3b7641e949a92121,0xe646420e627a3b7,0x3266734a66a00a64,0x73b741e30b314121,0x66a00a0e62627a3b,0x6393282ab0392382,0xeb85939380e353a2,0xb994595990c90e5,0xb1b51b1c5911cb33,0x1b51beb501b01ea1,0x7b0d7b2c0501ea1b,0x5e91e01d01ea72e0,0x3b01e0b1e90c91e0,0x1e0b1e01e1b3b0e0,0x99191cb10091b1e0,0x3b1b001d01b1e9cb,0xb622d260b623b1b,0xa83e32e05e35e00b,0x1e01e53b0e03b01e,0x3e01e672e31e01ea,0xe01e73e01e60b2e3,0x1e01e21e31e01e61,0x1e01e43e01e242e3,0x81313300531e01e2,0x2623b53b50081e31,0x90b990101bb15e06,0x621b3b3b1b1e9bb8,0xb1b3d81b99300326,0x33490b9595939881,0x9300330b0b3bb119,0x53b1b1b0e0559c85,0x53d3e1b7a7a1b53b,0x51b1ea51b4d51b1b,0xf5baa5b1b1b51b9c,0xe3a5ba5b4cac5d60,0x60b2e30b2e33e672,0x44a5e67442e7a73e,0x1e5bc54ae300fe2a,0x53b3b511300815e4,0xe383389009332662,0x9559985c556d8580,0x5353898949497d59,0x558838344330b433,0xe90e181184114511,0x41e58540b0b4be3b,0x7556c57b0e50b40b,0x6d850e055bc6b57a,0xeb855858585851b5,0x5b8558855859c855,0x93935c090034a8fb,0x343441e35340bfb8,0xb8d0b540b0b4438b,0x40b43358b50b50b0,0x91140b80b8b1e40b,0xb33cc2e343352e3,0x2e570f0e50b0b9d5,0x4480f0b8b0b8b544,0x39e43438b4490f0b,0xe3535e41e5ad547e,0x1f80e5dc85838383,0xb8ec330b40b42e50,0x340b0b41e538911c,0x380e3cc8b3bb1193,0x5cda0f55bdfc580e,0x4b570f8b5a1f5b0f,0x4b0e8bdfc5dc85ad,0xf2b2bdd0e54b8b8b,0xb4bd0f8b8ed84bc0,0xf82b800ffd4b2b2,0xb440b11f30b340b1,0xf0bf2f88ed8f2f0,0xb40b0e450b50b0b2,0x34114130f40b1e40,0xbf0f0b50b30b40f,0xbf0f40b40b4111e4,0xf1e40b48b8bd0f8,0x2b18a0fec93cb349,0x42b2b00ffd2b52b5,0x1e180e14e450f7c4,0x1f2b80e58839bb38,0x18cd848b18111e42,0x30e18448810f82b,0x1f853b53b5113303,0x1011011446262553,0xb775b1f57b58c551,0xe51b531f850e0556,0xb1b2e982b5b85582,0x1b1b551e1b81b1e0,0x1e97d9982e90b1e9,0x90b991b991e85e0b,0xb81b1e0b7d2e982e,0x1b881b1e85e0b5e1,0xb1b81b1b81b81b88,0x1b4b5b5b4b8c0e81,0xb2e851f2b2b41f0e,0x3e861f85b2b2b4b5,0x2b52b52b10e83989,0x3e40b71f448861f8,0xb7751b0e581e1811,0x58503f52b51b1b56,0x1fc1f80e51c85585,0x881f5b8f1fe1f55d,0x13f6b57a7551b0e5,0xf52b53b3b50e053b,0x2f854d80e580e523,0x22f5b812f7b557b0,0x6ba02fc1f1b51b58,0xb0e7a6b774b4b5ba,0x4b776b77a4b2b2b6,0x5a4ba6b7a32fa74b,0xb7733f56b1b81b6b,0x6b3b3b6b0e073ba6,0x4b5ba7bd1f4b2b2b,0x77a7b4b0e7a76b4b,0x1b51b5a4b6ba42fa,0x6b2b2b41fdd60f2c,0x2b63f6b53f7a743f,0x7b2b2b4b4b7b7b0e,0x2f9b62f52f7b2b2b,0xb52b2b5d7b7be1f7,0x2b2b82b1b51b73f2,0x6b4b7b2b7b0e2b7b,0x2b7ba2b72b783f2b,0x3b03b2b3b2b2b82f,0x1b81b2b52b2b02b0,0x6b772b9b2b93f52b,0x12ff1f2b2b9b9b2b,0x4b4b2b7b3e2bac0d,0x6b2b2b51b1b52b2b,0xb007b03b3b2b6b77,0xb51fc0f4c7b9b7b3,0xb2b7b2b7b2b2b7b4,0x7b7bb2fa2f7b92f7,0xe8ed81b2e01e71e8,0xb52f06b01e732f71,0x791f1e70707b4b7,0x73b2e71b771e0c2f,0xb85ba3f2e70e073b,0xb85b8d0f5b82e785,0x2f4b4b62f42f2e75,0xba1b51b51e7d2f79,0x6b6b15f7b6b4b4b5,0x3fa6b0e00ea2b77a,0xb72ba7d2fa77a77b,0xc3f52b1b81b2b5a4,0xe00ea2b25f2b7b2b,0xb5ba6ba77d3fa2b0,0xb7a91fa0e76ba2b2,0x81b51b5a2ba772,0xb02b3b2b3b9b8fd8,0xa7f3fe3f0ea7a7b7,0x81f0e02b2e02ba00,0x1b804f8aa4b822f8,0xf82b800ffb1b814f,0x2b3b9b9b4baa4b61,0xa2f2b82f2b9b3b2b,0xf4b34f24f7a4bb2f,0xb850e0a2ba4b7a44,0x3b3b2b54f52b1b81,0xb80e09b02ba77a9b,0x2e02ba07b2b02b82,0x89b2e07002b2e01b,0xf1ea1e810f81ea1e,0xe61e71ea7b2b2b72,0x1e61e0b20f0b1e01,0xe61e01e73b0e03b0,0x264f62a270e21e01,0x2667791fa7440b66,0xe430f40b9393642,0x63b73b700c2f076,0x5e0640e6420e620e,0xe21e9491e01e21e9,0x4223e01e43e020b1,0x31e01e21e31e00e2,0x21e01e43e01e242e,0xe41e01e21e81e01e,0x1e43b0e03b01e23,0x4493931e0402e22e,0x20277a3fa73b73b7,0x26764a6620021e60,0x2fa74420b612264f,0xb3b6b3993620077d,0xaab60060e20026b3,0xe34422aab3fa6b44,0x7a71e63e12e32e61,0xe61e91e15e61e11e,0x11e7a71e63e11e91,0xb42e61e71e15e61e,0xe11e7a71e63e11e0,0xe71e11e616641e61,0x71e63e11e0b42e61,0xe616641e61e11e7a,0x11e61e700fe01e11,0xe23e91e61e11e63e,0xe1b81b1e23e11e91,0x3221e31e15e21e11,0xc3f51e23e11e30e2,0x932a1e15e21e11e5,0xfa2b3b2b3b2b1193,0xe2a200e2a02aad3,0x885c94a110660221,0x14f83984f74f04f3,0xb94f0b74fa4f94f,0x55f745f735f71f7c,0xa40ea21e41ea24fa,0xf0b1e61e0b1e7a44,0xe734fa770b0b4450,0x6a44a3e674473e62,0x4f3c84f446a0e41e,0xf6b75f6b65f443ca,0x44a5f95f44fe3f85,0xa1e4a]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_1 : List (List Nat) := [[w102,w0,w1,w29,w43],[w146,w1,w2,w29,w43],[w147,w1,w2,w29,w43],[w0,w148,w2,w29,w43],[w0,w1,w149,w29,w43],[w150,w0,w1,w29,w43],[w151,w1,w2,w29,w43],[w130,w1,w2,w29,w43],[w0,w92,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_6_1 : LevelN true s43_T 6 s43_d_6_1 := levelStep_fast (nl := 118) (nx := s43_x_5) (decHints s43_P 178 [0x43caa3c1e6b00fe2,0x5e46b6baaf3f6b3e,0x13e01e43e11e05e3,0xe05e91e01e11e01e,0x1e01e13e01e43e11,0x11e01e41e81e01e1,0x1e13b0e03b01e43e,0xe21e81e0101e11e0,0x1e13e01e23e11e01,0xe05e61e0101e21e0,0x3e03e11e01e71e61,0xb1e43e1be91e01e1,0x35e11e41e11e1b81,0x11e554f51e43e1be,0xe01ea1e85e11e41e,0xe03b01ea1e821f81,0xa1e07b2b2bb5f3b0,0x1e01e]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6 : List (List Nat) := (s43_d_6_0 ++ s43_d_6_1)
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := (LevelN_append s43_l_6_0 s43_l_6_1)
def s43_x_6 := toC16 s43_d_6
theorem s43_n_6 : 89 = s43_d_6.length := by decide +kernel
def s43_d_7 : List (List Nat) := [[w13,w0,w1,w2,w29,w43],[w0,w1,w2,w14,w29,w43],[w24,w0,w1,w2,w29,w43],[w25,w0,w1,w2,w29,w43],[w34,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w59,w43],[w62,w0,w1,w2,w29,w43],[w35,w0,w1,w2,w29,w43],[w52,w0,w1,w2,w29,w43],[w52,w1,w2,w29,w43],[w0,w1,w2,w29,w43,w152],[w136,w0,w1,w2,w29,w43],[w96,w0,w1,w2,w29,w43],[w96,w1,w2,w29,w43],[w0,w64,w2,w29,w43],[w0,w1,w31,w2,w29,w43],[w0,w1,w2,w29,w39,w43],[w40,w0,w1,w2,w29,w43],[w36,w0,w1,w2,w29,w43],[w0,w1,w126,w2,w29,w43],[w0,w1,w2,w29,w43,w153],[w124,w0,w1,w2,w29,w43],[w154,w0,w1,w2,w29,w43],[w0,w1,w2,w85,w29,w43],[w0,w1,w2,w29,w43,w155],[w137,w0,w1,w2,w29,w43],[w113,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 89) (nx := s43_x_6) (decHints s43_P 1652 [0xe20b23b23b0e2622,0x340e210e20b20203,0xb51e246e32e2321e,0x731e45e21e457a7d,0x39a32e2662329939,0x620e6729939ab399,0x73b63b0e63b6eb67,0x6626a20e67442e7a,0xe60606a660c2662,0x60e2a44a6610e6cb,0x60603e6763b63b0e,0x2272e31c0e610e6a,0x20b2e30b2e323266,0x262627442e7a7266,0x23b0e2622a44a626,0xe2820203e21b23b,0x93232e2939340e21,0x1b20b1e299394393,0x220b2e21e41b7a78,0x33b0e30e01e40e24,0x393323636323533b,0x300e3a3e3831310e,0x8550b0b584e30e0,0xb0d0b2c0b00a3e50,0x939399391b308080,0xb99391d3093e030,0xbb01b3e02d01b01e,0x1b51b3b03b0e03b0,0x5e01e0b62e022e05,0xb3b1e031e010e03d,0x4d61e09c5003b03,0x35d0e013e060f21e,0xa82e3032e01e352e,0xba1e01e53e0a0b0b,0x93b93b0e94e00ba0,0xe90e3296969291b,0xb39939393ac9191,0xb99394c3030e0339,0xb51b00bc81b1b1e0,0x82e0b000b51b51b1,0x533b33b0e30e1080,0xe35c233636d63323,0xe350e39337d30300,0x1d0e340e3ab0e350,0xfb6c330e1314c0e3,0x45112e58d540b0b4,0x53811cc41140b40b,0xf380f4370f9d353,0x48c54e0ffb6cad39,0x45112b8c58c5dc8c,0xbd11fc4114ec401f,0xe131939393939393,0x51b581b1e4e0f193,0x43b0e13b11b2e11b,0x82e161216122e11e,0xb0e18c32e100e101,0xe121616121513b13,0xe19e30e1a0f10100,0x41e11e5cd51e4132,0x93b93b3b1e98e11e,0xe929696929b0f1b9,0x1b3991b1e3890900,0x39983990b3994399,0xb4130e1fb6c33998,0x11b1b51b581b40b0,0x811841140b40b451,0x90b9a1f1b9e0f1b9,0xb0b48cfb6c89894,0x2be0f1b81bdde0f4,0xf41140b40b41b11,0x8aadb8d0f8ed811c,0x8cd8dc8dbc802d08,0x10f0e3b00faafddd,0xa040f0a30f20f11f,0xb1f31fa21fa50f7c,0xe20b776b51f041f0,0xb00a0e2a1e23290,0x1e23b2a23b0e23e4,0x26220e01e4a700aa,0x44e20e02040e210e,0x2e026621e740400e,0xb0b4401f0b92e03,0x73e040f07020e672,0x73b03b0e03b061f0,0x1f2662063e020744,0x93e010e003f5e067,0xb3b1e0d1f31e0c1f,0xe0200e1f6b003b03,0xe01e20b77840e013,0x1e43e02a1e23e41,0x61e0400e2422022e,0x63b63b0e630e690e,0x1f0e610e60e20e07,0xb000b0b20e621e7f,0x726620b0b44ec0b0,0xe0227441e7007ca7,0xb040a662681f2020,0x2c3e23290e20b776,0x3b0e24411440ba0b,0xf6b26b1e23b26b2,0x203e241146b7a75,0x12281f2e262213f2,0x420e621e741141e2,0x2e623f6363e11e0b,0xe11e7a7266202f69,0x63b0e63b612f6761,0x2e6221226426623b,0x600e60622f6a61e1,0x2f31e233f94e232f,0x3e22b23b23b0e24,0x20b772b62243f202,0x3e10ba0b0d0e20c2,0x1e12b7a721f2b1e2,0x690e62e16e271f22,0x3e6463b63b0e630e,0xb26621e70e246060,0x720e6424411441e0,0x2266264241141e7a,0x482b89b411412266,0x898363f98353f4aa,0xaa4c0f811fccc800,0xb2b9b9b3b2b9b9b4,0xb9b00b1f31f9b9b3,0x52f6a242b112b9b2,0x446a73f72f2462f,0xe12e00e14114a40,0x303e11e01e41e800,0x1e482f092e083f0,0x3b093f02b01e13e,0x201e11e03b03b0e,0xe0100a2f062e092f,0x1f31e1b2f91e1015,0x61212b13b13b0e19,0x2b82b0e09b112161,0x2b1e43e180081e48,0x40041e12b2b0041f,0x30e090e011e03e1,0x2fb4f003b03b3b1e,0xe89b2e020e060e0c,0x48811bd81e04aa41,0x2b2e051f0b4f04aa,0x3e041141e0402b11,0x1]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_x_7 := toC16 s43_d_7
theorem s43_n_7 : 27 = s43_d_7.length := rfl
def s43_d_8 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_8 : LevelN true s43_T 8 s43_d_8 := levelStep_fast (nl := 27) (nx := s43_x_7) (decHints s43_P 33 [0x1ccb0cebabdb1e3b,0x4d9c3dbb2d1d0d2c,0xcac5d5e3b60f2e3b,0xc8dfb6c7d5c6dbc4,0x9dc]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 9 := lowSearch s43_B s43_l_8 (by decide +kernel)

def s44_T : Nat := 0x77fec0cc77fec0cc
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s44_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s44_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s44_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s44_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s44_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s44_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (0xf0f00000f0f0000,5,[0,1,3],false) := mkSlice (w := 16) s44_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s44_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_8 : SliceProp true s44_R s44_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s44_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_9 : SliceProp true s44_R s44_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s44_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_10 : SliceProp true s44_R s44_T (0xf000f000f000f000,4,[0,1,4],false) := mkSlice (w := 12) s44_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_11 : SliceProp true s44_R s44_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s44_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_12 : SliceProp true s44_R s44_T (0x505050505050505,3,[1,3,4],false) := mkSlice (w := 0) s44_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_13 : SliceProp true s44_R s44_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false) := mkSlice (w := 1) s44_B s10_B s10_L (by decide +kernel)
def s44_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f00000f0f0000,5,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xf000f000f000f000,4,[0,1,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x505050505050505,3,[1,3,4],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_13
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,1)]),(6,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(6,[(1,0,1)]),(6,[(2,0,1)]),(9,[(0,0,1)]),(6,[(3,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(0,[(3,0,3)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(10,[(0,0,2)]),(0,[(3,0,3),(1,0,2)]),(6,[(0,1,2)]),(0,[(3,1,3)]),(6,[(1,1,2)]),(6,[(2,1,2)]),(6,[(3,1,2)]),(0,[(0,1,3),(1,1,3)]),(6,[(0,1,2),(1,1,2)]),(10,[(0,0,1)])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,3,6,7,14,15,17,18,19,20,21,22,23,24,25,26,28,29,30],[0,1,4,5,8,9,10,11,12,13,16,27,31])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x4,0x8,0x40,0x80,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s44_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x8000000,0x80000000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 41 41 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[4,2,5,8,0,3,1,6,7,9,10,11,12,33,36,34],[31,13,14,35,22,17,37,19,58,18,29,30,28,47,43,48],[49,52,60,63,64,90,41,44,45,46,50,51,53,54,56,57],[59,61,62,66,76,82,97,99,105,40,106,116,163,42,68,69],[70,71,73,84,89,94,110,113,25,117,140,147,158,167,55,23],[65,67,75,79,80,88,92,98,100,108,109,112,114,115,119,122],[123,151,155,169,72,74,77,78,81,83,85,86,91,93,95,96],[101,102,103,104,107,111,125,126,127,128,132,137,138,141,162,164],[165,166,87,38,15,21,118,120,121,124,129,130,131,136,145,146],[150,152,153,161,170,171,172,173,174,175,176,178,180,182,183,185],[213,225,20,27,133,134,135,139,142,143,144,148,149,154,156,157],[159,160,168,177,179,181,188,189,190,191,193,196,198,199,200,202],[205,207,209,210,214,216,217,218,219,223,224,227,231,236,237,238],[239,240,241,242,244,245,249,24,32,39,16,26,184,186,187,192],[194,195,197,201,203,204,206,208,211,212,215,220,221,222,226,228],[229,230,232,233,234,235,243,246,247,248]]
def s44_d_4 : List (List Nat) := [[w156,w1,w2,w59,w43],[w157,w1,w2,w29,w43],[w158,w1,w159,w2,w29],[w160,w1,w2,w29,w43],[w158,w1,w2,w29,w44],[w108,w158,w0,w2,w29],[w161,w1,w2,w29,w43],[w162,w1,w2,w29,w43],[w108,w0,w163,w2,w43],[w164,w1,w165,w2,w29],[w68,w1,w165,w2,w29],[w166,w1,w2,w29,w43],[w167,w64,w2,w59,w43],[w168,w52,w1,w2,w29],[w169,w0,w2,w170,w43],[w171,w172,w2,w29,w43],[w83,w64,w172,w2,w43],[w173,w1,w2,w29,w43],[w73,w1,w84,w29,w43],[w174,w1,w84,w29,w43],[w174,w1,w2,w89,w43],[w167,w64,w84,w29,w43],[w50,w167,w84,w29,w43],[w167,w64,w2,w89,w43],[w171,w1,w84,w29,w43],[w83,w64,w1,w84,w43],[w173,w1,w84,w29,w43],[w83,w52,w1,w2,w175],[w173,w64,w1,w2,w43],[w52,w64,w1,w176,w43],[w177,w52,w1,w2,w43],[w111,w178,w1,w29,w43],[w179,w178,w1,w29,w43],[w178,w1,w2,w85,w43],[w180,w52,w1,w29,w43],[w131,w173,w1,w2,w43],[w173,w1,w176,w29,w43],[w173,w181,w1,w29,w43],[w111,w173,w1,w29,w43],[w173,w1,w182,w29,w43],[w183,w173,w1,w29,w43],[w184,w1,w176,w29,w43],[w185,w52,w1,w29,w43],[w52,w1,w186,w2,w43],[w96,w1,w187,w186,w43],[w188,w1,w176,w29,w43],[w188,w181,w1,w29,w43],[w189,w64,w1,w2,w43],[w0,w64,w190,w71,w43],[w108,w0,w64,w71,w43],[w191,w192,w1,w29,w43],[w193,w1,w2,w29,w43],[w194,w195,w1,w2,w43],[w194,w0,w1,w2,w175],[w196,w197,w1,w29,w175],[w83,w197,w1,w2,w175],[w198,w1,w2,w29,w175],[w189,w181,w1,w29,w43],[w189,w1,w2,w29,w199],[w189,w1,w200,w2,w29],[w201,w189,w1,w29,w43],[w202,w1,w176,w29,w43],[w202,w181,w1,w29,w43],[w202,w1,w2,w29,w199],[w202,w1,w200,w2,w29],[w108,w203,w2,w29,w43],[w204,w1,w2,w29,w43],[w205,w1,w2,w29,w43],[w206,w207,w1,w2,w43],[w208,w1,w209,w29,w43],[w210,w0,w1,w2,w43],[w194,w211,w1,w2,w43],[w212,w0,w2,w29,w43],[w198,w1,w29,w71,w43],[w108,w213,w2,w29,w43],[w213,w1,w29,w71,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 4 [0x5b35b1b]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 76 = s44_d_4.length := by decide +kernel
def s44_d_5_0 : List (List Nat) := [[w214,w0,w1,w2,w29,w43],[w215,w0,w1,w2,w29,w43],[w216,w0,w64,w1,w2,w43],[w156,w0,w1,w2,w29,w43],[w158,w1,w9,w2,w29,w43],[w158,w1,w2,w29,w59,w43],[w158,w0,w217,w1,w2,w29],[w158,w0,w1,w2,w85,w29],[w218,w1,w2,w29,w43],[w5,w1,w159,w2,w29,w43],[w219,w1,w2,w29,w43],[w5,w1,w2,w29,w44,w43],[w0,w1,w2,w29,w220,w43],[w5,w0,w2,w29,w190,w43],[w108,w5,w0,w2,w29,w43],[w167,w1,w9,w2,w29,w43],[w0,w217,w1,w10,w29,w43],[w0,w217,w1,w2,w221,w43],[w222,w0,w1,w2,w221,w43],[w0,w1,w223,w2,w29,w43],[w0,w1,w163,w2,w85,w43],[w137,w0,w1,w163,w2,w43],[w96,w1,w163,w2,w43],[w0,w217,w1,w163,w2,w43],[w222,w0,w1,w163,w2,w43],[w0,w1,w223,w163,w2,w43],[w224,w0,w1,w163,w2,w43],[w23,w1,w165,w2,w29,w43],[w35,w1,w165,w2,w29,w43],[w225,w0,w1,w2,w29,w43],[w6,w164,w1,w2,w29,w43],[w6,w68,w1,w2,w29,w43],[w6,w112,w1,w2,w29,w43],[w0,w1,w2,w29,w226,w43],[w108,w6,w0,w2,w29,w43],[w0,w164,w217,w1,w2,w29],[w0,w1,w227,w2,w43],[w194,w34,w0,w1,w2,w43],[w167,w1,w2,w29,w59,w43],[w52,w64,w1,w2,w59,w43],[w52,w110,w1,w2,w29,w43],[w228,w52,w1,w2,w29,w43],[w0,w64,w1,w2,w44,w43],[w0,w229,w1,w2,w29,w43],[w0,w1,w230,w2,w29,w43],[w231,w0,w1,w2,w29,w43],[w232,w0,w1,w2,w29,w43],[w222,w0,w233,w2,w29,w43],[w0,w1,w234,w2,w29,w43],[w0,w235,w1,w2,w29,w43],[w222,w0,w133,w2,w29,w43],[w0,w217,w1,w61,w29,w43],[w236,w0,w1,w2,w29,w43],[w0,w1,w237,w2,w29,w43],[w62,w194,w0,w1,w2,w43],[w52,w1,w238,w2,w29,w43],[w222,w0,w238,w2,w29,w43],[w0,w1,w239,w2,w29,w43],[w240,w0,w1,w2,w29,w43],[w168,w0,w1,w2,w29,w43],[w169,w52,w1,w2,w29,w43],[w169,w0,w2,w29,w43,w241],[w222,w169,w0,w2,w29,w43],[w242,w0,w1,w2,w29,w43],[w0,w68,w64,w1,w2,w43],[w35,w52,w64,w1,w2,w43],[w0,w1,w243,w2,w29,w43],[w244,w0,w1,w2,w29,w43],[w35,w0,w245,w1,w2,w43],[w73,w0,w1,w2,w29,w43],[w0,w174,w1,w2,w29,w43],[w167,w0,w64,w2,w29,w43],[w50,w167,w0,w2,w29,w43],[w171,w0,w1,w2,w29,w43],[w83,w0,w64,w1,w2,w43],[w0,w173,w1,w2,w29,w43],[w167,w1,w172,w2,w29,w43],[w83,w1,w172,w2,w29,w43],[w52,w64,w172,w2,w29,w43],[w50,w52,w172,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5_0 : LevelN true s44_T 5 s44_d_5_0 := levelStep_fast (nl := 76) (nx := s44_x_4) (decHints s44_P 187 [0xc3c20f2bc4406520,0x20f1bec11b4dcccb,0xb4ccc00903c20f2c,0xb5904ec298dccc30,0xb45c8652031ba301,0x5c8031b9b1e031b9,0x40d4cfc2c031b9b,0x39240d394cfc392c,0xc23831b945c21650,0x265a830796c1d1d6,0x530116565100140e,0x516522026501041b,0xf6b290b2d0b2d226,0x1652401a0b034231,0x3d4065240465101d,0x4d04d3]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5_1 : List (List Nat) := [[w52,w1,w246,w2,w29,w43],[w247,w52,w1,w2,w29,w43],[w73,w52,w1,w2,w29,w43],[w52,w174,w1,w2,w29,w43],[w167,w1,w84,w29,w43],[w167,w1,w2,w29,w89,w43],[w167,w52,w64,w2,w29,w43],[w50,w167,w52,w2,w29,w43],[w83,w1,w84,w29,w43],[w52,w64,w1,w84,w29,w43],[w50,w52,w1,w84,w29,w43],[w52,w64,w1,w2,w89,w43],[w52,w90,w1,w2,w29,w43],[w248,w52,w1,w2,w29,w43],[w52,w1,w249,w2,w29,w43],[w171,w52,w1,w2,w29,w43],[w83,w52,w64,w1,w2,w43],[w131,w83,w52,w1,w2,w43],[w52,w1,w91,w2,w29,w43],[w50,w52,w64,w1,w2,w43],[w52,w64,w1,w2,w42,w43],[w250,w52,w1,w2,w29,w43],[w52,w178,w1,w2,w29,w43],[w178,w1,w2,w29,w43],[w52,w1,w251,w29,w43],[w52,w1,w2,w29,w175],[w131,w50,w52,w1,w2,w43],[w50,w173,w1,w2,w29,w43],[w52,w173,w1,w2,w29,w43],[w173,w1,w2,w29,w43],[w50,w184,w1,w2,w29,w43],[w50,w52,w1,w176,w29,w43],[w52,w1,w176,w29,w43],[w0,w1,w186,w2,w43],[w112,w1,w252,w2,w29,w43],[w96,w1,w186,w252,w2,w43],[w96,w1,w186,w2,w43],[w50,w96,w64,w1,w2,w43],[w50,w188,w1,w2,w29,w43],[w188,w1,w2,w29,w43],[w50,w96,w1,w176,w29,w43],[w253,w64,w1,w2,w43],[w0,w64,w1,w176,w43],[w0,w64,w1,w200,w2,w43],[w108,w0,w64,w2,w29,w43],[w194,w0,w64,w1,w2,w43],[w108,w0,w107,w2,w29,w43],[w0,w107,w1,w121,w29,w43],[w194,w0,w107,w1,w2,w43],[w177,w0,w1,w2,w43],[w0,w64,w1,w2,w254,w43],[w0,w64,w2,w85,w190,w43],[w0,w64,w2,w190,w43],[w108,w0,w64,w2,w85,w43],[w0,w64,w1,w85,w71,w43],[w0,w64,w1,w71,w43],[w192,w1,w2,w29,w43],[w255,w217,w1,w2,w29,w43],[w222,w255,w1,w2,w29,w43],[w195,w217,w1,w2,w29,w43],[w222,w195,w1,w2,w29,w43],[w0,w217,w1,w251,w29,w43],[w0,w1,w251,w85,w43],[w197,w1,w2,w29,w175,w43],[w0,w217,w1,w2,w29,w175],[w197,w1,w2,w29,w175],[w0,w107,w1,w2,w29,w175],[w108,w0,w1,w2,w29,w175],[w131,w0,w1,w200,w2,w43],[w131,w194,w0,w1,w2,w43],[w253,w181,w1,w29,w43],[w253,w1,w2,w29,w43,w199],[w253,w1,w200,w2,w29,w43],[w50,w189,w1,w2,w29,w43],[w189,w1,w2,w29,w43],[w253,w217,w1,w2,w29,w43],[w222,w253,w1,w2,w29,w43],[w203,w0,w1,w176,w29,w43],[w203,w1,w176,w29,w43],[w203,w181,w1,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5_1 : LevelN true s44_T 5 s44_d_5_1 := levelStep_fast (nl := 76) (nx := s44_x_4) (decHints s44_P 290 [0x796d7cdb5d79db,0x8c7d1b1b997c5d77,0xc7d09cdb6d41f41f,0xd99007751f5d8c09,0xd5d05bd9f1b1b5b8,0xb9c08c1b9061f8d7,0x51f3d2d47930079d,0xf440f5b30f08d4d0,0x479392f5b5b60f50,0x3a2f33233270f5b2,0xf33b5b33b3371f9,0x5b9d60f5b332233,0x981f61f40fc2fb2f,0xdb9d40f22d2f91f7,0x2f950f7adb2f1bad,0x2438380f5b50f99e,0x40e380f39bf2f339,0x3f330074f03f329b,0x9b50f833a1f9b790,0xf0ba0b346443438a,0x4f84fe9f90fa8360,0xb2bac90f7ac880b8,0xb1f26b92213f9aa9,0xb33b750323f11ba,0x4a0f3ba32113ba0b,0xba5b0e343f333f5b,0xf3a0f23f3bd3a0f3,0xd1f202dbcd886bc1,0x9d1fcda1fc1f90db,0xd6c26b93a1f2253f,0xb873f1b8863fa]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5_2 : List (List Nat) := [[w203,w1,w2,w29,w43,w199],[w203,w1,w200,w2,w29,w43],[w50,w202,w1,w2,w29,w43],[w202,w1,w2,w29,w43],[w203,w217,w1,w2,w29,w43],[w222,w203,w1,w2,w29,w43],[w203,w1,w2,w85,w29,w43],[w137,w203,w1,w2,w29,w43],[w0,w1,w200,w176,w29,w43],[w0,w217,w1,w176,w29,w43],[w184,w1,w200,w2,w29,w43],[w256,w1,w200,w2,w29,w43],[w0,w1,w200,w2,w85,w29],[w108,w50,w0,w2,w29,w43],[w0,w217,w1,w257,w29,w43],[w258,w1,w259,w2,w29,w43],[w258,w0,w1,w209,w29,w43],[w206,w260,w1,w2,w29,w43],[w206,w0,w1,w209,w29,w43],[w0,w217,w1,w261,w29,w43],[w0,w217,w1,w2,w262,w43],[w0,w207,w217,w1,w2,w43],[w0,w107,w1,w209,w29,w43],[w194,w0,w1,w209,w29,w43],[w54,w0,w217,w1,w209,w29],[w0,w217,w1,w121,w29,w43],[w0,w107,w1,w2,w263,w43],[w264,w217,w1,w2,w29,w43],[w211,w217,w1,w2,w29,w43],[w0,w217,w1,w265,w29,w43],[w266,w194,w0,w1,w2,w43],[w267,w217,w1,w2,w29,w43],[w208,w217,w1,w2,w29,w43],[w194,w267,w1,w2,w29,w43],[w194,w208,w1,w2,w29,w43],[w108,w54,w0,w2,w85,w29],[w54,w0,w1,w85,w29,w71],[w105,w0,w1,w29,w71,w43],[w106,w0,w1,w29,w71,w43],[w0,w107,w2,w29,w190,w43],[w0,w107,w1,w29,w71,w43],[w0,w1,w29,w190,w71,w43],[w198,w1,w2,w85,w29,w43],[w108,w268,w0,w2,w29,w43],[w108,w0,w1,w29,w71,w43],[w108,w269,w1,w2,w29,w43],[w108,w198,w1,w2,w29,w43],[w213,w1,w2,w85,w29,w43],[w268,w0,w1,w29,w71,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_5_2 : LevelN true s44_T 5 s44_d_5_2 := levelStep_fast (nl := 76) (nx := s44_x_4) (decHints s44_P 100 [0x3f63f23dd203083f,0xd8031bed00dd83f7,0x20c59ad093f1bedf,0x6be1f65fd4d1f0dd,0x9f1f26b965f1fe1f,0xb9a3f655b0f93b6b,0x2fa3f6502f11ba6,0x6ba201bb0f6b9a0f,0xf1b12fa790fbbc0f,0x230acaa12f922fc0,0xb00f91b00f22f8bd,0x2b2]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5 : List (List Nat) := ((s44_d_5_0 ++ s44_d_5_1) ++ s44_d_5_2)
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := (LevelN_append (LevelN_append s44_l_5_0 s44_l_5_1) s44_l_5_2)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 209 = s44_d_5.length := by decide +kernel
def s44_d_6_0 : List (List Nat) := [[w216,w0,w1,w2,w29,w43],[w158,w0,w1,w2,w29,w43],[w5,w1,w9,w2,w29,w43],[w5,w1,w2,w14,w29,w43],[w5,w1,w2,w29,w59,w43],[w96,w5,w1,w2,w29,w43],[w5,w0,w64,w1,w2,w29,w43],[w50,w5,w0,w1,w2,w29,w43],[w5,w0,w217,w1,w2,w29,w43],[w54,w5,w0,w1,w2,w29,w43],[w5,w0,w1,w2,w85,w29,w43],[w52,w1,w9,w2,w29,w43],[w0,w217,w1,w9,w2,w29,w43],[w0,w1,w159,w2,w29,w43],[w0,w1,w10,w29,w43],[w0,w1,w2,w221,w43],[w0,w1,w163,w2,w29,w43],[w0,w1,w163,w2,w43],[w0,w1,w165,w2,w29,w43],[w6,w23,w1,w2,w29,w43],[w6,w35,w1,w2,w29,w43],[w6,w96,w1,w2,w29,w43],[w6,w0,w217,w1,w2,w29,w43],[w6,w0,w1,w2,w85,w29,w43],[w0,w164,w1,w2,w29,w43],[w23,w52,w1,w2,w29,w43],[w23,w0,w217,w1,w2,w29,w43],[w54,w23,w0,w1,w2,w29,w43],[w0,w28,w1,w2,w29,w43],[w270,w0,w1,w2,w29,w43],[w0,w1,w15,w2,w29,w43],[w0,w16,w1,w2,w29,w43],[w34,w0,w217,w1,w2,w29,w43],[w54,w34,w0,w1,w2,w29,w43],[w52,w1,w2,w29,w59,w43],[w0,w64,w1,w2,w59,w43],[w0,w110,w1,w2,w29,w43],[w228,w0,w1,w2,w29,w43],[w0,w217,w1,w2,w29,w59,w43],[w0,w1,w2,w29,w44,w43],[w0,w1,w233,w2,w29,w43],[w0,w133,w1,w2,w29,w43],[w0,w1,w61,w29,w43],[w0,w1,w2,w29,w135,w43],[w62,w0,w217,w1,w2,w29,w43],[w0,w1,w238,w2,w29,w43],[w169,w0,w1,w2,w29,w43],[w0,w68,w1,w2,w29,w43],[w35,w52,w1,w2,w29,w43],[w35,w0,w64,w1,w2,w43],[w35,w0,w217,w1,w2,w29,w43],[w54,w35,w0,w1,w2,w29,w43],[w0,w1,w172,w2,w29,w43],[w167,w0,w1,w2,w29,w43],[w0,w1,w84,w29,w43],[w83,w0,w1,w2,w29,w43],[w96,w52,w1,w2,w29],[w52,w0,w64,w1,w2,w29,w43],[w50,w52,w0,w1,w2,w29,w43],[w52,w1,w172,w2,w29,w43],[w167,w52,w1,w2,w29,w43],[w52,w1,w84,w29,w43],[w52,w1,w2,w29,w89,w43],[w83,w52,w1,w2,w29,w43],[w52,w64,w1,w2,w29,w43],[w52,w1,w2,w29,w42,w43],[w131,w52,w1,w2,w29,w43],[w50,w52,w1,w2,w29,w43],[w0,w1,w252,w2,w29,w43],[w112,w0,w1,w2,w29,w43],[w96,w1,w252,w2,w29,w43],[w96,w112,w1,w2,w29,w43],[w96,w64,w1,w2,w29,w43],[w50,w96,w1,w2,w29,w43],[w75,w0,w64,w1,w2,w29,w43],[w50,w0,w64,w1,w2,w43],[w50,w0,w1,w2,w29,w43],[w0,w107,w64,w1,w2,w29,w43],[w0,w107,w1,w2,w29,w43],[w70,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6_0 : LevelN true s44_T 6 s44_d_6_0 := levelStep_fast (nl := 209) (nx := s44_x_5) (decHints s44_P 1859 [0x655621120e01130,0xe030030320f44bc0,0x4420447b40033c30,0xdc00cc11bc65562,0xb7b2c7b2e0ec094f,0x305c20207b4c1b1,0x2fc3292f9f800dc,0x91b94f0302060602,0x2021b321b9330082,0x8230bec00d2030e0,0x2329280226c0092,0x7b4403030709020e,0xb90230b023c12110,0xab1b9022c424401,0x1f2d024c4bc01d02,0x2030e0203d01b93,0x20244eb232329270,0x22424eb42fc6b9cb,0x5968804041e2eb23,0x2e02231136676f0e,0xa1e592e092e01e59,0x1ea5e58a4f84d8a8,0x8a32e03e11e032e0,0xea1e185d8db1e18a,0x212132e010101e11,0xb447c0065568380b,0xee037d36d9b331b0,0x89c89b81b8380b8c,0xb8d0b9b0b1b851f,0xf09b1b9b1b0b61f,0x1e040f04cb404003,0x117c6556882424cb,0xe0990205c20e050f,0xf2320030f0e0330,0xe10e0990200d206,0xb92f2000b240f00,0x3007700990020203,0x270f2cb4408c3003,0xb9209cdb74deb003,0x8206d17c0a2f07a1,0xf0e2424ab41b971f,0x604401e2ab329260,0x399ab9d223113655,0x442323272920e023,0x44220030099008ab,0x60207b6b9029d40,0x311365565521b226,0xe620335594f441b,0x80e188681e565508,0x230e28a4f448b2f3,0xe01b553380e5821b,0x1e59090806060680,0x684476f811a6556,0x1a65565590050e06,0x230305541f446ba1,0xf0200830c2f11b90,0x2f391f202030e081,0x44d0f009227ad22d,0x1391f1330b300b02,0x20201e2fa18110b1,0xf1e16556112d2f0e,0x11081e20110b4480,0x448182e16680e586,0xe182ad110e28f2f,0x26c03f1180f6b920,0xe2d0f22424d0f411,0xb0b874f880f1e2f1,0x41499560af659560,0x1301183e080e02e1,0x90f1e16556a1f81e,0x65561130013e0844,0x13f0b110b44ac1e1,0x32e03e11e532e0a1,0xb86f0bb1f1e11e5,0x40011301e11e51e1,0xb823f8ac31e04340,0xf3e14145656a10b0,0xf11b9207b1fac1a0,0x890e243f10102233,0x810086556bd0e838,0xb0e120844c1f01,0x1f44cd0110655622,0x99253f329220b22d,0x214141c473f63f33,0x8cd1e21c329292f2,0xdd220440655683f8,0x29253f243f2020e3,0x99000b1c442007,0x30800b0113fd2011,0xb30b030dd33a388,0x2cd293f2113fda3,0xf1f12028e1f26b9,0xeb00b0804040481e,0x110b65568eb80b00,0x600440e03d424428,0x2442a3f11b0f655,0xfab0081f041f003d,0x3e592e0ababc0f02,0xe71ea1e572e092e0,0xf44011341e75e51,0x244200655612f88b,0x1c322f30e0300303,0x1e31e7be09e20e43,0xa02f0bb0f00b01e7,0x3fd91f202022f1fb,0xc0f87902200800f0,0xe0e0f0e0f1e030ca,0xbc4f32f00eb0b4f0,0xb42f33d4f7997ebe,0x2f79970e0e0f244e,0xe0f0ab442e4f335,0xb00c3f00b3f41f0e,0x3f2e0ababe3fd3fa,0x91b700f4f2e0700b,0x1e715f5b5b05f1b9,0x3e0c3f05e791b91b,0x6f3396f3f3f30303,0x44d0f3d0f009737a,0x725f42fb6f52f032,0xb00b4f1c44200799,0xf04f30e030e0f4f5,0x2f52f0c6f01c1c14,0x304ff3f2b05fd3f3,0xb442b4bf0f79971e,0xb5b1e2bf0f3324f2,0xb0e324f33d6f0308,0xf303448b33973734,0xf9372b30033f6fe6,0xf3b30e41e3773335,0x1f1e314f33b5b45,0x5f17f07f033b5b33,0x965f7330062f42f5,0x44b2bf0f77bb975f,0x33bb15fe3fc4f4b4,0x4800e28301f3f0f,0xcb38980e2cb23424,0x8127f38655856688,0x70f0e4200440811,0xe204403113655622,0x339927b3292270f0,0x3272f272f0e27b7b,0xa4fcbcb339922cb2,0x2e347f337f71e977,0xe272f272f2044cb,0x1e37997227b22329,0x2327b7b33997b440,0xb311f7997332b1e3,0x2b9b311f0e32b442,0x733223367f357f23,0x4b311f77bb0e985f,0x20e311f4b0e34b44,0x118834f380b033c3,0xf44f0e810fa8114,0x110080e2801111ff,0xb4b448186680e586,0x64ffba54f40e1834,0xb21f2b2b20200b0b,0xb82f662b0e577f63,0x44102202b2b1e0b4,0xe2b0b0b44865561,0xb0b2b0e0b]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6_1 : List (List Nat) := [[w0,w64,w1,w2,w42,w43],[w0,w64,w217,w1,w2,w29,w43],[w0,w64,w1,w2,w39,w43],[w36,w0,w64,w1,w2,w43],[w0,w64,w1,w2,w85,w29,w43],[w0,w64,w1,w2,w85,w43],[w113,w0,w64,w1,w2,w43],[w0,w217,w1,w2,w29,w42,w43],[w0,w1,w2,w29,w254,w43],[w255,w1,w2,w29,w43],[w195,w1,w2,w29,w43],[w0,w64,w1,w2,w29,w43],[w0,w1,w251,w29,w43],[w0,w1,w2,w29,w175,w43],[w0,w1,w2,w29,w175],[w131,w50,w0,w1,w2,w43],[w131,w0,w217,w1,w2,w29,w43],[w131,w0,w1,w2,w85,w43],[w50,w253,w1,w2,w29,w43],[w253,w1,w2,w29,w43],[w50,w203,w0,w1,w2,w29,w43],[w50,w203,w1,w2,w29,w43],[w203,w1,w2,w29,w43],[w50,w0,w1,w176,w29,w43],[w0,w1,w176,w29,w43],[w50,w0,w181,w1,w29,w43],[w268,w0,w1,w2,w29,w43],[w50,w0,w1,w200,w2,w29,w43],[w0,w1,w200,w2,w29,w43],[w50,w0,w217,w1,w2,w29,w43],[w50,w0,w1,w2,w85,w29,w43],[w258,w0,w217,w1,w2,w29,w43],[w0,w217,w1,w259,w2,w29,w43],[w206,w0,w217,w1,w2,w29,w43],[w260,w0,w217,w1,w2,w29,w43],[w0,w217,w1,w209,w29,w43],[w0,w1,w209,w29,w43],[w0,w107,w217,w1,w2,w29,w43],[w0,w217,w1,w2,w29,w263,w43],[w266,w0,w217,w1,w2,w29,w43],[w194,w0,w217,w1,w2,w29,w43],[w194,w0,w1,w2,w29,w43],[w54,w0,w217,w1,w2,w29],[w54,w0,w271,w1,w2,w29,w43],[w54,w272,w0,w1,w2,w29,w43],[w0,w245,w1,w2,w29,w43],[w54,w0,w1,w2,w85,w29],[w0,w114,w1,w2,w29,w43],[w38,w0,w1,w2,w29,w43],[w0,w1,w273,w2,w29,w43],[w0,w274,w1,w2,w29,w43],[w105,w0,w1,w2,w85,w29,w43],[w106,w0,w1,w2,w85,w29,w43],[w0,w107,w1,w2,w85,w29,w43],[w0,w1,w2,w85,w29,w190,w43],[w0,w1,w2,w29,w190,w43],[w108,w0,w1,w2,w85,w29,w43],[w108,w0,w1,w2,w29,w43],[w268,w0,w1,w2,w85,w29,w43],[w0,w1,w85,w29,w71,w43],[w0,w1,w29,w71,w43],[w0,w1,w275,w2,w29,w43],[w0,w92,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_6_1 : LevelN true s44_T 6 s44_d_6_1 := levelStep_fast (nl := 209) (nx := s44_x_5) (decHints s44_P 1204 [0x1895f10b11324f31,0x41442b1a5fa184f8,0x32b313364f1fba0b,0xb0b2b10b6a60b11,0xb63312bfba1a81a,0x1b1b2ba11a88a686,0xb2b60ba6119b2b33,0xb0b48442bafb0ba2,0x12b2b331fba154f0,0x80b440b80e40baa1,0xfa0b0b8d5fc5fb5f,0x80b11311a2bf5fe5,0xa44aa1132b2b11a1,0x41a5f38b20204b8b,0x14568b65a560e848,0xe287f21e15e22e14,0xb97f0b06f1e11e91,0x2e15e01e11e91e10,0xf0b16f1e11ea33e0,0x201e12ea2e10ba7,0x2b1865561132b312,0x1e312ba180e10b44,0x1e51e335f31e11e5,0x51e10b3b0b26f1e1,0x201af01e136f11e,0xb42b2e345f3b3232,0x656a10b3b0b46f43,0x1e15e34e14141ea5,0x3af1e11ea1e32af3,0x2e12ea2e10bb7f0b,0x883381e180e195f8,0xf301fc7f0e8aa811,0xf4726f2b44116f06,0xa12b0e1d7f13ba46,0xb3310e418b0e136f,0x11a3b0ea0b0b8833,0x8e7f6b88991e8038,0x35aff7f84af834f3,0x9891e26afae230e8,0x7af808f833834f38,0x8f83021e31e91e38,0x8828fed1e82381b1,0x48f88af80b838f1b,0xaafee030e89af62f,0xf858f8380b8ed81b,0xd1bed1bed331b8ba,0xf8899883caf368fe,0x810fa86a0e828f18,0xa0e885f65f78f8bb,0x1e975f2e91e59889,0xb888f8aa810fa1e5,0x8e7f6b881ea5e58b,0x780b0e85a838f1b8,0x80e280a0e80ebb7,0xb80b86680e586880,0xb78f448ff7f880e4,0x20daf0362f8844fb,0x4f14144b4b2eaf20,0x4b442b655688c7f4,0xf8b58f08f4b56f88,0xb4487a68f30ca788,0xb20ca98f856f42b2,0x1bb8f0a8f2c7fafa,0xd8fc8f026b902a8f,0xd2bf1bf70bf7b01b,0x9d8f9b8f6b9c8f29,0x766ff8faae8f63e7,0xe71e91e51e966f1e,0x1e75e51e71ea1e53,0x9f2be8f0b73bf3b1,0xf4b109f8ba0b82f0,0x46f76bf2b2b5bf4b,0x8f18bf7bf19f13ba,0x29bf00b19f82fbbf,0xf6556411400abf0e,0xb33fc2f4b4482b82,0xb4b0b0bd7f64f4b4,0x20280b0b766f4e44,0x12b2bf1f0b202080,0x80b442b886556144,0xe10b440b2b2b0b8,0xb0b29f1e0b110b0b,0x32b2020440e739f0,0xb442b1661655611,0x10080e28012b1155,0x48180e611681e561,0xc52e180e583bbbb4,0x8a81e598b2020890,0xb6181668611688b8,0x593b959920208448,0x43b611660b0e1565,0xa53b3baa0b0e53b4,0x9f0331c27aa3b53b,0x4b87a1b59f3021b4,0x69f2b79f21f69f0b,0x4143b8b89f0bb5f8,0xf0b88b8b202082d1,0x1484565688b1e8c5,0x14148bbf31441814,0xba9f29fd5f99f21f,0x21f00dbf0e2cbf03,0xf440b1411465562b,0x4f3b3b71f31f11b7,0xf30e3b0b0b3b98f5,0xf99f856f2b2b7aeb,0x9f77959f949fbbb9,0xf7ae5fb9fa9f89f7,0xe55e9a3e7a61e739,0xe71e51eaf5fa3e71,0x2080381e51e71e51,0xb0e18a81134b2820,0x4414186558566884,0x2b332020118444b1,0xb442b14416556113,0xa10b2b11aa0]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6 : List (List Nat) := (s44_d_6_0 ++ s44_d_6_1)
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := (LevelN_append s44_l_6_0 s44_l_6_1)
def s44_x_6 := toC16 s44_d_6
theorem s44_n_6 : 143 = s44_d_6.length := by decide +kernel
def s44_d_7 : List (List Nat) := [[w5,w0,w1,w2,w29,w43],[w0,w1,w9,w2,w29,w43],[w6,w0,w1,w2,w29,w43],[w23,w0,w1,w2,w29,w43],[w0,w1,w2,w14,w29,w43],[w24,w0,w1,w2,w29,w43],[w34,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w59,w43],[w62,w0,w1,w2,w29,w43],[w35,w0,w1,w2,w29,w43],[w52,w0,w1,w2,w29,w43],[w52,w1,w2,w29,w43],[w96,w0,w1,w2,w29,w43],[w96,w1,w2,w29,w43],[w0,w1,w2,w19,w29,w43],[w26,w0,w1,w2,w29,w43],[w0,w64,w1,w2,w29,w43],[w0,w1,w2,w29,w42,w43],[w131,w0,w1,w2,w29,w43],[w50,w0,w1,w2,w29,w43],[w0,w217,w1,w2,w29,w43],[w54,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w39,w43],[w36,w0,w1,w2,w29,w43],[w0,w1,w2,w85,w29,w43],[w113,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_7 : LevelN true s44_T 7 s44_d_7 := levelStep_fast (nl := 143) (nx := s44_x_6) (decHints s44_P 1511 [0x10e06050506022e0,0x20f04040e0bc010,0x5e0dc2e0cc3e03c0,0x5c4c332c1b991bec,0x1b91b9331bfc7b7b,0x2e2003c0037b30d9,0x2026c02202302020,0xb81d838389890e02,0x121232625252628e,0xe91e32242422d0e2,0x31f5006022e01e31,0x103d11e0660050,0x3e05d04040e0db4d,0x981b7d2e06d6e07c,0x331b8cb88c8380b8,0xe23cb39c91b91b9,0x210e2625252620e0,0x20051f24240e2321,0x302202902207c002,0x1f1e31e922028d02,0xe31e91e330fabab6,0x2e651e62202cc01,0x651e622027022023,0x1e71e350f2e540f5,0x5350e656652e6566,0x1e755454570e5151,0x692f0e560f0e50e6,0x4540e5a51510e565,0x2e00e650e692e075,0x61e7a33a1e672e09,0x30e030e00e11e75e,0x40e020060505060,0x1010e032e0300304,0x31131b991b34e00e,0x1313a2fc9fc9f70f,0x2dc0131391b91b93,0xf0123e1012020220,0xf2e19d11e9220271,0xd0f0b81fc2f2e1b2,0x11e95160e162e10b,0xe101e1414191f5e,0xe2f51161ad0e1d2f,0x80f14143e1661e1,0xa32e0102e11e032e,0xb86f0bf2f1e1a99,0x3f0e24e19a9a92e1,0x6252526274f0e20,0x220a1f24240e20e,0x100e10029022026d,0x11ac31e9220290f0,0x3113b1f1c1c13f33,0x23f0e00e413131e9,0x5033f50060a0f0e0,0x443f01010e06600,0x70e08d0e06c0e04,0x490f0e071f0e070e,0xcd33c1f1e7bd403e,0x3f0d1f05e41e71e4,0x3f073f077063f705,0xf93ffddd1e74bd48,0x1f0e28e41e71e4e1,0x262525262b0f0e2f,0x22ec0404321210e,0x223022702270227d,0x31e72e4bd4042230,0x2a3f25e41e71e41e,0x74bd43232727202f,0x1e71e412f33c0f1e,0x22e5051e698895e4,0xa8a2e651e63e71e9,0xe656652e65661e78,0x5454570e51515a50,0x51e600e520e51e75,0x54540e5a51510e56,0x3e71e90e65661e97,0x5661e71ea0e650e6,0xb23022f1e755e6,0xd133a3fb30b32c23,0xf32b3ddc1fac319,0xb60b5a5a6fb0e1c,0xb40b32fb4fe0f00f,0x4f10baafbc4f0b42,0x2b0b42f00f0b0e1d,0xbafbe4fa152f1a0b,0x3d3f12b1c3fb3faf,0xfd322e102e12e388,0xf3e1d4f18a8a1e3,0xe162e188b8e3f1e,0x4141f4f5e11ea516,0x1115f01e105f23e1,0x661e196f51161f3f,0x3b6fa6f1141444e1,0x1ea1e393f332e15e,0xb3b0b04f125f2e1,0x3081e114f12ea2e1,0xd6f24f28f0f2c6f,0x35f5f6fa680e1e6f,0x3f00f0b6645f0c58,0x17f07f4844b01f8f,0xcd31133a30c3884c,0xb8a80c12f34b3e1f,0xb855f125f0e100f0,0x162fa0ca0ca11a84,0xf027f275f065f14b,0xf1e761f8c1d5c272,0x676e413ff2f81f70,0x1f66775747f537f7,0xf85f167f157f32f1,0xe3f42f1e7410f434,0x41e710f3e455f04f,0xe4054f28244f085e,0x10b01f8675757670,0x88fc410f464f0b18,0xb1f0b0ba2f1e730f,0x10f480b80b1e73e4,0x31e421f2e41e72e4,0x722e102e1311e61e,0x7f2e152f1651e63e,0x6613e61e782f2e17,0x14172e1713e65661,0x5f0e500e520e5114,0x40e51e616a5f0e59,0x930e656639397545,0x4fa0e65663e73911,0x55e610e61e7aa11e,0xf1e739c30d717177,0x43113230c5f230b5,0x5fe5f32fd5f1e73e,0xb3f01f97f06f87ff,0x1f2e462f14f11c3f,0x76767a7f16f57672,0xe14e415e47717175,0xf0e126f0e100e121,0x3411e460e1516136,0xf11e73e41e11e71e,0x12e472e11e41e1d3,0x2e4]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7 := toC16 s44_d_7
theorem s44_n_7 : 26 = s44_d_7.length := rfl
def s44_d_8 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_8 : LevelN true s44_T 8 s44_d_8 := levelStep_fast (nl := 26) (nx := s44_x_7) (decHints s44_P 42 [0xc6ecdc6cc3c20fbc,0xd1d446c0dfc5c4c2,0x7c5ddb4d63d31f62,0x74469c68c67d446d,0x8d4451f]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 9 := lowSearch s44_B s44_l_8 (by decide +kernel)

def s45_T : Nat := 0x55fef0cc55fef0cc
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s45_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s45_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s45_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_3 : SliceProp true s45_R s45_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s45_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_4 : SliceProp true s45_R s45_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s45_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_5 : SliceProp true s45_R s45_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s45_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_6 : SliceProp true s45_R s45_T (0xcccccccccccccccc,4,[0,2,3,4],true) := mkSlice (w := 2) s45_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_7 : SliceProp true s45_R s45_T (0xf0f00000f0f0000,4,[0,1,3],false) := mkSlice (w := 16) s45_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_8 : SliceProp true s45_R s45_T (0x1111111111111111,4,[2,3,4],false) := mkSlice (w := 0) s45_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_9 : SliceProp true s45_R s45_T (0x2222222222222222,4,[2,3,4],false) := mkSlice (w := 1) s45_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_10 : SliceProp true s45_R s45_T (0x303030303030303,4,[0,3,4],false) := mkSlice (w := 0) s45_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_11 : SliceProp true s45_R s45_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s45_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_12 : SliceProp true s45_R s45_T (0x3030303030303030,4,[0,3,4],false) := mkSlice (w := 4) s45_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_13 : SliceProp true s45_R s45_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s45_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_14 : SliceProp true s45_R s45_T (0x555500005555,3,[1,2,3],false) := mkSlice (w := 0) s45_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_15 : SliceProp true s45_R s45_T (0x3300330033003300,3,[0,2,4],false) := mkSlice (w := 8) s45_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_16 : SliceProp true s45_R s45_T (0xcc00cc00cc00cc00,3,[0,2,4],false) := mkSlice (w := 10) s45_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_17 : SliceProp true s45_R s45_T (0xaaaa0000aaaa,3,[1,2,3],false) := mkSlice (w := 1) s45_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_18 : SliceProp true s45_R s45_T (0x505050505050505,3,[1,3,4],false) := mkSlice (w := 0) s45_B s9_B s9_L (by decide +kernel)
def s45_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],true),(0xf0f00000f0f0000,4,[0,1,3],false),(0x1111111111111111,4,[2,3,4],false),(0x2222222222222222,4,[2,3,4],false),(0x303030303030303,4,[0,3,4],false),(0x3333000033330000,4,[0,2,3],false),(0x3030303030303030,4,[0,3,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x555500005555,3,[1,2,3],false),(0x3300330033003300,3,[0,2,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0x505050505050505,3,[1,3,4],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  unfold s45_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s45_s_18
  exact absurd hs (by simp)
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(2,[(1,0,2)]),(1,[(1,1,2)]),(2,[(2,2,3)]),(1,[(3,0,2)]),(0,[(3,0,3)]),(0,[(0,0,3)]),(1,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(2,1,2)]),(7,[(1,1,2)]),(2,[(1,1,2)]),(0,[(0,0,3),(1,1,2)]),(12,[(0,0,2)]),(2,[(3,1,2)]),(2,[(1,2,3)]),(2,[(1,2,3),(1,0,2)]),(2,[(2,2,3),(1,0,2)]),(13,[(1,0,1)]),(0,[(0,2,3),(0,1,2)]),(0,[(3,2,3),(0,1,2)]),(11,[(1,1,2)]),(7,[(2,1,2)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[2,3,6,7,12,13,14,15,17,18,19,20,21,22,23,24,26,28,30],[0,1,4,5,8,9,10,11,16,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x4,0x8,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x40000000]
def s45_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x800,0x10000,0x2000000,0x8000000,0x20000000,0x80000000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 43 43 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[3,9,11,7,2,5,4,1,14,6,8,13,0,12,10,15],[19,28,36,20,16,41,17,25,35,50,55,52,53,56,21,23],[43,44,45,46,47,31,49,51,54,42,18,48,57,58,59,60],[76,87,102,65,70,73,74,77,78,82,86,91,96,99,100,103],[108,24,34,61,62,29,63,64,66,67,68,69,33,79,80,81],[83,88,89,90,92,94,95,97,98,104,106,107,109,30,32,71],[72,75,84,85,93,101,105,110,111,119,120,123,124,125,130,134],[26,27,37,38,39,40,22,112,113,114,115,116,117,118,121,122],[126,127,128,129,131,132,133,135]]
def s45_d_4 : List (List Nat) := [[w276,w0,w2,w29,w43],[w52,w2,w29,w42,w94],[w52,w2,w29,w42,w277],[w52,w29,w42,w71,w43],[w52,w29,w42,w278,w43],[w52,w279,w2,w29,w43],[w52,w280,w2,w29,w43],[w281,w2,w282,w42,w43],[w283,w2,w282,w42,w43],[w96,w284,w282,w42,w43],[w281,w2,w42,w285,w43],[w0,w29,w286,w71,w43],[w287,w0,w1,w29,w71],[w288,w287,w0,w1,w29]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 3 [0x7ba7b]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
def s45_x_4 := toC16 s45_d_4
theorem s45_n_4 : 14 = s45_d_4.length := rfl
def s45_d_5_0 : List (List Nat) := [[w0,w2,w30,w29,w42,w43],[w0,w2,w289,w29,w42,w43],[w0,w2,w87,w29,w42,w43],[w0,w2,w290,w29,w43],[w0,w2,w291,w29,w43],[w292,w0,w1,w2,w29,w43],[w0,w2,w29,w44,w42,w43],[w0,w2,w29,w293,w43],[w137,w0,w238,w2,w29,w43],[w0,w68,w2,w29,w42,w43],[w137,w0,w68,w1,w2,w29],[w35,w0,w294,w2,w29,w43],[w52,w2,w29,w42,w39,w43],[w36,w52,w2,w29,w42,w43],[w52,w2,w29,w42,w295,w43],[w296,w52,w2,w29,w42,w43],[w52,w2,w85,w29,w42,w43],[w113,w52,w2,w29,w42,w43],[w52,w2,w29,w254,w42,w43],[w297,w52,w2,w29,w42,w43],[w52,w1,w2,w29,w94],[w52,w273,w2,w29,w43],[w52,w2,w29,w190,w43],[w52,w1,w29,w71,w43],[w0,w2,w298,w29,w42,w43],[w0,w2,w29,w299,w42,w43],[w0,w2,w29,w300,w43],[w0,w2,w282,w42,w43],[w281,w0,w280,w2,w29,w43],[w0,w280,w2,w29,w43],[w281,w0,w2,w29,w42,w43],[w281,w0,w2,w42,w43],[w283,w0,w2,w29,w42,w43],[w281,w1,w2,w29,w282,w43],[w96,w2,w29,w282,w42,w43],[w96,w2,w282,w42,w43],[w96,w1,w284,w29,w282,w43],[w96,w281,w280,w2,w29,w43],[w96,w280,w2,w29,w43],[w96,w281,w2,w29,w42,w43],[w96,w281,w2,w42,w43],[w96,w2,w29,w42,w285,w43],[w96,w283,w2,w29,w42,w43],[w96,w2,w85,w29,w42,w43],[w113,w96,w2,w29,w42,w43],[w96,w2,w29,w254,w42,w43],[w297,w96,w2,w29,w42,w43],[w96,w2,w29,w190,w43],[w301,w0,w2,w29,w302,w43],[w0,w2,w29,w42,w303,w43],[w0,w304,w2,w29,w42,w43],[w305,w0,w2,w29,w43,w306],[w301,w305,w0,w2,w29,w43],[w0,w2,w85,w42,w39,w43],[w0,w2,w29,w42,w94,w43],[w0,w2,w125,w29,w42,w43],[w36,w0,w2,w85,w42,w43],[w113,w36,w0,w2,w42,w43],[w0,w2,w29,w42,w277,w43],[w0,w2,w307,w29,w42,w43],[w141,w2,w29,w42,w43],[w0,w2,w143,w29,w42,w43],[w0,w2,w29,w308,w42,w43],[w0,w85,w29,w42,w71,w43],[w0,w29,w42,w71,w43],[w102,w0,w85,w29,w42,w43],[w147,w2,w29,w42,w43],[w150,w0,w29,w42,w43],[w151,w2,w29,w42,w43],[w0,w29,w254,w42,w278,w43],[w0,w29,w42,w278,w43],[w309,w0,w29,w254,w42,w43],[w310,w2,w29,w42,w43],[w311,w0,w29,w42,w43],[w312,w2,w29,w42,w43],[w0,w2,w29,w313,w43],[w0,w273,w2,w85,w29,w43],[w36,w0,w2,w29,w190,w43],[w0,w2,w143,w29,w314,w43],[w0,w2,w29,w314,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_5_0 : LevelN true s45_T 5 s45_d_5_0 := levelStep_fast (nl := 14) (nx := s45_x_4) (decHints s45_P 300 [0x1b1b1fc5c92ba1a1,0x4b982b2b9b181899,0x8293b2b1a1b949b8,0xa951a19a5a918991,0xcb8c27c63f53f26c,0x6c5530b882cb9c22,0xbac0d30b0b388ac,0xaa2810e8aa0b0bcb,0x8383ac8c30b80b88,0x14b14b1b1b12130b,0x11b11b1b4b4b170f,0xdb1db0e11b1b1bc1,0x11b0e1dbdb1db0e1,0x1eb17b6beb50beb4,0xb0ca17b0c70f1cc,0xbeb0e1eba1bc11a1,0x7b6b1c11db111c17,0x26b7b26b7ba11cc1,0xa93b2b10ea120e82,0x3b7b292b6c3b0ea1,0x13b7b92b7c83f73f,0xb93f22b222b11a0e,0xa0e1a3f0e2b7b8c3,0xb0e1a113e24b7b11,0xb6b6b2b2b7b9c3b6,0x80e1a1190e291a12,0x3b6293b982b2b9b8,0x91b1b90e21b2b3b9]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_d_5_1 : List (List Nat) := [[w0,w2,w29,w190,w71,w43],[w0,w29,w190,w71,w43],[w102,w0,w29,w190,w43],[w315,w0,w2,w29,w190,w43],[w0,w1,w29,w190,w71,w43],[w131,w0,w85,w29,w71,w43],[w0,w1,w85,w29,w71,w241],[w0,w1,w85,w29,w71,w155],[w102,w0,w1,w29,w190,w43],[w131,w102,w0,w85,w29,w43],[w287,w0,w1,w2,w85,w29],[w287,w0,w1,w2,w29],[w34,w0,w294,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_5_1 : LevelN true s45_T 5 s45_d_5_1 := levelStep_fast (nl := 14) (nx := s45_x_4) (decHints s45_P 25 [0xc3b3b0e8bb2b2b88,0xfb29b2b6bfb2b3bd,0x1924b2c33]) s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_d_5 : List (List Nat) := (s45_d_5_0 ++ s45_d_5_1)
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := (LevelN_append s45_l_5_0 s45_l_5_1)
def s45_x_5 := toC16 s45_d_5
theorem s45_n_5 : 93 = s45_d_5.length := by decide +kernel
def s45_d_6 : List (List Nat) := [[w0,w2,w14,w29,w42,w43],[w0,w1,w2,w30,w29,w43],[w55,w0,w1,w2,w29,w43],[w0,w1,w2,w87,w29,w43],[w0,w2,w29,w59,w42,w43],[w137,w0,w1,w2,w29,w59,w43],[w0,w1,w2,w29,w44,w43],[w0,w238,w2,w29,w43],[w0,w68,w1,w2,w29,w43],[w35,w0,w2,w29,w42,w43],[w35,w0,w1,w2,w29,w43,w155],[w137,w35,w0,w1,w2,w29,w43],[w52,w2,w29,w42,w43],[w52,w1,w2,w29,w39,w43],[w36,w52,w1,w2,w29,w43],[w52,w1,w2,w85,w29,w43],[w113,w52,w1,w2,w29,w43],[w0,w2,w29,w42,w43,w152],[w0,w1,w2,w298,w29,w43],[w316,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w282,w43],[w281,w0,w1,w2,w29,w43],[w96,w0,w2,w29,w42,w43],[w96,w1,w2,w29,w282,w43],[w96,w281,w1,w2,w29,w43],[w96,w2,w29,w42,w43],[w96,w1,w2,w85,w29,w43],[w113,w96,w1,w2,w29,w43],[w0,w2,w29,w42,w302,w43],[w305,w0,w2,w29,w42,w43],[w0,w2,w29,w42,w39,w43],[w36,w0,w2,w29,w42,w43],[w0,w2,w29,w42,w295,w43],[w296,w0,w2,w29,w42,w43],[w0,w2,w29,w42,w43,w153],[w154,w0,w2,w29,w42,w43],[w0,w2,w85,w29,w42,w43],[w0,w2,w29,w42,w43,w155],[w137,w0,w2,w29,w42,w43],[w113,w0,w2,w29,w42,w43],[w0,w2,w29,w254,w42,w43],[w0,w2,w29,w42,w43,w306],[w301,w0,w2,w29,w42,w43],[w297,w0,w2,w29,w42,w43],[w0,w1,w2,w85,w29,w39,w43],[w0,w1,w2,w29,w94,w43],[w0,w273,w2,w29,w43],[w0,w1,w2,w125,w29,w43],[w36,w0,w1,w2,w85,w29,w43],[w113,w36,w0,w1,w2,w29,w43],[w141,w1,w2,w29,w43],[w0,w1,w2,w143,w29,w43],[w144,w0,w1,w2,w29,w43],[w0,w2,w85,w29,w190,w43],[w0,w2,w29,w190,w43],[w0,w1,w2,w85,w29,w71,w43],[w0,w1,w85,w29,w71,w43],[w0,w1,w29,w71,w43],[w102,w0,w1,w85,w29,w43],[w113,w0,w1,w2,w85,w29],[w0,w1,w2,w85,w29,w155],[w147,w1,w2,w29,w43],[w150,w0,w1,w29,w43],[w151,w1,w2,w29,w43],[w0,w294,w2,w29,w43],[w137,w113,w0,w1,w2,w29],[w113,w0,w1,w2,w317,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_6 : LevelN true s45_T 6 s45_d_6 := levelStep_fast (nl := 93) (nx := s45_x_5) (decHints s45_P 1798 [0x15b15b15b0e1a3ba,0x5c8b2b2b8b2b8baa,0xaa1217c1996c14b1,0x8cfc91b5fc557474,0x1e6474715c91b11b,0x991b44b0e7548008,0x80086674b0e4671b,0x1e64b14b5fc0e54b,0xe5358574743466fc,0x17c91b11b9c891b1,0x4b8631e634374647,0x4b0e1a4ba38660d8,0x91b1ea2b113b15b1,0x3c8a9b45121bc1b9,0x1bc1e58554548458,0x671191b11beb891b,0xb40400b0b678760b,0x9191911e55bce584,0xbb5e0b919191ba1b,0x510e5454849bcc9b,0x671b991b1e58850b,0x80b0b10c55400476,0x1212ea3b12b0e11c,0x15b4b14ba1a5b10c,0x4400bb3f54829baa,0xb5ba1c02ccadc455,0xb5ba5ba5ba5b5ba5,0x2ccbfbcb4c1e5ba5,0xea6b22cb2dcb1dcb,0xf90f2280f4d223d0,0xba0f40b430ba0fa0,0xe322fa0ba22ffb30,0xb0f30b1e30b30b0,0xac0ba40b32f43003,0x1e30baa0b0bc0f,0xc30b30b30bac32f3,0x48438281e30b3ac2,0x3d2a2a8d82a00e85,0x80e02e3d0f833202,0x1e3a22a458481e0,0x3024d00e83828080,0x113b4c0e1a2a0e08,0x19f0f4b11e0faa2b,0xf891b000e5454aa9,0x67671e0f91b11b01,0x991b45540e0440e0,0x550440e076671b,0x404b40e54b0014b,0x91b119d4b1511f05,0xb67674b70b0b91b,0x3c0e054400488556,0x1b1b1952f942f1b4,0x50b5154004557667,0xb11bdad153c53c0e,0xb113b12b0e1880b0,0xa62f991bdad119d4,0x15b15b15b15b15ba,0xe5aa2a15b5ba15b,0x11ddcd111f55d55d,0x30b321f30b0b1a1a,0x15d5400488550e0b,0x31fa3c1e55d550b5,0x5530b0b31a1141f1,0xb0b1151fed14004,0xed1ddcd16b17b188,0xb0e5b82f172f151f,0xb7b6b7b6b7b6b7b6,0x1f6d22fd0e16b226,0x2a00e8454571f226,0x833202fd212a81f8,0x544581e08001e30b,0xd00e808001e3a22a,0x10e9a14b0e080326,0x9a9a9a2b993b15b9,0x2b10e92991f00f0e,0x2f1210ea1b1b13b1,0xaa15b9a9a4b15b19,0xfb1a1a4b7bb1fa1f,0x1e2b4b2b3b4b3b7b,0x1b91b4b10f1e3b8b,0x2b2ba11a2b22c1f9,0xb8b2bd1f222b2e3b,0xb4b3b2b3b7b2c7b7,0xf20f3b3b2b8b4b2,0x93b2b4b7b1d199a3,0xb93b93b8b2b92b0e,0xa11a929a2f6b0e93,0x222b0e3b1b1b2b99,0x3b4b2b7b2d8b2b7d,0x6b6b3b3b2b8b93b9,0xf21a15b2a228b2b,0xb23b23b8b2b8b2b4,0xb2f4b22e1f3b3b22,0xb2b22a11a3b3b929,0xb3b3b6b992b6b2b4,0x3b23b2b8b2b8b6b6,0xb3bfd3d1a1a3b3b2,0x2b8b50f3b02ff1f2,0xb224b4b2e220f10f,0x2a224b70f0e4b224,0xb28b23b12f21a15b,0x4b0e24b22c2f22b3,0xf12a2291b91b24b2,0xb23b22b3b5ba21d2,0xb3e2dbdb22abab2a,0xb2b2b3ba11a4b224,0xd4dab4b1b991b223,0x4b24b24b2230f4b6,0x2b3b61f80f1a1a4b,0xb2b8be3f3bd3fc3f,0xe9224b4b221b21ba,0x995b9a22a1f99220,0xb998b93b6b9f3f91,0x9ec94b24b9204f92,0xba2114f12a921e92,0x2ab1b1b23b22b3b5,0x6b6b22b1f00f99ab,0x2b9a91929924b0e2,0x1f90fab0e92293b9,0xf3b9b20e94b4b927,0xb0f30b5454337610,0x1b24f891b2bc1f33,0x370e67632b391b2b,0x92b66837070630e6,0xe0bc0f2e0b1e62b9,0x2b91b3b1b92b1e61,0x9b6b9be2f5e692b9,0x1b91b0b30b335454,0x70070e67672bd1f9,0x2f8070762e2f3866,0xf29b67337620f3bf,0xe0401e51e61e530,0x61e00e140f111e64,0xb36005454365e01e,0xf291b21b44f34f91,0x630e6370e670e2e1,0x991b45540e0772e0,0xb20e0770e076671b,0xf803f4e800660e24,0x881b1e2823f86b13,0xb8bb889b8229b2ab,0x28d8bb998bb89b8b,0x6bf2f9b9b6b81f82,0x291b99b822854f99,0x32b03f929882281b,0x64f2b880b80b8763,0x74ff1f82b82b13f8,0x83333f8871e3884f,0xd0f0b1e61e0b1e2b,0xe2b02f2b2b0b0b33,0x3381e62b332b1e60,0x3b331e8680e31e68,0x50f83b83b23f894f,0x84b81e383383a4f,0x1e0884b4b88001b0,0xe00e333f2024b29b,0x409e50843f0b4f1,0xe00e112f111e340e,0x1e21e09e65e01e31,0xe2c2f223e01e0b,0x111e340e0409e55e,0x25e01e31e00e1d2f,0xdc9b9bc4f1e3299,0xe091b21b9293933e,0x82e043f4b6e01e31,0x76324b0022]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_x_6 := toC16 s45_d_6
theorem s45_n_6 : 67 = s45_d_6.length := by decide +kernel
def s45_d_7 : List (List Nat) := [[w0,w1,w2,w14,w29,w43],[w0,w1,w2,w29,w59,w43],[w35,w0,w1,w2,w29,w43],[w52,w1,w2,w29,w43],[w0,w1,w2,w29,w43,w152],[w96,w0,w1,w2,w29,w43],[w96,w1,w2,w29,w43],[w0,w2,w29,w42,w43],[w0,w1,w2,w29,w39,w43],[w36,w0,w1,w2,w29,w43],[w0,w1,w2,w29,w43,w153],[w154,w0,w1,w2,w29,w43],[w0,w1,w2,w85,w29,w43],[w0,w1,w2,w29,w43,w155],[w137,w0,w1,w2,w29,w43],[w113,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_7 : LevelN true s45_T 7 s45_d_7 := levelStep_fast (nl := 67) (nx := s45_x_6) (decHints s45_P 926 [0xe452e42e741e71e4,0xa161b0e61b61e752,0x2e7477133a11a5c1,0x67c0e66c60e76776,0xbb33bb6606068c0e,0xa1a1a52e45445be4,0x151b0e51b511a9c1,0x657565751e0b1a1a,0x54b0d4bbb0e41e0b,0x551b5454550505bc,0x6565751b1b1e5eb1,0x44cc50500e50e475,0xa1a55e453e452e45,0x5e0b1a1a11a0c1a1,0x34c00fe4bbdc1cbb,0xf60fafb60fa3a60f,0x30031d32c3200a60,0xc044000fe43d002d,0x1b2e011a4d1a1e34,0xe072e01e3101b0e0,0x90f2e080f2e06070,0x51b0e5151b5401e4,0xe5b0f0e57565657,0x450e450e453e4c0f,0x402e450e450e450e,0xa11a8d1a3a130e,0x5800830030b30b31,0xe0f5d0f5350b5151,0xc1f0f4c1310b30e4,0x30b30b320014c4,0x8b5b5c5b9d0001f3,0xf5b42f5b0c5b9c5b,0xbf0f8d5b4dfb5b52,0x5d8b62f8bbd8bad8,0xf21f0e1bdd8bcd8b,0x82f72f51fed41f31,0xe0b1e73b2b2b3bfd,0xb332c0b5640e6461,0x2b3bad2b3b1e70b0,0x33b2b61b0e61b62b,0x3e767767763e72b3,0xe6060661f64b336d,0xf2b661b640e65640,0xe61e7671b1b1e671,0x3b2b2b3b81f60600,0xb331d2e0b0e7677,0x3bbd2b3b0e76770b,0xe760e72b333b2b2b,0x3b223b91f3300f65,0x4044e01e0b0e7677,0xe767792f05040e0,0xe01b2e0223bcd23b,0xe07706e7677201b0,0x6460e7b1f2e0a1f3,0x71b0e6361b640e65,0xb3b0e730e630e670,0x331e0b1e73b2b2,0xb2b3bdd2b3b1e733,0xe700e762e730032,0x4838bb328bb23003,0x2d8bb8bb8584858,0xbab1b232ab301f80,0xb81bab1b2c1f10fa,0xab02abab221fab2a,0x30f20f6d1f73ab20,0x300f36d3687a2f73,0x40f0ec7d80e0300,0x4b11f1e31e27d80e,0x5040e04044e01c4b,0xe231f221e3e1f0,0xe01e3201b0e01b2e,0xf0b2f06070e07072,0x1f50042e0ec3e040,0x2f2001b0441e0f,0x70e060701b1b1e,0xc0d3c1e31e20e0ab,0xe241f221e33e0dc3,0x8050f6e01e322e00,0xc8ec4b1b24858584,0xe07368612f731b2e,0x38bb3289b2ab7d80,0xb39d8003d8bb84b8,0x24bec2ed4b2329,0x7d8300391f34b32,0x50f0e]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
def s45_x_7 := toC16 s45_d_7
theorem s45_n_7 : 16 = s45_d_7.length := rfl
def s45_d_8 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_8 : LevelN true s45_T 8 s45_d_8 := levelStep_fast (nl := 16) (nx := s45_x_7) (decHints s45_P 33 [0x47c46c4745c71e1b,0xbeb3e1bbc0d49c8c,0xbdc71c70c7cc74e1,0x2d1d2cf]) s45_cfg s45_l_7 s45_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 9 := lowSearch s45_B s45_l_8 (by decide +kernel)

def s46_T : Nat := 0xfffce0ccfffce0cc
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s46_B s37_B s37_L (by decide +kernel)
def s46_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[2,3,6,7,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[0,1,4,5,8,9,10,11,12,16,17])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x4,0x8,0x40,0x80,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s46_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0]]
def s46_d_6 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 2 [0x1efe0]) s46_cfg (LevelN_nil true s46_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 7 := lowSearch s46_B s46_l_6 (by decide +kernel)

def s47_T : Nat := 0x11ffe0cc11ffe0cc
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s47_B s30_B s30_L (by decide +kernel)
def s47_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[2,3,6,7,13,14,15,16,17,18,19,20,21,22,23,24,28],[0,1,4,5,8,9,10,11,12,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x4,0x8,0x40,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x10000000]
def s47_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_6 : List (List Nat) := [[w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_6 : LevelN true s47_T 6 s47_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x1efe0]) s47_cfg (LevelN_nil true s47_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 7 := lowSearch s47_B s47_l_6 (by decide +kernel)

def stop_T : Nat := 0x5757fffafc00f0f0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,32,33),(1,24,26),(2,0,4),(3,18,26),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0x3333333333333333,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xcccccccccccccccc,9,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x4444444444444444,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[1,2,4,5],false) := mkSlice (w := 9) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x3333333300000000,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x33003300330033,6,[0,2,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,2,4,5],false) := mkSlice (w := 10) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,5,[1,2,3,5],false) := mkSlice (w := 17) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcccccccc00000000,5,[0,2,3,4],false) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x505050505050505,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0xf000f000f000f,5,[0,1,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x2222222222222222,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xff000000ff000000,5,[0,1,2,5],false) := mkSlice (w := 24) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x8888888888888888,5,[2,3,4,5],false) := mkSlice (w := 3) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[0,1,3,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xf000f000f000f00,5,[0,1,4,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x3300330033003300,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0x33003300000000,5,[0,2,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],true) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x55555555,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xf000f00000000,4,[0,1,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,3,5],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[0,3,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x2222000022220000,4,[2,3,5],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,4,5],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,4,5],false) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x2200220022002200,4,[2,4,5],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xf0000000f000000,4,[0,1,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x8800880088008800,4,[2,4,5],false) := mkSlice (w := 11) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x3300000033000000,4,[0,2,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0xc000c000c000c,4,[0,4,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xaa000000aa000000,4,[1,2,5],false) := mkSlice (w := 25) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0x404040404040404,4,[3,4,5],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0x11001100110011,3,[2,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0x22002200220022,3,[2,4,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (0x88888888,3,[2,3,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (0x44004400440044,3,[2,4,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,9,[0,1,3,4,5],false),(0x3333333333333333,9,[0,2,3,4,5],false),(0xcccccccccccccccc,9,[0,2,3,4,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xff00ff00ff00ff00,7,[0,1,2,4,5],false),(0xffffffff00000000,7,[0,1,2,3,4],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xcc00cc00cc00cc,6,[0,2,4,5],false),(0xff00ff00000000,6,[0,1,2,4],false),(0x4444444444444444,6,[2,3,4,5],false),(0xaa00aa00aa00aa00,6,[1,2,4,5],false),(0x3333333300000000,6,[0,2,3,4],false),(0x33003300330033,6,[0,2,4,5],false),(0xcc00cc00cc00cc00,5,[0,2,4,5],false),(0x3333000033330000,5,[0,2,3,5],false),(0xaaaa0000aaaa0000,5,[1,2,3,5],false),(0xcccccccc00000000,5,[0,2,3,4],false),(0x505050505050505,5,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0xf000f000f000f,5,[0,1,4,5],false),(0x1111111111111111,5,[2,3,4,5],false),(0x2222222222222222,5,[2,3,4,5],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xff000000ff000000,5,[0,1,2,5],false),(0x8888888888888888,5,[2,3,4,5],false),(0xf0f00000f0f0000,5,[0,1,3,5],false),(0xf000f000f000f00,5,[0,1,4,5],false),(0x3300330033003300,5,[0,2,4,5],false),(0x33003300000000,5,[0,2,4],false),(0x3030303030303030,4,[0,3,4,5],true),(0xaaaaaaaa,4,[1,2,3,4],false),(0xaa00aa00aa00aa,4,[1,2,4,5],false),(0x55555555,4,[1,2,3,4],false),(0xf000f00000000,4,[0,1,4],false),(0xa0a00000a0a0000,4,[1,3,5],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0x2222000022220000,4,[2,3,5],false),(0xc000c000c000c00,4,[0,4,5],false),(0xa000a000a000a00,4,[1,4,5],false),(0xcc00cc00000000,4,[0,2,4],false),(0x2200220022002200,4,[2,4,5],false),(0xf0000000f000000,4,[0,1,5],false),(0x8800880088008800,4,[2,4,5],false),(0x3300000033000000,4,[0,2,5],false),(0xc000c000c000c,4,[0,4,5],false),(0xaa000000aa000000,4,[1,2,5],false),(0x404040404040404,4,[3,4,5],false),(0x11001100110011,3,[2,4,5],false),(0x22002200220022,3,[2,4,5],false),(0x88888888,3,[2,3,4],false),(0x44004400440044,3,[2,4,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(3,[(0,0,3)]),(3,[(0,0,4),(3,5,3)]),(10,[(3,0,3)]),(0,[(0,0,4),(1,0,2)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[(1,0,2)]),(3,[(2,0,3)]),(0,[(1,0,2),(0,5,4)]),(2,[(1,0,2),(0,5,4)]),(2,[(0,3,4)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,5,4)]),(6,[(2,3,4)]),(1,[(2,0,2)]),(0,[(0,0,3)]),(1,[(0,0,3)]),(0,[(0,0,4),(1,0,3)]),(1,[(0,0,4),(1,0,3)]),(5,[(1,0,4)]),(0,[(1,0,3),(0,5,4),(0,0,4)]),(1,[(1,0,3),(0,5,4),(0,0,4)]),(0,[(1,0,3)]),(1,[(1,0,3)]),(2,[(1,0,3)]),(3,[(1,0,3)]),(0,[(1,0,3),(0,5,4)]),(1,[(1,0,3),(0,5,4)]),(2,[(1,0,3),(0,5,4)]),(30,[(1,0,2)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,5,2)]),(1,[(2,0,3),(1,5,2)]),(0,[(2,0,3),(3,5,4)]),(1,[(2,0,3),(3,5,4)]),(3,[(2,0,3),(3,5,4)]),(5,[(2,0,4)]),(2,[(3,0,4)]),(1,[(2,0,3)]),(0,[(3,0,3)]),(0,[(3,0,3),(3,5,4),(0,0,4)]),(1,[(3,0,3),(3,5,4),(0,0,4)]),(0,[(3,0,3),(3,5,4)]),(1,[(3,0,3),(3,5,4)]),(2,[(3,0,3),(3,5,4)]),(0,[(0,0,4),(3,0,3)]),(1,[(3,0,3),(0,0,4)]),(1,[(3,0,3)]),(2,[(3,0,3)]),(3,[(3,0,3)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,5,2)]),(1,[(0,0,4),(1,5,2)]),(0,[(0,0,4),(3,5,3)]),(1,[(0,0,4),(3,5,3)]),(13,[(3,0,3)]),(6,[(1,3,4)]),(0,[(0,0,4),(3,0,4)]),(1,[(3,0,4),(0,0,4)]),(1,[(0,0,4)]),(0,[(0,3,4),(0,0,4)]),(30,[(3,0,2)]),(43,[(0,0,2)]),(11,[(1,0,2)]),(6,[(1,2,3)]),(30,[(1,1,2)]),(30,[(3,1,2)]),(2,[(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(11,[(1,1,2)]),(2,[(0,0,4),(1,2,3)]),(0,[(1,2,3),(0,5,4),(0,0,4)]),(2,[(1,2,3),(0,5,4),(0,0,4)]),(6,[(3,2,3)]),(11,[(3,1,2)]),(0,[(0,0,4),(3,2,3)]),(2,[(3,2,3),(0,0,4)]),(2,[(0,0,4),(0,3,4)]),(0,[(0,3,4),(1,5,2),(0,0,4)]),(2,[(0,3,4),(1,5,2),(0,0,4)]),(2,[(0,0,4),(3,3,4)]),(0,[(0,0,4),(3,3,4)]),(0,[(1,0,4)]),(2,[(1,0,4)]),(0,[(2,0,4)]),(0,[(2,0,4),(3,5,3)]),(0,[(3,0,4)]),(1,[(3,0,4)]),(2,[(0,3,4),(3,0,4)]),(0,[(3,0,4),(0,3,4)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(0,[(1,2,3),(0,5,4)]),(2,[(1,2,3),(0,5,4)]),(0,[(3,2,3)]),(0,[(3,2,3),(3,5,4)]),(2,[(3,2,3),(3,5,4)]),(1,[(3,2,3)]),(2,[(3,2,3)]),(0,[(1,2,4),(2,5,0)]),(2,[(1,2,4),(2,5,0)]),(0,[(1,2,4)]),(2,[(1,2,4)]),(0,[(3,2,4)]),(2,[(3,2,4)]),(0,[(0,3,4)]),(47,[(1,0,1)]),(36,[(2,1,2)]),(1,[(0,3,4)]),(24,[(0,1,3),(1,2,3)]),(0,[(0,3,4),(1,5,2)]),(1,[(0,3,4),(1,5,2)]),(2,[(0,3,4),(1,5,2)]),(30,[(0,1,2),(1,1,2)]),(35,[(0,1,2)]),(30,[(0,1,2)]),(0,[(3,3,4)]),(0,[(1,3,4),(2,5,0)]),(2,[(1,3,4),(2,5,0)]),(0,[(1,3,4)]),(2,[(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(2,[(1,3,4),(2,5,2)]),(0,[(2,3,4),(1,5,0)]),(2,[(2,3,4),(1,5,0)]),(0,[(2,3,4),(3,5,0)]),(0,[(2,3,4)]),(2,[(2,3,4)]),(2,[(3,3,4)]),(1,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,13,14,15,26,27,28,29,30,31,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,52,54,56,57,58,60,62],[0,1,2,3,8,9,10,11,16,17,18,19,20,21,22,23,24,25,32,34,51,53,55,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x100000000,0x400000000,0x8000000000000,0x20000000000000,0x80000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 184 184 67108863 38 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,6,5,17,7,8,11,12,4,32,13,3,25,30,36,19],[47,43,27,1,0,51,34,2,16,24,9,22,20,15,35,49],[55,14,28,23,54,21,29,26,82,18,164,41,63,113,66,33],[31,90,106,48,39,42,114,72,103,185,159,116,184,203,40,115],[108,165,104,110,139,198,200,201,202,208,209,210,212,217,187,197],[195,199,216,218,236,56,79,86,170,180,109,186,74,188,131,189],[166,193,213,219,95,224,258,262,92,52,50,60,192,196,205,207],[211,214,220,222,223,225,232,233,238,240,45,245,251,53,257,146],[68,75,117,160,190,191,194,204,206,215,221,226,231,234,235,237],[239,241,246,250,61,65,89,228,243,133,264,265,142,149,57,83],[143,148,46,122,168,73,93,118,119,124,126,229,230,247,248,249],[70,84,98,105,227,244,252,253,254,255,256,121,259,128,260,261],[134,138,263,141,268,308,64,137,140,37,163,44,38,127,88,107],[242,266,267,271,276,277,278,279,284,285,288,310,179,112,135,155],[173,182,183,167,169,94,125,132,161,62,71,78,80,81,85,87],[96,97,99,102,111,123,129,130,147,150,153,154,269,270,272,273],[274,275,280,281,282,283,286,287,300,301,302]]
def stop_d_4 : List (List Nat) := [[w318,w209,w43,w319,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w321,w209,w322,w43,w320],[w323,w321,w1,w2,w43,w320],[w324,w209,w29,w43,w325,w320],[w324,w326,w29,w43,w325,w320],[w327,w328,w19,w29,w43,w320],[w329,w1,w2,w330,w43,w320],[w0,w331,w332,w319,w320],[w0,w331,w209,w333,w319,w320],[w0,w2,w331,w333,w319,w334],[w0,w335,w209,w43,w319,w320],[w0,w209,w43,w336,w319,w320],[w337,w0,w209,w43,w319,w320],[w338,w0,w209,w333,w43,w319],[w339,w0,w331,w43,w332,w320],[w339,w0,w331,w332,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 45 [0xdad0c0c2b2b8d00f,0x8dbdbd4c4c8d00fa,0x9ab00f8d8d00fe8f,0xff8f9d2b9d9dabab,0xd9d10fad9d2b9d76,0xfabab8afab9df8f9,0x76f76]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 15 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w340,w1,w2,w29,w43,w320],[w321,w1,w2,w29,w43,w341,w320],[w342,w0,w1,w2,w43,w343,w320],[w344,w1,w2,w29,w43,w345],[w344,w1,w2,w330,w29,w43,w320],[w323,w0,w1,w2,w43,w320],[w321,w1,w2,w346,w322,w43,w320],[w347,w321,w1,w2,w322,w43,w320],[w321,w348,w1,w2,w322,w43,w320],[w321,w344,w1,w2,w322,w43,w320],[w26,w321,w2,w322,w43,w320],[w321,w349,w2,w322,w43,w320],[w321,w217,w2,w322,w43,w320],[w350,w321,w1,w2,w322,w43,w320],[w321,w1,w2,w351,w322,w320],[w352,w321,w1,w2,w322,w320],[w321,w1,w2,w353,w322,w43,w320],[w321,w1,w2,w322,w333,w43,w320],[w321,w1,w2,w322,w333,w320],[w354,w321,w1,w2,w322,w320],[w327,w1,w2,w322,w355,w43,w320],[w356,w327,w1,w2,w322,w43,w320],[w327,w1,w2,w322,w43,w332,w320],[w323,w327,w1,w2,w43,w320],[w154,w357,w327,w1,w43,w153,w320],[w321,w1,w2,w29,w333,w325,w320],[w327,w209,w29,w43,w325,w320],[w327,w326,w29,w43,w325,w320],[w321,w327,w1,w2,w29,w358,w43],[w321,w359,w1,w2,w29,w43,w320],[w321,w327,w1,w360,w29,w43,w320],[w321,w327,w1,w361,w29,w43,w320],[w321,w327,w1,w2,w362,w43,w320],[w321,w327,w1,w2,w29,w43,w363],[w321,w327,w1,w2,w43,w319,w320],[w321,w1,w2,w330,w29,w333,w320],[w354,w321,w1,w2,w330,w29,w320],[w327,w1,w2,w364,w29,w43,w320],[w365,w327,w1,w2,w29,w43,w320],[w366,w1,w2,w330,w29,w43,w320],[w327,w1,w2,w330,w29,w43,w363],[w327,w1,w2,w328,w29,w43,w320],[w367,w327,w1,w2,w29,w43,w320],[w327,w1,w2,w43,w332,w319,w320],[w327,w1,w2,w330,w43,w319,w320],[w329,w327,w1,w2,w43,w320],[w368,w1,w2,w43,w332,w319,w320],[w0,w1,w2,w369,w43,w319,w320],[w339,w0,w1,w2,w369,w43,w320],[w370,w1,w2,w29,w43,w320],[w26,w371,w0,w2,w43,w319,w320],[w371,w0,w209,w29,w333,w43,w320],[w371,w0,w1,w2,w43,w319,w372],[w373,w0,w1,w2,w43,w320],[w374,w26,w0,w2,w43,w319,w320],[w374,w0,w209,w29,w333,w43,w320],[w374,w0,w1,w2,w43,w319,w372],[w339,w0,w1,w361,w43,w320],[w0,w19,w43,w332,w319,w320],[w0,w2,w331,w333,w319,w320],[w0,w209,w333,w43,w319,w320],[w339,w0,w19,w43,w332,w320],[w339,w0,w19,w333,w43,w153,w320],[w339,w0,w2,w331,w333,w43,w320],[w339,w0,w2,w331,w333,w320],[w339,w0,w2,w375,w333,w43,w320],[w339,w54,w0,w2,w43,w332,w320],[w339,w154,w0,w1,w43,w332,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 15) (nx := stop_x_5) (decHints stop_P 431 [0xf035b42333b3b33,0xbbb9ab4333b3bab3,0xf1b1b6b6b991b1,0x9915b74c5b15b04b,0x662b2b8d0c8d0c66,0x2bbdbd4c4c30f30f,0xb0c660c40f77662b,0xdad662b2b5bbd0e5,0x65b0e0c10f40f0ca,0x5b1195bbd0e5b8d6,0xb5b4c2e5b4ce2f4c,0x1e5b74f5b5b4c995,0x970e05b5b4ce2f99,0xbed5babbd91794c9,0xcabbdbdab95b1195,0xf1f0e95c994c0e95,0xc5b5bbdab995b0e9,0xe05bab30f195bab3,0xab4c4cab99ed1e90,0x3b3e0c02f0c3118d,0xf3b00f3b0c3b0c,0xcad2b3b2b8d3b3b,0xf0c8caa12f3bdc0c,0x3b0c3b0c3b3e0c31,0x2b8d3b3b00f3b00f,0x2f3bdc0c0cad2b3b,0x700e5b2374d8caa1,0x86f721c1ab9ab5b3,0x9ab32f09ab122fab,0xdab7795b942f2e70,0x3b330eab95cabbdb,0x50f8c2b6bf2f333b,0x4d95c4c84f0c3b3b,0xb5bf2fab99bb9bb9,0x94c84f3b0c8c95c5,0xeab5b5bf2fab994d,0xb6bbcbc6b6bfc6b0,0xb09fab09fab7c7c6,0x2fab6b9d6b52faba,0xd2cab0e6b9d6b9d5,0x6b6b0d0dab52f2c0,0xf2b2bad84fad84f,0xb60f2b6b60f9d0e6,0xe3c6b3e2b6b6c1e2,0xc6cababa0f41fab1,0xf2b2c3c2b7cacac6,0xc6b0e0d6b96f6b41,0xf96f9af0d0dabab2,0xbab0dababa0fab96,0xbab2c0d6bab0dfbf,0xba]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 68 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w52,w1,w2,w29,w353,w43,w320],[w321,w1,w2,w29,w59,w43,w320],[w327,w1,w2,w29,w44,w43,w320],[w376,w327,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w377,w43,w320],[w0,w1,w2,w29,w43,w378,w320],[w356,w0,w1,w2,w29,w353,w43,w320],[w356,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w353,w333,w43],[w379,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w380,w320],[w0,w1,w2,w29,w381,w43,w320],[w382,w0,w1,w2,w29,w383,w43,w320],[w382,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w384,w320],[w385,w1,w2,w29,w43,w320],[w386,w52,w1,w2,w29,w152,w320],[w52,w1,w2,w29,w43,w341,w320],[w321,w1,w2,w29,w43,w152,w320],[w327,w1,w2,w29,w43,w341,w320],[w387,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w388,w320],[w342,w0,w1,w2,w43,w341,w320],[w0,w1,w2,w389,w333,w43,w320],[w386,w0,w1,w2,w389,w43,w320],[w96,w1,w2,w29,w43,w345,w320],[w368,w1,w2,w29,w43,w345,w320],[w136,w344,w1,w2,w29,w43,w320],[w327,w344,w1,w2,w29,w43,w320],[w321,w0,w344,w1,w2,w29,w43,w320],[w0,w344,w1,w2,w29,w333,w43],[w386,w0,w344,w1,w2,w29,w43],[w0,w1,w2,w322,w333,w43,w320],[w0,w1,w2,w29,w333,w325,w320],[w321,w368,w1,w2,w29,w43,w320],[w321,w0,w1,w2,w29,w333,w43,w320],[w321,w0,w1,w2,w29,w333,w320],[w354,w321,w0,w1,w2,w29,w320],[w327,w1,w2,w29,w43,w390,w320],[w391,w327,w1,w2,w29,w43,w320],[w368,w327,w1,w2,w29,w333,w43],[w321,w1,w2,w29,w322,w43,w320],[w327,w1,w2,w29,w351,w43,w320],[w352,w327,w1,w2,w29,w43,w320],[w321,w1,w2,w322,w43,w320],[w327,w1,w2,w351,w322,w43,w320],[w352,w327,w1,w2,w322,w43,w320],[w327,w1,w2,w353,w322,w43,w320],[w327,w1,w2,w322,w333,w43,w320],[w354,w327,w1,w2,w322,w43,w320],[w357,w327,w1,w2,w43,w153,w320],[w154,w357,w327,w1,w2,w43,w320],[w321,w1,w2,w29,w43,w325,w320],[w26,w327,w2,w29,w43,w325,w320],[w327,w217,w2,w29,w43,w325,w320],[w327,w392,w2,w29,w43,w325,w320],[w327,w1,w2,w29,w43,w393,w320],[w394,w327,w1,w2,w29,w43,w320],[w350,w327,w1,w2,w29,w43,w325,w320],[w327,w1,w2,w29,w333,w43,w325,w320],[w327,w1,w2,w29,w333,w325,w320],[w354,w327,w1,w2,w29,w325,w320],[w327,w1,w2,w29,w43,w341,w325,w320],[w321,w327,w1,w2,w29,w395,w43,w320],[w396,w321,w327,w1,w2,w29,w43,w320],[w397,w321,w327,w1,w2,w29,w43,w320],[w321,w327,w344,w1,w2,w29,w43,w320],[w321,w327,w1,w2,w29,w43,w155,w320],[w113,w321,w327,w1,w2,w29,w43,w320],[w321,w327,w1,w2,w29,w333,w43,w320],[w321,w327,w1,w2,w29,w333,w320],[w354,w321,w327,w1,w2,w29,w43,w320],[w354,w321,w327,w1,w2,w29,w320],[w366,w327,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w43,w363],[w327,w359,w1,w2,w29,w43,w320],[w327,w1,w2,w333,w43,w319,w320],[w327,w1,w2,w43,w319,w320],[w354,w327,w1,w2,w29,w333,w43],[w0,w1,w2,w29,w333,w390,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 68) (nx := stop_x_6) (decHints stop_P 2505 [0x3b3b1e39440e3900,0xe731bb171bb3b33,0xb9c3344bb0e537bb,0x411005c300b5b0b0,0xb33113b363633b64,0x14c73939c1e39c5,0xa6a3a3b3b444c301,0x710103b334b33636,0x3a130e0313229447,0xe1704b33b3aa30e6,0x4c334c7922344030,0x14c1e70e33b3b443,0xbcb8b3b3b390b10b,0x80b5d9b5d9b33cb8,0x1550e3980b90b81b,0x8b55db7b39434149,0xe7b9b7b9bcb8bcb,0x91b80b90b1b80b55,0x9c08580041e58282,0x225c44329391b3bb,0x9b5d5d9b8bcbcb8b,0x9c338228390b880b,0x34491e039333b3b3,0x801b93b332b3b334,0x95538585830801b,0xbcbcb8b190e0b310,0xb80b0b99b5d5d9b8,0x91e3588528820b81,0x1915591b1e33b3b3,0xcb8b55db7b393414,0xb0e7b9b7b9bcb8b,0x821b1b80b90b81b8,0xb6b9940b40b1e582,0xd9b1b1bcb8bcb8b6,0xb81b80b96b5d9b5,0x3d5b5100e1b980b9,0xcb8b13d0e25b11b9,0x880b9b5d5d9b8bcb,0xb6b5b3d82281b90b,0xb91b1b96b6b1b1b6,0xb4d40b40b4d0b1b1,0xbcb8b1b1b6b6b4db,0xbbb6b5d9b5d9bcb8,0x5828280b4d0b1b80,0x31e11e71e31e6588,0x3e52e6db1e610f2e,0xb4b7b4b1e51e71e6,0xb90e431e51e71e57,0xe5db7b0e39530e5b,0xe39445bb1b50e7b0,0x71e7b55db7b1e391,0xb551bb1510e7bb0e,0x3633b64421e1445b,0x973ed39115b33b36,0xab12fa6fab2e4ed9,0x9cd94ba6f4b6a6a,0x43312120e70900e7,0x8bcbcb8b190e2314,0x120b880b9b7b7b9b,0x55db7b3955122121,0xb34242bb21e57b7b,0xcb8bcb8b55db7b3b,0x81b80b0e7b9b7b9b,0x22455121280bbb0b,0x70907bb77877bb74,0xcabdcdcab1e79770,0xc9ac02facfb6cfb6,0x1bb1770e1b01b09d,0xdbdb7b3bb5573717,0xe7b4b7b4b556db6,0x1b803fbb1b81b81b,0xd0e7315bb2e5bb1b,0xb7b7b4bdb66db113,0xb33d2e5bb1b881b4,0x5bb1b1b7b7b55db7,0xf90e310f90e3110e,0x544771e7b55db631,0xe633b62e10e36115,0x2707093b94b3b4b2,0x3310f90e31133424,0x31f90e34431e733b,0xb6f441e33b3b4411,0x4ba66a0e43391e79,0x44122107704b9b6f,0xbb45c9abaafb6fab,0xb3bb339931331342,0x429b2493b334934b,0x4330e9333b3b9223,0xb33b335c39335c0e,0x333b3b223b3b335,0xb001b1b797171910,0xb1b60c60c1b1b2b6,0x81b81b9094b6b4b1,0xe01b0e01b842f91b,0xdb7b3955311911b1,0xe25c4220e5991b55,0x704b3b3b4b1e6430,0x33b3644322341107,0x3b3b633b6112e35b,0xfbb9133212420e39,0xb21bb9339c5bab50,0x191bb9bb99223129,0xe30e95c50fab0e9,0x22bb390e31313f1f,0xf1f73b3b39bb3bb3,0xb4423212313f1f33,0x3b3636a6a3a333b3,0xe707030773b334b,0x2311232110e39344,0xb34ba6636aa3130e,0xb113223144077033,0xb443d1e33d1e73b3,0xe391e70e3b0e33b3,0x3419140033ba3220,0x43143410993b1e31,0xb4b3a6a6aa3b90e3,0x9c221e0790094b3,0x11009c3009c5b5b0,0x4b65b65b1e6bd677,0xe5b1140f5b9c4b5b,0xc35b35b5b9c5b9c1,0xc5b01014c75b5c39,0xb6a6a5ba4ce2f774,0xc4b5b4b4c75b5b65,0x4c75b7715b017104,0x3a130e03132290e7,0xe1704b33b3aa30e6,0x4c334c7922377030,0x64c1e70e33b3b773,0xb09c4ba4f94f4b1e,0xc5b75b0e1013f5b5,0x51f66b4f1e6762f5,0xf4b5b4b5e623f2e6,0xb5c4b40f4b5b4b40,0x61f5b5ba0f5b41f4,0xfc0f5b9c5bb0f5b,0x1015b120f5b5c5bd,0xf5b4c5b5b74c05b0,0x60c5b0c4ce2f77a0,0x5b4b5b5b7765b60c,0x90090e75b4c74c4b,0x5b0e05b174c75b77,0xb0c0c5b0e65b0c11,0x90e75b4b5b40f4,0x761f5b4c5b5b74c9,0xc1e70e5b774ce2f7,0xc2bab707b0f93e04,0xc4f4bab2b7760c60,0x4c0733f95b90094b,0x97171910e0970e07,0x2bab09d0fc0f0e97,0x4bab2b60c60cab2b,0xf94c79799094bd4f,0xe79191e090e09743,0xc0c2b0e690c1190,0x9005b7794b940f4b,0xbab0920f5b0e90e0,0xb3c0e095b2b5b2b2,0xb14b13c03c03c3c4,0x4b4b00f4b8d3c4b4,0x60c60cc6f0c8dc6f,0xbe0f4be0f0e4b68d,0x4b103c3c090094b4,0xc668d60c0cd6f14b,0x4b3c90090e4be0f0,0x6f4b4b3c0e4b3c3c,0x22e14b4be0f4b8dd,0x15b33b363633b633,0xca3b0c663ed3f0f1,0xb3e6e8f3b0ca0ca0,0xb3b2b1e4b3b63b63,0xcaaa6f3bdc6630f2,0x1f3b0c363633e61,0x3b333b33b2e60c0c,0xaa12f3dc66ad332b,0x53f3b0c363633e63,0x32b3b333b2e60c0c,0x4b3aa12f3dc66ad3,0xf4b19f0e34b334b,0x3636a6a3a334b4b0,0xb1422433707034b3,0x33a663b6aa3b14b4,0xb1c2294b114b0770,0x33b3b4b4b333b2e4,0x31299eca4beb4393,0xdc5becaabdc3f0f9,0xf9311919932333d,0x1e9cdabdcdcab33f,0x113313220e33d9cd,0x3b0e31e932122133,0x12f3ed392320e33b,0x79c432319dc5bab,0xc672f05c11f135b,0x6ed25b9c74c4b63f,0x333d9c71f4be4f0c,0x91362f35c42335b4,0xc21f60c135b4c709,0x1245b07172f01175,0xb50f9f0f1edc0f92,0xe219f0f95c9c81fa,0xf5c9982f9225c10,0x5c50fab0e919199d,0x30c631f1f995c1e9,0xf95c9ab50f0e35b2,0x25c20e31e91313f1,0xab339920f5b9973f,0x3ff4f4ba66a7750f,0x7100110e7119c4b8,0x1e774f93f4227244,0x86fbdbd86f77339c,0xc9e6f91e2b9c779c,0x47721f3390e07003,0xe00e2be6f2b2b477,0x1e2bbaf2b332b2b1,0x93ce6f93b333c1e0,0xfdc3e74e070072e0,0xa3f4ba66a7772ff6,0x11011dc0e714b05f,0x729fdcdc29f42240,0x2e979797dcdc7dc,0x32f9ab2bab3e2bab,0xb0991e092e09093c,0x1f95b93c932f91e2,0x2f2b2b07007f2e78,0x3c1e03e7caf5e2b3,0x32f2e01e740f3c5b,0x33ba3391e076e0,0x93aa3b90e3092e2,0x55db7b3955344922,0xe59557971b77b7b,0x22]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w391,w0,w1,w2,w29,w333,w320],[w368,w1,w2,w29,w333,w390,w320],[w368,w391,w1,w2,w29,w333,w320],[w368,w1,w2,w333,w43,w319,w320],[w0,w1,w2,w29,w398,w333,w43],[w0,w1,w2,w369,w29,w333,w43,w320],[w0,w1,w2,w399,w333,w43,w320],[w371,w1,w2,w29,w43,w400,w320],[w26,w371,w0,w2,w29,w333,w43,w320],[w371,w0,w217,w2,w29,w333,w43,w320],[w371,w0,w1,w2,w29,w43,w332,w320],[w371,w0,w1,w2,w29,w333,w43,w372],[w371,w0,w1,w2,w43,w319,w320],[w339,w371,w0,w1,w2,w43,w320],[w339,w0,w1,w2,w43,w400,w320],[w374,w397,w1,w2,w29,w43,w320],[w374,w26,w0,w2,w29,w333,w43,w320],[w374,w0,w217,w2,w29,w333,w43,w320],[w374,w0,w1,w2,w29,w43,w332,w320],[w374,w0,w1,w2,w29,w333,w43,w372],[w374,w0,w1,w2,w43,w319,w320],[w374,w339,w0,w1,w2,w43,w320],[w0,w1,w361,w29,w333,w43,w320],[w0,w1,w2,w362,w333,w43,w320],[w339,w397,w0,w1,w2,w43,w320],[w0,w2,w19,w333,w43,w319,w320],[w26,w0,w2,w333,w43,w319,w320],[w0,w217,w2,w333,w43,w319,w320],[w54,w0,w2,w333,w43,w319,w320],[w0,w401,w2,w333,w43,w319,w320],[w402,w0,w2,w333,w43,w319,w320],[w0,w1,w2,w333,w43,w332,w319,w320],[w0,w1,w2,w43,w332,w319,w320],[w403,w0,w1,w2,w43,w319,w320],[w0,w1,w2,w333,w43,w319,w372],[w350,w0,w1,w2,w333,w43,w319],[w339,w0,w2,w19,w333,w43,w320],[w339,w54,w0,w2,w333,w43,w320],[w339,w0,w1,w2,w333,w43,w332,w320],[w339,w0,w1,w2,w43,w332,w320],[w339,w403,w0,w1,w2,w43,w320],[w339,w0,w1,w2,w333,w43,w153,w320],[w339,w154,w0,w1,w2,w333,w43,w320],[w339,w350,w0,w1,w2,w333,w43],[w339,w354,w0,w1,w2,w333,w43],[w404,w0,w1,w2,w29,w333,w43],[w404,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 68) (nx := stop_x_6) (decHints stop_P 1084 [0xbb33223429b241e3,0xb90e3b3949434bb3,0xe394341e37979793,0x9793b93b333b3b90,0x3b2e3221e3933797,0xe2433934349435b3,0x9793b90e3b322340,0xb01e97972b933797,0xc17f95b2b5b3e2ba,0x2b6b91e092e09093,0x9b28801b896b1b1b,0x395d4bab0e022082,0x171b3f15f3249beb,0xc60c1b1b6b6b997,0xb96b94b6b4b1b1b6,0x92e1b980b01b8081,0xb3b33c3f3930e91b,0xb399311bb3bb0e33,0x25f63b3b50f1c2b6,0x35f63350f32b1b4c,0xbb1c3c6b5deb4c5b,0x9991f3b5c06bab13,0x7c915f7cbc2c2cbc,0xb9bb0e945f5b95b9,0xf1e5b25fab99bb9b,0x6c99bb9795b0e991,0xc9ac9b3fac6cfbfb,0xc4cab99bb9bb0e99,0xbb4d0b1b0b4d9ab4,0xfb6c5b5bf2fab2e9,0xb09dcbbac9acfb6c,0xb9c3f391b0091b01,0xc333b3b98e34477b,0xb55f3634cd3f3b61,0xab313149beb5d4c5,0xbc2c2cbc99e3feb9,0xb088007707cbb97c,0xfab0e9bb9bb1b001,0xb90b0e9e3f1e5bd3,0x9ac6cfbfb6c990b1,0x99001b01b1b0acbb,0x3ab4c4cab0e9bbbb,0xc8ccc8c3b3b39434,0x7993b5d1c5d1c33c,0x3392e39765f94d79,0xc8c2c8c3b3b39434,0x81b93b91c3b1c332,0x4d392e3980b01b80,0xefb96c994d945f9,0x9965fdaf9ac6c6c9,0x9bb9bb0e95b9acac,0xfab95c5b5bf2fab9,0xc2b2babab30fab30,0xe6b7c6b7cfcab6b7,0xbfc6bab2cab2cab2,0xb2b0e6bfb1e2b1e6,0xb2bbc2bbc6b2b6b2,0xffc30ffc6b2b6b2,0xb2b6b7c6b7c2b2b3,0xb6b1e2b6bfb1e2b6,0x60f6b0e2bad5bad5,0x1b2b2cbc2bbc2b2b,0x6b6b9d6b9d2b2b0e,0xfb1b2b1b2b6b2b1b,0x3f2c6b6b1b2b3e1b,0x3ff3f0e1b2bbc2cf,0xb9d5babad5bad5bf,0xb1b2b1b2b0e6b9d6,0xb75b75b1b2b1e1bf,0xb2cbc2cbc2b6b2b2,0xb6b7c6b7c1b2b1b1,0xe1b6c1b2b1b2b6b2,0xc2cbc2c6b6b1b2b1,0xb1b2b2b1b2b1b1bb,0xb7c6b7c5bab75b75,0xe1bfb1b2b1b2b0e6,0xb03c7c0e9ab1b2b1,0xabfc32f7bb70ebb1,0x2cbc2cbc1e6bfc6b,0x1b0996b6b991e6b,0x97791b001b08801b,0xc93c96b9bc2c2cbc,0xfcfc3e6b1e9ac3,0x7c7c6b2b6b2b2b6b,0x1b7c001b006b2e09,0x3e6b0e91b1b97c0e,0xc6b0e2b1e097c97c,0xfab3cac1e2b1eab2,0xb3c75f3cac3cac04,0x27f0dfb0dfb0d3c2,0xe2b6b2b2b0d0d37f,0x47f2c1b1b2b2b6b1,0xd0e2b6cfb6cfb0d,0x5f6b2b2b5bab5bab,0xe1b2b2bab2bab6b8,0xac0e9ab6b1b2b2b0,0xb3c0b1b0b1e3c1b0,0xf3cab3c3c9bb90eb,0xfb6c85fc6f3c3c04,0xac01e914f3cfb6c,0x9bb97c93c1b009ac,0x3c93c96cfbfb6c1e,0x5f1babd6f3c3c1e9,0xd2b1b1b03c0d2b7,0x90e0ac14f90ac009,0x1b1b9ac1bac9ac00,0xac9acab2b2b3c0e9,0xb001b6b0e1b2e09,0x7b7b001b1b2b6b00,0x552ea7b1e33e21b0,0xe01b1b007beb7beb,0xb7b7beb1ea1e3221,0x1e31ea1e201b1e0e,0x1e00ea7baa1e51e0,0x5e51e03e5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 127 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w52,w1,w2,w29,w59,w43,w320],[w327,w1,w2,w29,w59,w43,w320],[w0,w1,w2,w29,w44,w43,w320],[w376,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w353,w43,w320],[w0,w1,w2,w29,w59,w333,w43,w320],[w0,w1,w2,w29,w43,w405,w320],[w0,w1,w2,w29,w135,w43,w320],[w0,w1,w2,w29,w383,w43,w320],[w62,w0,w1,w2,w29,w333,w43,w320],[w406,w0,w1,w2,w29,w43,w320],[w52,w1,w2,w29,w43,w152,w320],[w368,w52,w1,w2,w29,w43,w320],[w52,w0,w1,w2,w29,w333,w43,w320],[w386,w52,w0,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w43,w152,w320],[w0,w1,w2,w29,w333,w43,w152,w320],[w386,w0,w1,w2,w29,w43,w152,w320],[w0,w1,w2,w29,w43,w341,w320],[w0,w1,w2,w389,w43,w320],[w0,w1,w2,w29,w43,w345,w320],[w136,w96,w1,w2,w29,w43,w320],[w136,w368,w1,w2,w29,w43,w320],[w136,w0,w1,w2,w29,w333,w43,w320],[w386,w136,w0,w1,w2,w29,w43,w320],[w0,w344,w1,w2,w29,w43,w320],[w96,w327,w1,w2,w29,w43,w320],[w96,w0,w1,w2,w29,w333,w43,w320],[w386,w96,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w322,w43,w320],[w0,w1,w2,w29,w43,w325,w320],[w321,w0,w1,w2,w29,w43,w320],[w368,w327,w1,w2,w29,w43,w320],[w368,w327,w1,w2,w29,w43],[w327,w0,w1,w2,w29,w333,w43,w320],[w354,w327,w0,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w322,w43,w320],[w327,w1,w2,w322,w43,w320],[w357,w327,w1,w2,w43,w320],[w327,w1,w2,w29,w43,w325,w320],[w321,w327,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w43,w155,w320],[w113,w327,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w333,w43,w320],[w354,w327,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w407,w43,w320],[w408,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w409,w320],[w0,w1,w2,w29,w410,w43,w320],[w0,w1,w2,w29,w43,w390,w320],[w391,w0,w1,w2,w29,w43,w320],[w368,w0,w1,w2,w29,w333,w43,w320],[w368,w1,w2,w29,w43,w390,w320],[w368,w391,w1,w2,w29,w43,w320],[w368,w1,w2,w29,w333,w43,w320],[w354,w368,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w333,w43,w155,w320],[w0,w1,w2,w29,w43,w363,w320],[w0,w1,w2,w29,w398,w43,w320],[w113,w0,w1,w2,w29,w333,w43,w320],[w411,w1,w2,w29,w43,w320],[w412,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w413,w43,w320],[w414,w0,w1,w2,w29,w43,w320],[w371,w0,w1,w2,w29,w333,w43,w320],[w0,w1,w2,w29,w333,w43,w400,w320],[w374,w0,w1,w2,w29,w333,w43,w320],[w397,w0,w1,w2,w29,w333,w43,w320],[w0,w1,w2,w29,w333,w43,w319,w320],[w0,w1,w2,w333,w43,w319,w320],[w0,w1,w2,w43,w319,w320],[w339,w0,w1,w2,w333,w43,w320],[w415,w0,w1,w2,w29,w333,w43,w320],[w354,w0,w1,w2,w29,w333,w43,w320],[w354,w0,w1,w2,w29,w333,w43],[w0,w1,w2,w29,w333,w43,w416],[w417,w1,w2,w29,w43,w320],[w418,w1,w2,w29,w43,w320],[w419,w0,w1,w2,w43,w320],[w420,w1,w2,w29,w43,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 127) (nx := stop_x_7) (decHints stop_P 5372 [0x4114110b1e10b7e1,0x63e42e63b1e632e1,0xb1e33b2e41e75e63,0xf5e7370e13b4b3b4,0x31e410f4451e4724,0x110b0b2e10b6e11e,0x62b1e6411ed2e14,0x62b66462e4a4641e,0x4ba1f2e44b45e01e,0xe072e00e11e03b33,0x400e431f0e402f43,0x141e85e41e044242,0xe402f4e40b4140b4,0x1e82c3b8c3b2c1c1,0xb2c8b3cb2c8b38b3,0x2c8c32c32c33cb3c,0x39b0e39b31e82c8c,0xb83b1c3b1c1e33b,0x232322f3ce80b0e8,0x540b40b0b44143e3,0xb55cb5cbcb558b51,0xb89b0e57b59b58b8,0x2520e50e80b54e80,0xf4e4541e85e442f5,0xcdbdb7b2cdb1e431,0x82cdb2cdb3e51e82,0x8587b1c7b1c1e51e,0x43e85e41e5803f7e,0x10f440b4240b4202,0x8c95f2c1c4e402e4,0xccb2c8b8c1e82c2b,0x2c32c2b8ccb2c8b8,0x95f9b1c1e81e0eaf,0xb331c95f99b1c95f,0xe800b2e80b81e03,0xf535322f98806e80,0x33e013f00e8a4f94,0xb0033434141910e0,0xb6c1d3eca3a3a2b3,0xb4b3b33eb33fb6cf,0xb81b80b309094b3,0x83822f93003080b0,0x3f03355383862f93,0x5e131e030e022021,0xe10b10b154e11e8,0x86db1e672e15110b,0x8b5cb58b58b4e51e,0xb2e51e81e6cb5cb5,0xb4b7b4b7b59b0e59,0xe56e80b0e80b4e87,0x2e85e1552525b4f2,0x1e67ae10b0e10b11,0x68b6cb68b61e866b,0xb9b4b1e85e61b6cb,0xb334b6b1b9b4b1b1,0xb0e80b86b4b6b4b1,0xb21b21b51f1bce80,0xb13e85e131b30e1,0xe172e120210b1211,0xb68b61e862b1e605,0x1e01e62b6cb68b6c,0xb4ba5fa5f9b4b1e8,0x2e06b4b1b4ba5f99,0xf99e80b0e80b8a5f,0xe841f23f51b51b51,0x1b6bebaececa3e00,0x8a0fbb1b81b803eb,0x1b551b51f91b81b,0xbb4141bb10030022,0xcfb6c2b6b001b1b4,0xbb4b6b4b1b1bfb6,0x80b00b81b80bbb,0x611223121e131e03,0xb8b36cb6cbcb668b,0x30b39b0e33b39b38,0xe1432323430b3838,0xe638e132e132e136,0x4b3b4b5e633e63b1,0x91e394b3b4b1e33b,0xf4114be13e395b5b,0xe52e6db1e632e161,0x2e41e51e71e63e43,0x2e41e57b4b7b4b7b,0xf45b0f1e50e12e7,0x72e43b5e41411e4c,0x160e163e10e452e4,0x100e170e130e130e,0x63b1e6312120e141,0x3b4b1e31e75e633e,0xec3a551e35e7bb4b,0x419101b303bb3eba,0x30e2393343422122,0x41bb143411b3bb1e,0xdb6db3b3b3bb3553,0xbbb3bbb4b3b4b336,0x3bb724fbb5b7bb7b,0x2424432125bb30e5,0x6db113d0e430e13d,0xb775b4b3b3b4bdb6,0xb3ebaec3a1e53bb5,0x30e233d3301b3033,0x3d35b0f531b33b1e,0xb5b30e3b0e33b3b3,0x1411d0f01fe1355b,0xe6faf3e657f1e641,0x1e72e6462e4a4641,0xb57f2e44b43b334b,0x72e4041e794b57f4,0x2420f43cd390e12e,0xe53434141914424,0x556db6dbdb7b3953,0x4b7b4b1d5db55a5a,0x71b71b0e7b55eb7b,0x59591b55070bf91b,0xe4315229593e5c4f,0xb7b4bdb66db11cd0,0x3f5cd591b771b4b7,0xb3cd5355b0f53553,0xbec5db55a5a55db7,0x59551b5500e7b55e,0x2e4c0fae4522cd0e,0x420f1e420e4220f2,0x1cb1fdbb1fccdb4e,0xb2bfdb551bfdb1e7,0xbcbcc8bdbcbcc8bd,0x7b551c1e7ccdbccd,0xf99b1cb1fb1f9b1c,0x7b1f91cb1fcd1cb1,0xd4f0b787870b7755,0x152cd15293e7870b,0x1e85e10e455cd559,0x8667f1e672e172e1,0x4b1e83e6553bf61e,0xe867f4b67f4b7b55,0x1f0fee15e0f543f5,0x1f5e1201f20e121e,0x6554bf3e6c1f1e60,0x1e6cb68b6cb68b0e,0x4b7b554b6b4b1b4b,0xc1f99b4bc1fc1f9b,0x1bc1f94bc1fc1f4b,0xb0b39f81b0b91b55,0x5f45291b39f1b981,0x42e155b5f559452b,0x3e1773e17b5e161f,0x2e40e19e4f0f2e14,0xe63e52e6db1e653f,0x57b4b7b4b1e51e71,0xd61e14111e51e71e,0x1c0e13b0e1a61e16,0xe1411001e1771e1,0xe1301fe401f1212,0x31e75e633e63b1e6,0x1e35e7bb4b3b4b1e,0x57b5aa551ddb5535,0xbb5005543f1b55eb,0x4141bb19220e533f,0x6dbdb7b3bb535543,0xb0e7b4b7b4b556db,0x5bb703fbb1b71b71,0xe431c4f5b5f5bb2e,0xb7b4bdb66db113d0,0x531e5bb1b771b4b7,0x5eb57b5aa55ecdb5,0xf220e50055e0f1b5,0xe5db7b33d5355b5,0x1f240e5bb1b50e7b,0x72e492f8e420e421,0x8c4e411f4453f2e4,0x1c8b8ccbcccbcc8b,0x9b1c92f992f92f9b,0x2323190b787870b7,0x8c92fcc1c0e4172f,0xc335bf8c1e71c92f,0xc1e7cc8ccc8c6bfc,0x95e791c5c1c3b331,0xe41413e4f5c363f,0x4b0e477f0e460e46,0x420e40e100e470e4,0x773e177f3e111f42,0xe677f1e642e153e1,0x3b334b1e75e67bf3,0x535c395e794b5c4b,0x31b0eb33b3a3eca5,0x1e31912242214340,0x411b33b363f930e2,0x3b3b395353419143,0xb94b3b4b336db6db,0x53978bf94d797993,0x3212115c2425930e,0xb66db115c0e43144,0x94d774d4b3b3b4bd,0xeb33b3a3eca1e53,0xe4f5c30e21e3031b,0xb3b35c53531b33b3,0xe85e135593b3b333,0x670f1e672e172e13,0x1e86002e687f63e8,0x870f004b6b4b1b4b,0x1502fe11b0071f5e,0xe632e151120e1212,0xb58b58b4e52e6db1,0xb4b1e6cb5cb58b5c,0x59b0e59b2e51b4b1,0x50b2e57b4b7b4b7b,0x1f50e11e1b850b58,0xf12145252542e52,0x6cb6cb68b6222e1d,0x9c9b4b1e7d9b4b8b,0x30e10b9c85b85b0b,0x17d3e1472f25c234,0x81f6e1d0f3e1ed2e,0x4b5e649f3e67d1e6,0x5c4b3b334b9c4b5b,0x9c5b9c5b335b7d4b,0x4f4f35c373f82f5b,0x480f0e4a61e4661e,0xf0e400e400e44b0e,0x60e160e193f0e483,0x701e11c0e180f0e1,0x681f0e130e1001e1,0xe2621e6a61e06a1e,0xe24b23b334b1e062,0x2f202e2021e080f2,0xfe100fe40e232e2a,0xbf60660680f1e600,0x703b334b07701e69,0x90eb92deb1ea2270,0x1514941911e071f0,0x3f82f9521f599434,0x1e0ebbb9eb1ea237,0xb9bb494191494191,0xa6aaaba2f230e29b,0x9009294b2d4baba6,0x311531e230e22e07,0x4344311311344544,0x33b30ea0e63a1134,0xeb1ea0e23221e04b,0x5331e01b090eb93b,0xb3eb1ea23f4f390e,0x3b3230e21e31e03b,0x101100ce10e233aa,0xe062b1e6011a3f2e,0x62b6e6a766006060,0x2e74b7007074e01e,0x11e070f4b5b4b70f,0x5f75e070e070e00e,0x2020e07797f0e70,0x11c5f2e107e11e04,0xf2e687f6670f1e67,0xb70f774b6002e687,0x70f004b70f4b70f4,0x3f70015f717f707f,0xbe1de0101c3f00b,0xb1e01e62b662b1e6,0x3fe15e035f4b25f4,0xf1e631191f1191f0,0x6a55f3e6d3f3e645,0x3b334bdc4b5b4b9e,0x65f3b4b3e3f34b4b,0xb5b335b59f4bcd4b,0xbcd5bdc75b037305,0x4f3cd3a7fd5f0e15,0xf1432cd2320f75f0,0x4b1e7d4b4b5e6191,0x9c737f727f09c4b,0x85f25c25c447f0e1,0x5fa3f3e17d3e111f,0x1e681f2e191f4e1c,0xb7d4b5e649f3e67d,0xb5c4b7d4b7d4b9c4,0xc9cb7f9c14f9c7d4,0xf5c5cd7fc7f5c9c5,0x4f08f3c1e2bf7fe7,0x4f3374f0e07003c7,0x2b07034f710e7171,0x2b2b1e00e2b08f2b,0xe767a7a7abf2b33,0x74b73b333c5e0676,0x7be070077e008f2e,0xf71700220020b2f0,0xe7a76760e710e718,0x24e0704b0e728f0,0xcf6f28f3c1e2b002,0x7f5b5bf6f0e07003,0xe2b28f2b2b070b,0xe073e0bbf2e2b1e,0xae074e040f3c5b3c,0xb3f00eb92deb1ea,0xd5f9491920f9190e,0xa2a2f2d7fc7f9a7f,0xea60ea1e00ea2da,0xbeb1e01e2cbf2ea6,0x2deb2d94beb2d2d4,0xf38f1e02d2e22deb,0x4e2c2f5e2027e048,0xea194311f913c2f,0xf3b4b31ea6a66e5f,0x1e25e04beb58f358,0xeb958feb1ea2c2f,0xe7f304f390e0c3f0,0xe00eae5faa232f7f,0x3eb1e01e2e5f2ea1,0x2c2f2e21e01e23b3,0x3e25e410e41ae42e,0xcba8ba1e00ea3baa,0x1e01e232eacba8ba,0xe21e33b39b0e39b3,0xe21e0800b0800b01,0xcb558b512e41403f,0xb59b58b8b55cb5cb,0xb585850b59b0e57,0xa7baa3e200fe48e2,0xe51e01e23e51e00e,0x208fe17e21e51e21,0x58b4e51e06a1e63e,0xe2cb5cb58b5cb58b,0xb59b0e59b2e51e01,0x850b5850b2e51e27,0x1e63e208fe103fe2,0xb68b6cb68b61e06a,0x9b4b1e01e21e6a6c,0x4b68f99b4b68f68f,0xb0800b01e23b33,0x4e45ae403fe21e08,0xe483f42424142451,0xe51e70edb7bdbdb1,0x5cb58b5cb58b58b4,0xb57b2e51e71edbcb,0xb1c7b1c7b59b0e59,0xb5850b50b572e57,0xe578f50e41e78585,0x2422441415252512,0xcb33cb38b8b33134,0x9b33b0e39b38b3cb,0x3130e40b787870b7,0xe472e43b5e413232,0xbcc1c1e493f0e434,0xc8c3e31e71c3b8c3,0xb1c3b2e31e7cc8cc,0x21e3f5f37e73b1c3,0xeb33b31ea1da3a2,0x331914541914341e,0xb1ea23f5f33578f5,0x914341911e03bb3e,0x3b0e2a2f22e34341,0x9294b3b4b3a6a6aa,0xe431e23221e07900,0xcc1c83f44344302f,0x3a4e31e71c3b8c3b,0x8ccc8c6d363a363a,0x2e31c33b2e31e7cc,0x304e73b1c3b1c3b,0xe306f30e45e700e7,0x5e434413232301f2,0x93f3e433e472e43b,0x1c3a36d63363aa33,0xe402e707333b0e3,0x8c3bcc1c33232313,0x8ccc8c3e31e71c3b,0x1c3b1c3b2e31e7cc,0x8faa1e369f37e73b,0x9431e0eb33b30ea8,0x9f3306f33194301f,0xe00ea88faa2a2f26,0x288f2ea60ea60ea1,0xb16f16f1ceb1e01e,0x2e23b33eb16f91ce,0x5e27e0779f1e016f,0xea4310e34334e23,0xe33b0e31ea6a6d63,0xea3aa231e25e01c0,0xbaa2323e31e01e30,0xe01e232ea1e00ea3,0xe232e21e01e21e31,0xcdb7b00355373732,0x5a552b5dbfb6cfb6,0x7bac7bac1d5db55a,0xb80b7b07b55eb7b5,0xe0500e5080b00b81,0xe75220503e505050,0x4717471775571e85,0x44f2cdb2e0b2f070,0xc552bdb1e82c2bdb,0x8bdbcb2c8bdbdbf2,0x7b557b1e81e0cb2c,0xf99b7b44f44f9b7b,0x80b2e80844f2e044,0xb5208804e800b2e,0xe70e85505500b520,0x1e7471747171e85,0x82c2bbc26f2c7c3e,0x2c8bbccb2c8bbc1e,0xebf2c1b2c2bbccb,0xc26f26f9b7c1e81e,0x6b1b1b7c26f99b7,0xb09e80b0e80b81e,0xe098f00e80b02020,0xbebaececabb331b1,0x80b20b80855eb1b6,0x1b0e21e00b00b82,0xb6b0075b75b0398f,0xb2b1b2bfb6cfb6c2,0x6b1b6bac6bac00e1,0x80b00b81b80b6b0,0x85e15000e51e0505,0x1e86a1e63e22e12e,0xb1b4b1e81e21e6a6,0x85e41e25e81e26b4,0xeafbfaa3e21e41e,0xc1e81e20cf2ea1e8,0xe71e25e81e23b331,0x1e74717471702e85,0x8ba1e80ea6baa3e2,0xcb1bcba8bacba8ba,0x9beb02e81e21b2ea,0xebeb6b1b9beb1b1b,0xe80b81e21bebeb1b,0x24e820e804e800b2,0x4545155e20b20b0e,0x55cb5cbcb558b515,0x89b0e57b59b58b8b,0x20b0e20e80b2e80b,0x3e21e51e85e7220b,0x1e23e51e80ea7baa,0x27e81e21e5eb51e8,0x91cfebaececa993e,0x330091b2cf1b90eb,0xb9bb90e373f82f94,0xb99bb9319189f93b,0xbab4cf60c60c3cfa,0xf95b996cf94b5cf4,0x90e33d99a9f94c99,0x391e3434389f9339,0x3a33cc8ccc8c3b3b,0xbb33eb91c3b1ceca,0x307b9f94d797993b,0x33525233139391b0,0xebaececa99522939,0x5243301b1b0ebbb9,0xbc9f933191922525,0xf60c60c7cfab0e9b,0x9acf94b9cf4bab8c,0xd99e9f94cd9f95b9,0x31dec3a0e3990e33,0x2deb33bcf3b33aa3,0x331930033ccf1b30,0x43bb3bb363f93f5f,0xc3b3b3933c9f9343,0x91c3b1c33cc8ccc8,0x397f9f94d797993b,0x75b75b01b1b0392e,0xb1b02b6b0031b3bb,0xba1b1b2cbc2cbc01,0x1b1b01d1becaeca1,0xbeb1beb6b7c6b7c0,0xb01b081b83e06b06,0x525201b0b5e01b01,0x2bbb92b52201b0e0,0xd9f97999f99bb9bb,0x91b1bbb91b1bbb79,0xfcab2b79f90038f9,0x2b2cabbc2b6bfc2b,0x3f1b1b60f2b2c9bc,0xf3f1b1b60f2b52ff,0xfcfc7c92b002b52f,0xb6b1b1b6bfc97c6b,0xfc90fc096b1b1b6,0xe01b0e02e1b0b3e,0x71e89e71b0091b1b,0xcbcfc2c7c770048f,0x2f2c1b2c60fbc2cf,0x1b1b7c2c00bc3e85,0xfc1e8fc007c1e86b,0x5e08fcde01e81b00,0xf9a9f99bb9bb1e2b,0x9bb9bbf9f9e9f9b9,0x6c1e2bdcf2b2b3e0,0x2e2bfb2b6c2bfb2b,0x21dffcfac91e0ecf,0x1df3c031df9ac3cf,0x31df2e0231df3c13,0x31ba8f4e0a8f1e03,0xeb1b6bebaececa93,0xf01b0e00b00fc01b,0x2cbc2b6b00797998,0x97c6b7c1b1b2cbc,0x1b1e01b2e081b809,0x7b5aa551da553535,0x2f22e30e20505eb5,0x22a552ea7b32322c,0x7b227b7beb7beba,0xe56e20222e01b1b0,0xba0e29b0e24e57b9,0xe51e303301e3adbd,0xadb0dbdba7bdba1,0xb01b1b03e5dbadba,0xba8f01b1b01e51e7,0x1e01e31ea0e21e51,0xea7baa3e21e51e3,0xb1e03e23e51ea1e0,0x7b2e21e57beb7be,0x31df7e21e50e01b0,0xe63e2de12520af25,0x1e26655a61e06a1,0x205501e27b554b1e,0xaba0dfaa3e2de45e,0x2ca0dfa55aa1e00e,0x501e27b551c1e01e,0x7556e702fe85e205,0xa552eafa0dfaa3e2,0xe27b55eb1e20b0df,0x1b0dfaa3e200fe45,0xe22b0df2ea1e00ea,0x1e01e23b331c1e01,0x5e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w421,w1,w2,w29,w43,w320],[w386,w354,w0,w1,w2,w29,w43]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 127) (nx := stop_x_7) (decHints stop_P 60 [0x1e06a1e63e200fe1,0x1af4b1e01e21e6a6,0xf57e21e01e21af4b,0x24e57bae502fe20a,0xaa1e51e01e31ea0e,0xe51e03e51e00ea7b,0x5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 82 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w29,w59,w43,w320],[w62,w0,w1,w2,w29,w43,w320],[w52,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w152,w320],[w136,w0,w1,w2,w29,w43,w320],[w96,w0,w1,w2,w29,w43,w320],[w327,w0,w1,w2,w29,w43,w320],[w327,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w320,w422],[w423,w0,w1,w2,w29,w43,w320],[w368,w0,w1,w2,w29,w43,w320],[w368,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w155,w320],[w113,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w43,w320,w424],[w425,w0,w1,w2,w29,w43,w320],[w0,w1,w2,w29,w333,w43,w320],[w0,w1,w2,w29,w43,w320,w416],[w386,w0,w1,w2,w29,w43,w320],[w354,w0,w1,w2,w29,w43,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 82) (nx := stop_x_8) (decHints stop_P 1771 [0xe0b81e0b41414141,0x4414ed1441410f12,0xbfb36f6c36ffb6c,0xb88b8cb88b88b81e,0xb6cfba30df6ccb8c,0xe0bfb0fb6cb30dff,0x31c36f89b0e89b81,0xb80b0b36f001c3b3,0x2f80e0b80b0b82e0,0xe822f0e831f0e80,0x8b80e0b30042f882,0xb8f89b88b8cb8cb8,0x94f0e80b80b9b0e8,0x13f0e820e8a4f0e8,0x72e10e0b80e0b5e1,0xbfbb8f66fb672e1,0xb66fb6fb340df61e,0x6b4b1b4b1e0bfb0f,0x62f5e0bb8f004b,0x8b1cb1cb18b1e11b,0x10b19b0e154f19b1,0x12120e14110b1818,0x110f2e154f3e1b4f,0x4f1e623f6e151f2e,0x774b5e6540df3e65,0x4b54f4b3b334b24f,0x724f724f7375b54f,0x414141413a0f341f,0xf12e41151f114141,0x4fdb64f6db441461,0x655c40dfdb676766,0xb4cb48b48b4d40df,0x1e76db6dbcb4cb48,0xf49b0e49b47b551c,0x755764f1c64f1c64,0xe11e7840b4840b4,0x2424d0f45c0f5b0f,0xcb1cbcb118b1e144,0xe146f19b18b8b11,0xb118120f8110b19b,0xc4f12120e14110b0,0xe6d4f2e133f00fe1,0xe655b50df3e646f1,0xf4b7b554b6b774b3,0x703f7551b46f4b46,0xb1e45e0f543f703f,0x2f49b48b4cb4cb48,0xb484840b49b0e4d,0x141f0f42420e40e1,0x14714414d2f14414,0x441401f133f11441,0x67676d2f8cd2f61c,0xc560df636460df8c,0x1c3b331c1e768c68,0xf353f5e7d2f1cd2f,0x1cb1cb18b10e2311,0xb19b0e1dd19b18b,0xe10b0b118172f811,0xe1411e4f0e163f0,0xa1f0e1dd0e160e16,0x161f0e100e1ed0e1,0xf71f110e21201f0e,0x2af606606dd1e621,0x4bdd4b07706222e6,0x2207070dd224bdd,0x1dd1616182f2281f,0x183f01f4f73f1a1f,0xa6d21f71fa2f193f,0x62afa0a606ddadd6,0x1fdd0622a870df6a,0x2a1fdda1fdda1f0a,0xf022005f0a3f0dd2,0x141414141c5f2297,0x6d243e2124141414,0x6a6aa1e06aa3af6a,0x8b2cb28b2e2880df,0xb2e23b331c1e0cb2,0x2e21e03af29b0e29,0x207f2e2820b2820b,0xb28b2dd12e217f2e,0xe2c8f29b28b2cb2c,0xe20b282820b29b0,0x2de10e2b3f0e215f,0xe6a61e06a1e6212e,0x8f4bc8f4b1e01e21,0xb448b48e21e01e2c,0x49b48b8b44cb4cbc,0x484840b49b0e490f,0xe125f0e4c3f0e40b,0x14480f1446d144a1,0x3f1447144014490f,0x1f71f1144d4f1442,0x690fa6d6a210e22,0x622a6d6a6d8fa076,0xf221c3b331c0770,0x432235f022070709,0xf490f4d8fa46d6d,0x71f45f491f404748,0x6d90fa6d6dadd21f,0xa6d6da6dd8fa0770,0x80f90f80f0770a22,0x707090f2280f90f,0xfbfb755f22d3f022,0x2e81875571e0b2e7,0x56ffb6c7700a3f74,0xdf6c1e0bfb56f6c,0xb88b8190dffb5509,0xb6ccb8cb88b8cb88,0xb87b557b1e0bfb0f,0x6f007b56f89b0e89,0x80b0b80b0b83e0b5,0xe865f8505e3f3e0b,0xcb88b810e842e820,0xe866f89b88b8cb8,0xe820e81e0b80b9b,0x80b0b2e7fbfb759f,0x6c770005f2e70e0b,0x1e0bfb66f6c66ffb,0xdffb6cfb790df6c,0xb80b0bfb0fb6c89,0x6f007c6b1b1b7c0e,0xd5f85e0b80e0b6,0xb80b0b2e7fbfb71b,0x8a7f8183e21e70e0,0xbaa4affba04f842e,0x90dffbafbaa1e0bf,0x8b8cb88b88b81e2c,0xb0e0b80b0bcb8cb8,0xe89b81e26beb1be,0x86e0b80b0b4af89b,0xf2e875f81e280b0b,0xb810e840e80e0b27,0x8089b88b8cb8cb88,0xe800e80b80b9b0e,0xe0b2e7fbfb70e0b0,0xdffba0022001e71,0xfb2ba1e0bfb2bad9,0xe0bfb220e90dffba,0xe0b02206b1b1b7c1,0xa02200e0b80e0b82,0x2f02dfdfd2da1d1d,0x85f447f137f062f4,0x3f43fb0f41f414f1,0xad3f35f2297f81f5,0xba0a2b01dfda1d1d,0xdfacb1d8bacb1d8,0xfd0a22a1d1da1d2a,0xd9b2dfdfd9b2d02d,0xfd22dfd2dfd2dfdf,0xfc7f8b7f0b0fdfd2,0xf08f7f0be7f0b0d7,0x34f0e20220d5f0e3,0x34f0e218f2d1fb2f,0x31e033b3eb1eab2f,0x242e238f214e2355,0xaa1e00ea5afaa48f,0x8b28b2e2ea0dfa55,0xb1e0cb2cb28b2cb2,0x29b0e29b2e27b55e,0x20b20b2e205505af,0xe218f2c2f2820b28,0xf11e278f45e2d1f3,0xb28b2cb2cb28b2f5,0x2820b29b0e2e1f29,0xeb1ea0e21d220b28,0xfa0f1e0ebe1fe1f,0xae1faa3e211fe0fc,0x1e25b0df2ea1e00e,0x2e2e1febe1feb1e0,0x315206f6e21e0e1f,0xbcb6afdb8b513454,0xb9b58b8b7afacb5c,0xb0b59b7bd1f5d1f7,0xb2f34f0e20b08581,0x3033b37ba19f3a1d,0x322c5f82f355301b,0x7bd1fad1fe5fa55f,0x6afdb557afa0a1b0,0x7b557b01b1b0a22a,0x2201b550d1f227b,0x206f0e2b2f34f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w29,w43,w320]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 39 [0xbed10f0b1e9b1e8b,0x94f42f22f31f02f0,0xb51fb4f62f13fa4f,0xe9b1e8bcb6e8b3e9,0xa0f0b41f0b23f0b9,0xfd0fc0fb0f61f0b,0x2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0x5757fffafc00f0f0
def wit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 20) (p2 := 28) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129279__k13

theorem PEqualNP.Outside.V_meta_129279__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293780457708384496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293780457708384496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129279__k13.upper, PEqualNP.Outside.V_meta_129279__k13.lower⟩
