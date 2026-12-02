import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127495__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 17216961135462248174
def w5 : Nat := 18085043209519168250
def w6 : Nat := 4919131752989213764
def w7 : Nat := 5787213827046133840
def w8 : Nat := 3674993371882992384
def w9 : Nat := 18446462603027742720
def w10 : Nat := 9838263505978427528
def w11 : Nat := 2459565876494606882
def w12 : Nat := 17940362863843014904
def w13 : Nat := 14178673876263027908
def w14 : Nat := 723401728380766730
def w15 : Nat := 15914838024376868060
def w16 : Nat := 3472328296227680304
def w17 : Nat := 14699973487531969536
def w18 : Nat := 18014673391583296000
def w19 : Nat := 12610271374108307200
def w20 : Nat := 3526372316402430192
def w21 : Nat := 17197820544983690922
def w22 : Nat := 17149969068787297792
def w23 : Nat := 12731870419501494448
def w24 : Nat := 13474975696904305408
def w25 : Nat := 13889313184910721216
def w26 : Nat := 17294086455919964160
def w27 : Nat := 5764695485306654720
def w28 : Nat := 6124988953138320640
def w29 : Nat := 868082074056920076
def w30 : Nat := 1080880403494997760
def w31 : Nat := 11596945995831746800
def w32 : Nat := 16927600444109941482
def w33 : Nat := 4539697694678990592
def w34 : Nat := 12587190073825341102
def w35 : Nat := 17510262536618963712
def w36 : Nat := 2497847057451721386
def w37 : Nat := 18226345803934399728
def w38 : Nat := 18062524867779689130
def w39 : Nat := 768438411859724970
def w40 : Nat := 12658122850304700330
def w41 : Nat := 10127624197330734220
def w42 : Nat := 12249977906276641280
def w43 : Nat := 18422818335611355050
def w44 : Nat := 47851476196393130
def w45 : Nat := 18229723555195321596
def w46 : Nat := 18432388630850633676
def w47 : Nat := 18378344610675883788
def w48 : Nat := 57421771435671756
def w49 : Nat := 18442521884633399280
def w50 : Nat := 18446550907555369040
def w51 : Nat := 17361376567555522560
def w52 : Nat := 264913582878960
def w53 : Nat := 17361553176610775200
def w54 : Nat := 15987159432502824140
def w55 : Nat := 9838338564826909900
def w56 : Nat := 11574515958619894000
def w57 : Nat := 17361429550272098352
def w58 : Nat := 18229670572478745804
def w59 : Nat := 868294004923223244
def w60 : Nat := 18446650250148948650
def w61 : Nat := 6148820867675914240
def w62 : Nat := 14757170082422194176
def w63 : Nat := 18446687779573189836
def w64 : Nat := 225176545447116
def w65 : Nat := 3689292520605548544
def w66 : Nat := 280375465148160
def w67 : Nat := 3617008641903833650
def w68 : Nat := 1085086035472220160
def w69 : Nat := 12614488001201809920
def w70 : Nat := 187647121205930
def w71 : Nat := 17361652519204354810
def w72 : Nat := 67555068168110330
def w73 : Nat := 18442334280461866320
def w74 : Nat := 48038393173158570
def w75 : Nat := 18446727516610621680
def w76 : Nat := 18432332555757604044
def w77 : Nat := 12297642465496268970
def w78 : Nat := 18441940234392235758
def w79 : Nat := 6144110851919201348
def w80 : Nat := 6147501797319659600
def w81 : Nat := 18442505391958978800
def w82 : Nat := 18082228459751406330
def w83 : Nat := 70369817935872250
def w84 : Nat := 275951648832250
def w85 : Nat := 11038065953290
def w86 : Nat := 18082228416801733360
def w87 : Nat := 18446649520004508160
def w88 : Nat := 281105609588650
def w89 : Nat := 18446463333172183210
def w90 : Nat := 15982393049595305420
def w91 : Nat := 18446556061516125440
def w92 : Nat := 18085032171453214960
def w93 : Nat := 12297641735351828480
def w94 : Nat := 17361464872083148880
def w95 : Nat := 12295014589755599520
def w96 : Nat := 281406257299440
def w97 : Nat := 12297818344407081120
def w98 : Nat := 18374686483949813760
def w99 : Nat := 11574438692158220970
def w100 : Nat := 12297828652328593920
def w101 : Nat := 17361657973812822000
def w102 : Nat := 12249978636421081770
def w103 : Nat := 18446742978492890880
def w104 : Nat := 71776119077928960
def w105 : Nat := 6848390681519087370
def w106 : Nat := 14738254668489084040
def w107 : Nat := 14954993707731570570
def w108 : Nat := 14974187289516638208
def w109 : Nat := 11068102738362092748
def w110 : Nat := 12804280132155076848
def w111 : Nat := 16493572652760625392
def w112 : Nat := 17723336826295808240
def w113 : Nat := 18413248332429852620
def w114 : Nat := 6144129543616877892
def w115 : Nat := 18389041707765399552
def w116 : Nat := 18422724877122972330
def w117 : Nat := 8608349214746279936
def w118 : Nat := 8574853692509913088
def w119 : Nat := 18413117198488340616
def w120 : Nat := 17216698429492559872
def w121 : Nat := 2459791053040053998
def w122 : Nat := 1075813776603614958
def w123 : Nat := 17153909778591706638
def w124 : Nat := 18378908608601456640
def w125 : Nat := 67253750442421998
def w126 : Nat := 2315115122590281968
def w127 : Nat := 15986934255957377024
def w128 : Nat := 18384294162584445474
def w129 : Nat := 17072280789786094828
def w130 : Nat := 17005851681654631424
def w131 : Nat := 6872211557990727680
def w132 : Nat := 11574427654092267680
def w133 : Nat := 17050888365133589664
def w134 : Nat := 3673304496252531450
def w135 : Nat := 18070969245931993800
def w136 : Nat := 18028747355170470450
def w137 : Nat := 14846905667382070794
def w138 : Nat := 3684563667122271010
def w139 : Nat := 13522827173100698538
def w140 : Nat := 18422537230001766400
def w141 : Nat := 3708432819026329600
def w142 : Nat := 17216886076613765802
def w143 : Nat := 3472540227093983472
def w144 : Nat := 14738310889611001770
def w145 : Nat := 13455272147882261178
def w146 : Nat := 6849693559848632320
def w147 : Nat := 4919056694140731392
def w148 : Nat := 1229764173535182848
def w149 : Nat := 18398892232440938240
def w150 : Nat := 23925373025976320
def w151 : Nat := 6144035793070718976
def w152 : Nat := 12288352837779914700
def w153 : Nat := 6187102340690804940
def w154 : Nat := 6129680569255133184
def w155 : Nat := 18432107379212156928
def w156 : Nat := 18441865175543753386
def w157 : Nat := 12316969972951591662
def w158 : Nat := 8102099357864587376
def w159 : Nat := 18413248040372076424
def w160 : Nat := 8574984534393648896
def w161 : Nat := 16204198715729174752
def w162 : Nat := 66992066674950382
def w163 : Nat := 67555025218437360
def w164 : Nat := 18384537154654240546
def w165 : Nat := 15924971278159633664
def w166 : Nat := 13527405908887011328
def w167 : Nat := 5497853135693827148
def w168 : Nat := 18420003542893920160
def w169 : Nat := 6845575888801652480
def w170 : Nat := 14902075604643794638
def w171 : Nat := 18377781652132396810
def w172 : Nat := 17654379923751630080
def w173 : Nat := 17207390840222969548
def w174 : Nat := 17339123139398922400
def w175 : Nat := 14766965554206919918
def w176 : Nat := 18398611856975790080
def w177 : Nat := 9857404096456984780
def w178 : Nat := 17216923606038006988
def w179 : Nat := 18422817605466914560
def w180 : Nat := 6125175870115086080
def w181 : Nat := 18229710309516177648
def w182 : Nat := 13527593556008217258
def w183 : Nat := 18216212550151634124
def w184 : Nat := 3688504376926679856
def w185 : Nat := 12320347724212513530
def w186 : Nat := 14770906264011328764
def w187 : Nat := 11577242446809702570
def w188 : Nat := 14973571339666640844
def w189 : Nat := 12153149036796881064
def w190 : Nat := 18446612720724707464
def w191 : Nat := 18446639212082995360
def w192 : Nat := 8606510212828919664
def w193 : Nat := 18446726485818470400
def w194 : Nat := 17213020425657839328
def w195 : Nat := 14757958217511128270
def w196 : Nat := 6147694899049332720
def w197 : Nat := 14757320200119158920
def w198 : Nat := 3689330050029789730
def w199 : Nat := 18442428082547632800
def w200 : Nat := 18429010879589711808
def w201 : Nat := 18428941610357145792
def w202 : Nat := 13889382454143287232
def w203 : Nat := 18229445395933298688
def w204 : Nat := 18422255377067868072
def w205 : Nat := 18446648042535757992
def w206 : Nat := 6293499005738876928
def w207 : Nat := 278159262022908
def w208 : Nat := 6076574518398440532
def w209 : Nat := 70932776479359228
def w210 : Nat := 12297266423929547432
def w211 : Nat := 18229722472863562752
def w212 : Nat := 17578660955975578368
def w213 : Nat := 18388250265551646768
def w214 : Nat := 3472555895134682928
def w215 : Nat := 18226291996584102912
def w216 : Nat := 18432372086636605632
def w217 : Nat := 17348147020308742092
def w218 : Nat := 18389305796714557488
def w219 : Nat := 1139130107186577612
def w220 : Nat := 9847833801217706154
def w221 : Nat := 18446612866753595562
def w222 : Nat := 8598779065535889408
def w223 : Nat := 17577605424812667648
def w224 : Nat := 18216198479838769152
def w225 : Nat := 3688729501932519408
def w226 : Nat := 18442465603381939392
def w227 : Nat := 18442296759627559728
def w228 : Nat := 9838301035402668714
def w229 : Nat := 17524614461899665408
def w230 : Nat := 14754073788958179312
def w231 : Nat := 18215934597048041472
def w232 : Nat := 9847270842674219176
def w233 : Nat := 1085102528146640640
def w234 : Nat := 3689345503322124336
def w235 : Nat := 9838298827789478056
def w236 : Nat := 14974412466062085324
def w237 : Nat := 9838263652007315626
def w238 : Nat := 1012762419733073422
def w239 : Nat := 144680345676153346
def w240 : Nat := 9570295239278626
def w241 : Nat := 17651002172490708212
def w242 : Nat := 18394107449893519172
def w243 : Nat := 2814792717434890
def w244 : Nat := 18397485201154441040
def w245 : Nat := 1083695196212432650
def w246 : Nat := 17364456273855836410
def w247 : Nat := 17721934948970067440
def w248 : Nat := 1085097073538173450
def w249 : Nat := 71776849222369450
def w250 : Nat := 18445899635894321148
def w251 : Nat := 9982943851654580874
def w252 : Nat := 18388477864458649392
def w253 : Nat := 18446686903399861248
def w254 : Nat := 3746713415867891712
def w255 : Nat := 12288259087233755784
def w256 : Nat := 1084258154755919628
def w257 : Nat := 281251638476748
def w258 : Nat := 17365019232399323388
def w259 : Nat := 17307597460963651632
def w260 : Nat := 17577817561837401072
def w261 : Nat := 18432387754677305088
def w262 : Nat := 12297791853048793224
def w263 : Nat := 1085099281151364108
def w264 : Nat := 71776995251257548
def w265 : Nat := 17361654726817545468
def w266 : Nat := 18374967735588290508
def w267 : Nat := 17578658688232845552
def w268 : Nat := 18389322083230547712
def w269 : Nat := 922126094231669964
def w270 : Nat := 1152640029898506240
def w271 : Nat := 6147507294877799760
def w272 : Nat := 14754017507706719424
def w273 : Nat := 18442240478376099840
def w274 : Nat := 12252792698994076170
def w275 : Nat := 18442520853841248000
def w276 : Nat := 71777149870080240
def w277 : Nat := 12297652773417781770
def w278 : Nat := 14757448241684217084
def w279 : Nat := 18374967890207113200
def w280 : Nat := 18379188984066604800
def w281 : Nat := 17294102948594384640
def w282 : Nat := 3689348595698578176
def w283 : Nat := 14757451334060670924
def w284 : Nat := 14771750482783227084
def w285 : Nat := 17365863605790044400
def w286 : Nat := 12250071364765024000
def w287 : Nat := 4557361348983324672
def w288 : Nat := 18084954904991541930
def w289 : Nat := 17216945682169913568
def w290 : Nat := 12297917687000660730
def w291 : Nat := 13527600178847789232
def w292 : Nat := 71776806272696480
def w293 : Nat := 6510615555426900570
def w294 : Nat := 6868094230541131600
def w295 : Nat := 11601167776886005920
def w296 : Nat := 14829453952533974476
def w297 : Nat := 18445331179792694010
def w298 : Nat := 18086450584403049210
def w299 : Nat := 792363097690933770
def w300 : Nat := 17279449533789302732
def w301 : Nat := 18397292786619535440
def w302 : Nat := 5836471947981967440
def w303 : Nat := 724809103264647690
def w304 : Nat := 5788621201930014800
def w305 : Nat := 18445336677350834170
def w306 : Nat := 360293467831665920
def w307 : Nat := 18446738554676574970
def w308 : Nat := 18446473641093696010
def w309 : Nat := 88304527626320
def w310 : Nat := 6148909172203540560
def w311 : Nat := 14757382013288497344
def w312 : Nat := 12321754755499010730
def w313 : Nat := 18446744073456906480
def w314 : Nat := 1085094865924982792
def w315 : Nat := 13527612320535064752
def w316 : Nat := 18427603483230273456
def w317 : Nat := 12297829382304604320
def w318 : Nat := 18389322302273683248
def w319 : Nat := 18446744069414584320
def w320 : Nat := 3689348814691381296
def w321 : Nat := 7378697629483820646
def w322 : Nat := 14757178912874956808
def w323 : Nat := 18432387789037043464
def w324 : Nat := 3689294728218739202
def w325 : Nat := 17216961135428562156
def w326 : Nat := 18422818335610699680
def w327 : Nat := 4919131753123957836
def w328 : Nat := 18446612720724707978
def w329 : Nat := 18446500132451983906
def w330 : Nat := 262705969688302
def w331 : Nat := 8608386744170521122
def w332 : Nat := 9838263505843683456
def w333 : Nat := 8608480567613223024
def w334 : Nat := 17216961135226446048
def w335 : Nat := 2459565876460920864
def w336 : Nat := 15987178196995985616
def w337 : Nat := 4294904330
def w338 : Nat := 252643850
def w339 : Nat := 15987178197198101724
def w340 : Nat := 9838263506045799564
def w341 : Nat := 2459565876629350954
def w342 : Nat := 13527612320703494842
def w343 : Nat := 9838263506012113546
def w344 : Nat := 17506321826814554866
def w345 : Nat := 18446537661876225092
def w346 : Nat := 14468034567615334600
def w347 : Nat := 4294945450
def w348 : Nat := 14757432788391882478
def w349 : Nat := 14757245141270676548
def w350 : Nat := 11719107999768421026
def w351 : Nat := 12297679264776069666
def w352 : Nat := 6148914691152302160
def w353 : Nat := 14757395258765525184

def s0_T : Nat := 15625477333024561368
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [2,4,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 17285079119224172512
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,256,512]
def s1_QM : List Nat := [1,2,8,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1446803456761533460
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16]
def s2_QM : List Nat := [1,8,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w5],[w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w1,w5],[w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12306]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8391460049216894068
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 4 2 4 85 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 8232705739953566272
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (18374966859414961920,3,[1,0,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[1,0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0,2]],[6,9,12],[1,2,4,7,8,11])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,512,4096]
def s4_QM : List Nat := [2,4,16,128,256,2048]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 63 3 6 64 4161 262143 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,1,2]]
def s4_d_3 : List (List Nat) := [[w8,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 4 [12816]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 8607016881531012160
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,10,17,20,24],[1,2,4,7,8,11,16,19])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [64,1024,131072,1048576,16777216]
def s5_QM : List Nat := [2,4,16,128,256,2048,65536,524288]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 5 8 256 4311810305 1099511627775 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [2272]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 5998886239397237568
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,3,[2,0,1],true) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[2,0,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[6,9,12],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [64,512,4096]
def s6_QM : List Nat := [2,4,16,128,2048,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 63 3 6 64 4161 262143 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_3 : List (List Nat) := [[w7,w1,w2,w3],[w8,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 6139343077442278400
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[10,12,17,20,24],[1,2,4,8,11,13,19,22,25])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1024,4096,131072,1048576,16777216]
def s7_QM : List Nat := [2,4,16,256,2048,8192,524288,4194304,33554432]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 511 5 9 512 68853957121 35184372088831 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2528]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 8680820740569200760
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64]
def s8_QM : List Nat := [2,4,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2,5]]
def s8_d_1 : List (List Nat) := [[w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w10,w0,w2],[w10,w2],[w11,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (decHints s8_P 5 [274960]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3761688987579986996
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32]
def s9_QM : List Nat := [1,2,8,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w1,w12],[w13,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w10,w1,w2],[w6,w1,w2],[w1,w2,w5],[w14,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 8536140394893047414
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,32,64]
def s10_QM : List Nat := [1,8,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_1 : List (List Nat) := [[w0,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w1,w5],[w16,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12321]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4490157342852136528
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,4,[1,2,0],false),(17361641481138401520,3,[3,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(0,[]),(3,[(1,1,2)]),(1,[(3,0,1)]),(4,[]),(1,[(1,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(0,[(3,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,6,9,10,11,12,13],[0,1,2,3,5,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,64,512,1024,2048,4096,8192]
def s11_QM : List Nat := [1,2,4,8,32,128,256,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,3,2,4,0,7,5,14,12,13,15,19,6,16,17,21],[22,8,9,18,20,23,24,25,26,27,11,10,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]]
def s11_d_3 : List (List Nat) := [[w0,w17,w2,w18],[w0,w19,w17,w2],[w20,w21,w2,w3],[w17,w22,w21,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [4]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := rfl
def s11_d_4_0 : List (List Nat) := [[w0,w23,w1,w2,w3],[w0,w24,w1,w2,w3],[w0,w25,w1,w5,w3],[w0,w17,w2,w5,w3],[w8,w0,w2,w5,w3],[w0,w1,w26,w5,w3],[w0,w1,w2,w18,w3],[w27,w0,w1,w2,w3],[w0,w19,w1,w2,w3],[w7,w28,w1,w2,w3],[w7,w0,w25,w1,w3],[w29,w7,w0,w1,w3],[w7,w0,w17,w2,w3],[w8,w7,w0,w2,w3],[w7,w0,w1,w26,w3],[w30,w7,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 18 [1376748633658065952,841]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w31,w0,w1,w2,w3],[w0,w1,w32,w2,w3],[w33,w0,w1,w2,w3],[w0,w34,w1,w2,w3],[w34,w1,w2,w3],[w0,w1,w2,w35,w3],[w0,w1,w21,w2,w3],[w1,w21,w2,w3],[w20,w0,w1,w2,w3],[w0,w17,w21,w2,w3],[w17,w21,w2,w3],[w36,w17,w2,w3],[w0,w17,w2,w37,w3],[w20,w0,w17,w2,w3],[w0,w1,w2,w38,w3],[w1,w26,w2,w38,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 43 [2603102858349007392,4904495041356477035,2360482424664076914,55]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_2 : List (List Nat) := [[w1,w2,w38,w3],[w39,w1,w26,w2,w3],[w0,w40,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 3 [1638]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ (s11_d_4_1 ++ s11_d_4_2))
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 s11_l_4_2))
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 35 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w6,w0,w1,w2,w3],[w0,w1,w2,w5,w3],[w7,w0,w1,w2,w3],[w28,w0,w1,w2,w3],[w0,w25,w1,w2,w3],[w29,w0,w1,w2,w3],[w0,w17,w1,w2,w3],[w0,w17,w2,w3],[w8,w0,w2,w3],[w0,w1,w26,w2,w3],[w30,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 35) (nx := s11_x_4) (decHints s11_P 240 [3675941229546320688,168663242555720194,6129833759432948226,3583089663833931811,13599668789358834515,3586361403707170493,158403415550151475,2306899717197552498,9906761981112352,3467771896507666720,1243556731418100348,72059801661351200,13495672678581453824,16212974888613437761,6781505913354288641,12948045935380848579,4410464486126788653,5845308468459733557,273]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 11 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 11) (nx := s11_x_5) (decHints s11_P 26 [12694419278612628227,12760027810082032387,5]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 6138499958182008112
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,256,4096]
def s12_QM : List Nat := [1,64,512,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_1 : List (List Nat) := [[w41,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w10,w1,w2],[w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1535750906632475984
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,6,8,10,12],[0,2,5,7,9,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,64,256,1024,4096]
def s14_QM : List Nat := [1,4,32,128,512,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 5 6 64 17043521 1073741823 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2016]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 6908627245672194016
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,3,1],false) := mkSlice (w := 4) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,3,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,6,9,10,12,14],[1,2,3,4,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,512,1024,4096,16384]
def s15_QM : List Nat := [2,4,8,16,8192,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w31,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w42,w0,w1,w2,w3],[w0,w1,w2,w3,w43],[w44,w0,w1,w2,w3],[w28,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [108928994247968]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 17 [6773987265814274784,123138]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 6293313557640927062
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,256,512,1024]
def s16_QM : List Nat := [1,8,32,2048,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 6 5 32 34636833 1073741823 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2272]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 6221254864074593878
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,16]
def s17_QM : List Nat := [1,8,32]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 3 3 8 73 511 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,2,5]]
def s17_d_1 : List (List Nat) := [[w0,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w1,w45],[w0,w45],[w29,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 3 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 3) (nx := s17_x_2) (decHints s17_P 5 [274960]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 519047777094993716
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(1,[]),(0,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,4,8,9,10],[0,1,3,6,7,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,16,256,512,1024]
def s18_QM : List Nat := [1,2,8,64,128,2048,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 511 5 9 512 68853957121 35184372088831 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,5,1,4,7,8,10,6,9,0,2]]
def s18_d_3 : List (List Nat) := [[w0,w2,w45,w46],[w0,w1,w2,w47],[w29,w0,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 3 [553]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w45,w3],[w29,w0,w1,w2,w3],[w0,w1,w2,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 20 [2483486868481528586,71255]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 22 [1245337991002469088,336859414]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 1393603801387569990
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (281470681808895,6,[2,0,1,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(281470681808895,6,[2,0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,6,8,9,12,16,17,18,20],[0,3,4,5,10,13,19,21,26])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,64,256,512,4096,65536,131072,262144,1048576]
def s19_QM : List Nat := [1,8,16,32,1024,8192,524288,2097152,67108864]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [143328]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 1391633519499809616
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,256,512,4096]
def s20_QM : List Nat := [1,2,4,32,128,1024,2048,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 511 5 9 512 68853957121 35184372088831 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,1,2]]
def s20_d_3 : List (List Nat) := [[w8,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 4 [12816]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 537062450486577012
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,1,2)]),(3,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[2]],[2,4,5,6,8,9,10],[0,1,3,7,11,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,16,32,64,256,512,1024]
def s21_QM : List Nat := [1,2,8,128,2048,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 7 7 127 7 7 128 4432676798593 562949953421311 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[2,4,6,3,8,0,1,5,7,11,10,9]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [5]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w45,w3],[w48,w0,w1,w2,w3],[w0,w1,w2,w3,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 7 [24199942]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 17 [1317902778045051616,8459]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 18435766382111555544
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [8,16,256,512]
def s22_QM : List Nat := [1,2,4,32]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 6912554701207524320
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,7,[1,0,3,2],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,7,[1,0,3,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[5,6,9,12,17,18,23,27,30],[1,2,4,11,16,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,64,512,4096,131072,262144,8388608,134217728,1073741824]
def s23_QM : List Nat := [2,4,16,2048,65536,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 9 6 64 285942833483841 18014398509481983 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [102368]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 3981242819539908416
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,9,10],[1,2,4,7,11,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,512,1024]
def s24_QM : List Nat := [2,4,16,128,2048,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 63 3 6 64 4161 262143 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2]]
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 9 [530506171028192]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 18068717411758045888
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [64,128,2048,4096]
def s25_QM : List Nat := [4,8,16,32,256]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 31 4 5 32 33825 1048575 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 529019162150269984
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3472328296227680304,4,[4,0,3],false) := mkSlice (w := 4) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (17361641481138401520,6,[1,0,4,3],false) := mkSlice (w := 4) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (18446462603027742720,4,[1,3,2,0],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(1229782938247303441,4,[2,3,4],false),(71777214294589695,6,[1,0,2,4],false),(4919131752989213764,4,[2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(3472328296227680304,4,[4,0,3],false),(12249977906276641280,4,[1,2,4],false),(13889313184910721216,4,[0,3,4],false),(17361641481138401520,6,[1,0,4,3],false),(281470681808895,5,[0,1,3,2],false),(18446462603027742720,4,[1,3,2,0],true),(264913582878960,3,[1,0,3],false)]
set_option maxRecDepth 16384 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(3,0,1)]),(5,[(1,1,2)]),(6,[]),(7,[]),(5,[]),(8,[]),(8,[(2,1,2)]),(4,[]),(0,[(0,0,3)]),(9,[(1,0,2)]),(2,[(0,2,3)]),(8,[(1,1,3)]),(3,[(0,0,2)]),(4,[(0,2,3)]),(4,[(2,2,3)]),(2,[(2,2,3)]),(9,[(3,0,2)]),(8,[(3,1,3)]),(8,[(1,1,2)]),(10,[]),(2,[(3,0,2)]),(2,[(2,0,3),(3,4,2)]),(4,[(2,1,3),(3,4,2)]),(9,[]),(2,[(0,0,2)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(11,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,10,12,13,14,16,17,18,20,22,24,25,26],[1,2,4,6,7,8,9,11,15,19,21,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,1024,4096,8192,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864]
def s26_QM : List Nat := [2,4,16,64,128,256,512,2048,32768,524288,2097152,134217728,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 32 32 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,3,0,9,6,11,2,13,7,5,8,27,12,15,4,18],[16,19,21,23,14,17,20,24,32,36,37,38,39,44,10,22],[33,34,35,40,41,42,43,28,29,30,45,46,31,25,26,47]]
def s26_d_6_0 : List (List Nat) := [[w6,w1,w2,w43,w9],[w0,w15,w2,w3,w9],[w41,w0,w2,w3,w9],[w0,w1,w2,w3,w9,w50],[w0,w1,w51,w2,w43,w9],[w52,w0,w1,w2,w43,w9],[w28,w0,w1,w51,w2,w9],[w52,w28,w0,w1,w2,w9],[w0,w1,w53,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 219 [121040837159027234,1225510926883371806,72356734231970064,16437718508316393745,16472648549990858241,2532082649225437989,12846266327492814179,1184472062087600929,12345900086690798379,4909687815277325099,3119680948223873282,16336573582424119595,12833897427390085552,13093566155406946561,7740394440407627451,13236567144692597798,12833887742780945591,6153119637555970785,9572479869494]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w0,w54,w2,w3,w9],[w55,w0,w2,w3,w9],[w56,w0,w1,w2,w3,w9],[w16,w0,w1,w51,w3,w9],[w0,w1,w57,w3,w9],[w0,w2,w58,w3,w9],[w59,w0,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 133 [1157707747711520784,4933561939545591312,5159602987501420039,6152399781158470260,12727229134187672358,11554831355118070021,12168902320640478155,4434791285978147241,8494202893925109729,10924213235322653451,1890629530]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (s26_d_6_0 ++ s26_d_6_1)
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append s26_l_6_0 s26_l_6_1)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 16 = s26_d_6.length := rfl
def s26_d_7_0 : List (List Nat) := [[w0,w1,w4,w2,w3,w9],[w6,w0,w1,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w0,w1,w2,w43,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 16) (nx := s26_x_6) (decHints s26_P 177 [3475900325769118690,4504013291675664,2170772284040668176,6940135399296610304,5035589678674219008,4272192416635925026,2532065582244276539,2480361897480765696,4934894360291788354,16406089122100158644,2181399252659343378,193687929282736866,12879929780724579921,1987263]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_1 : List (List Nat) := [[w28,w0,w1,w2,w9],[w0,w1,w2,w3,w9,w60],[w61,w0,w1,w2,w3,w9],[w0,w25,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 16) (nx := s26_x_6) (decHints s26_P 174 [72340210983002706,2594915781758660801,1225278234796494914,13024605715451351296,7125877977950994616,1445657962379240532,4860303716865020316,4625164262922545084,1157707683034366498,2338572655838830145,2177455365180891136,36029210683269168,14829445253618197376,3532]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_2 : List (List Nat) := [[w16,w0,w1,w2,w3,w9],[w0,w62,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w63],[w64,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_2 : LevelN true s26_T 7 s26_d_7_2 := levelStep_fast (nl := 16) (nx := s26_x_6) (decHints s26_P 219 [5864021096059232544,3594049599730442577,3472557891755508014,3331734705917661230,148280957599867692,435163625565323776,2161929994107225349,1184641004617570970,1157707747711516928,76580023089238273,9430819141936222232,10055142898404524382,16150436378857005323,6988636656571310114,721981120540856400,10019271784825228206,2955]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_3 : List (List Nat) := [[w65,w0,w1,w2,w3,w9],[w0,w1,w51,w2,w3,w9],[w52,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_3 : LevelN true s26_T 7 s26_d_7_3 := levelStep_fast (nl := 16) (nx := s26_x_6) (decHints s26_P 195 [1734751438778786080,1225262076962084118,72340173090783504,8684943944464797697,12834029375228784823,16981696636473449280,9256897293595745051,3328570039268855985,12932798382617631532,13322608350776223536,12978574470207468336,806321910880279880,3690254956239742643,13024327344140298378,7718660381290312134,3509117243842317131,323922651950]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7 : List (List Nat) := ((s26_d_7_0 ++ s26_d_7_1) ++ (s26_d_7_2 ++ s26_d_7_3))
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append (LevelN_append s26_l_7_0 s26_l_7_1) (LevelN_append s26_l_7_2 s26_l_7_3))
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 15 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 15) (nx := s26_x_7) (decHints s26_P 42 [2865739353401601458,7548932104377806518,14074701887883036245,23175826751]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 6291624682010466128
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[4,6,8,9,10],[0,2,5,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [16,64,256,512,1024]
def s27_QM : List Nat := [1,4,32,2048]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 5 4 16 69905 1048575 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 364797136179561744
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[4,8,10],[0,2,5,6,9,11,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,256,1024]
def s28_QM : List Nat := [1,4,32,64,512,2048,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 3 8 256 65793 16777215 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2016]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 6292187640553953106
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,16,64,256,512,1024]
def s29_QM : List Nat := [1,4,8,32,2048,8192]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 6 6 64 1090785345 68719476735 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1504]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 6145005837204550208
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3689292520605548544,3,[3,0,2],true) := mkSlice (w := 16) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (3689348814741910323,7,[2,0,4,3],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,4,1,3],false) := mkSlice (w := 4) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (71776119077928960,3,[1,0,2],true) := mkSlice (w := 16) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (18374966859414961920,5,[0,1,4,2],false) := mkSlice (w := 8) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (23925738098196565,3,[2,1,4],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(723401728380766730,4,[1,3,4],false),(3689292520605548544,3,[3,0,2],true),(280375465148160,3,[1,0,2],false),(264913582878960,3,[0,1,3],false),(281470681808895,5,[0,1,2,3],false),(3689348814741910323,7,[2,0,4,3],false),(71777214294589695,5,[0,2,1,4],false),(1080880403494997760,4,[1,0,4],false),(3674993371882992384,4,[0,4,2],false),(17361641481138401520,4,[0,4,1,3],false),(12297829382473034410,5,[1,2,4,3],false),(2459565876494606882,4,[2,4,3],false),(71776119077928960,3,[1,0,2],true),(18374966859414961920,5,[0,1,4,2],false),(6148914691236517205,4,[1,3,2,4],false),(23925738098196565,3,[2,1,4],false)]
set_option maxRecDepth 16384 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,2,3),(1,4,0)]),(5,[]),(6,[(1,0,2),(0,2,3)]),(7,[]),(8,[]),(9,[(1,0,2)]),(10,[]),(11,[]),(12,[]),(8,[(3,0,1)]),(6,[(1,0,1),(3,0,2)]),(6,[(2,1,2),(1,4,0)]),(13,[]),(14,[]),(6,[]),(6,[(3,2,3)]),(15,[]),(16,[]),(6,[(0,1,3),(1,4,0)]),(7,[(3,1,3)]),(6,[(0,1,2),(1,4,0)]),(6,[(1,0,2),(0,1,2)]),(6,[(3,0,2),(2,1,2)]),(6,[(1,0,3),(0,4,1)]),(6,[(1,0,2),(1,0,3)]),(6,[(1,0,2),(0,4,1)]),(6,[(3,0,2),(3,4,1)]),(6,[(0,2,3),(3,4,1)]),(6,[(0,2,3)]),(6,[(0,2,3),(1,4,0)]),(6,[(1,2,3),(0,4,1)]),(6,[(3,2,3),(3,4,1)]),(6,[(3,2,3),(1,4,0)]),(6,[(2,2,3),(3,4,1)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(6,[(2,1,2)]),(6,[(0,1,2)]),(6,[(3,1,2)]),(6,[(1,0,3)]),(6,[(1,0,2)]),(6,[(3,0,2)]),(6,[(1,2,3)]),(6,[(2,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,9,12,13,14,16,17,18,22,24,26,28],[0,1,2,4,5,7,8,10,11,15,19,20,21,23,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,512,4096,8192,16384,65536,131072,262144,4194304,16777216,67108864,268435456]
def s30_QM : List Nat := [1,2,4,16,32,128,256,1024,2048,32768,524288,1048576,2097152,8388608,33554432,134217728,536870912]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 51 51 131071 12 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[12,1,18,0,8,6,9,19,2,21,11,22,13,4,17,44],[10,45,3,16,20,50,47,43,48,33,15,52,24,58,34,39],[41,54,57,38,5,51,53,27,59,62,40,46,49,7,23,25],[26,55,56,60,61,63,42,68,30,31,32,36,64,65,66,67],[74,75,76,78,82,83,85,14,28,29,35,37,69,70,71,72],[73,77,79,80,81,84,86,87,88,89,90,91,92,93]]
def s30_d_5 : List (List Nat) := [[w66,w67,w0,w2,w3,w9],[w66,w68,w0,w1,w5,w3],[w0,w69,w1,w2,w3,w9],[w70,w68,w0,w1,w71,w3],[w72,w0,w1,w71,w3,w9],[w0,w1,w2,w3,w73,w9],[w74,w0,w1,w2,w3,w75],[w0,w2,w3,w76,w75],[w77,w0,w1,w2,w3,w75],[w0,w2,w3,w76,w78,w9],[w79,w0,w2,w3,w76,w9],[w80,w0,w1,w3,w81,w9],[w0,w1,w82,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 23 [6467934014469058867,29936838566970069]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 13 = s30_d_5.length := rfl
def s30_d_6_0 : List (List Nat) := [[w67,w0,w2,w3,w9],[w0,w1,w5,w3,w49,w9],[w68,w0,w1,w5,w3,w9],[w0,w1,w2,w18,w9],[w83,w0,w1,w2,w9],[w84,w0,w1,w2,w3,w9],[w66,w0,w1,w2,w5,w3,w9],[w85,w0,w1,w2,w3,w9],[w0,w1,w2,w86,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 13) (nx := s30_x_5) (decHints s30_P 207 [1953202409138164192,13460150065240334379,4709469668209201970,1597426752896123153,16385937238316265889,3135315865654468113,12989537204620353548,2181115789157053362,2171264032079749600,16247680253720140256,1264130747198878465,16225211719696523843,4668765754492205697,1450801957556482450,8168299581845605249,1445959019704761722,24951230572796442]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w0,w1,w86,w3,w9],[w0,w1,w2,w3,w9,w87],[w68,w42,w0,w1,w2,w3,w9],[w88,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w89],[w0,w90,w2,w3,w9],[w0,w1,w2,w3,w9,w91],[w0,w1,w2,w92,w3,w9],[w93,w0,w1,w2,w3,w75],[w70,w0,w1,w2,w71,w3,w9],[w70,w0,w1,w71,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 13) (nx := s30_x_5) (decHints s30_P 246 [1808498801868609817,6576455934817974875,13414834693793864507,8684206857101894818,4918495960490457208,9736221391019197884,802168628690630411,9766198745721545233,2450523493962573447,4734481542913327536,2181397101604969284,4697589867494015968,8188409511493648964,4766023479135718778,1241677610930733872,10471176678356888320,3537745292630083633,1204854844981743801,108]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w0,w1,w2,w71,w3,w9],[w0,w1,w71,w3,w9],[w70,w0,w1,w94,w3,w9],[w70,w0,w1,w2,w3,w49,w9],[w70,w0,w1,w2,w3,w75],[w70,w68,w0,w1,w2,w3],[w95,w0,w1,w2,w3,w9],[w0,w1,w3,w49,w9,w75],[w96,w0,w1,w2,w3,w9],[w97,w0,w1,w2,w3,w9,w75],[w97,w0,w1,w2,w3,w9],[w0,w1,w2,w98,w3,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 13) (nx := s30_x_5) (decHints s30_P 292 [16769055470352675553,3756646515147938064,10489325061521117952,13297875206445629841,12110644328395606192,12797146092171999243,1204731699679422104,9477848761047880609,1733894871677384753,4381089091514612616,13911988692400157036,1448249902884793548,10537888050367901745,7184949202681662241,7370781132095471119,9768317707828413797,2767495107534144376,1403396238872150802,1806384368432849969,14208120940848209297,6149211550749910354,140886]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w66,w0,w1,w2,w3,w75],[w99,w0,w1,w2,w3,w9],[w66,w68,w0,w1,w2,w3],[w74,w0,w1,w2,w3,w9],[w0,w2,w3,w76,w9],[w0,w1,w2,w3,w81,w9],[w0,w1,w3,w81,w9],[w100,w0,w1,w2,w3,w9],[w77,w0,w1,w2,w3,w9],[w0,w1,w2,w101,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 13) (nx := s30_x_5) (decHints s30_P 268 [3684566077489581512,15498401618036426344,3756638781807605662,2041832593948545792,874372694267427707,4871267106605505638,8957612741724480512,10163250286206038197,11253259747683835147,3336802583802828075,6958227082818438213,2185341192608442026,4326617885552292916,4342629333167288804,6189105133144753220,2321152033340989982,2990995320865046530,304454189926794251,15870702233504063552,5044585354414877307,55127032752686]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w102,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 13) (nx := s30_x_5) (decHints s30_P 30 [3921182354454398754,5920202454321865219,35877]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ (s30_d_6_3 ++ s30_d_6_4)))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 (LevelN_append s30_l_6_3 s30_l_6_4)))
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 43 = s30_d_6.length := rfl
def s30_d_7_0 : List (List Nat) := [[w0,w1,w2,w5,w3,w9],[w14,w0,w1,w2,w3,w9],[w42,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 43) (nx := s30_x_6) (decHints s30_P 218 [14066395500142014944,342396718868869940,5488564461873068972,13573339941826669563,360295469706298368,1383563611355512064,1230629503697162519,72357949977465106,3463285774675542835,18170894247606487838,2460666756400884507,15979971145026094196,5319951826675831880,4527516427261252,1276138313979273760,1568294671069895716,162779128365584673]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w0,w1,w2,w3,w43,w9],[w44,w0,w1,w2,w3,w9],[w28,w0,w1,w2,w3,w9],[w93,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 43) (nx := s30_x_6) (decHints s30_P 233 [122408758786664416,8888728367655223303,144925541030625761,2603644277603238370,3540500221574429991,10418270838374670336,1193614558835511312,8888906491259396454,2162258203983811089,218268314390081543,13774682746716161,4747108479351763024,16220623607951532466,3335888302842724933,5932457960223494935,72344224233686098,5425447791184840969,2077585157561771185,997]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w0,w1,w2,w3,w9,w60],[w70,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w49,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 43) (nx := s30_x_6) (decHints s30_P 228 [9345453141109267424,31555262624373563,1166432511225606256,6128466856782092421,2247710504937617739,2239073249845518833,1138171177112373,16164836371792464137,832247498235752785,17874981882238109131,8205647273733869920,216173894627755696,71499798112371200,942855295688631989,7057723435420533553,2175609093077672449,6560943259787514594,17524125329285405453,2819009434840458112,2]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w30,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w75],[w68,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 43) (nx := s30_x_6) (decHints s30_P 214 [8377931657872736580,1203943543975043875,1202754747759472907,12948889840897901027,13481565222882915122,1117399931971903025,3464053171494067990,6610077794119662515,13293143578415303608,1104845731866407739,2759059793969739881,6294377857931367219,5931896376059581915,3727910794186928948,16363564613068267203,6752406285709962673,6561496524794422101]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_4 : List (List Nat) := [[w0,w1,w2,w98,w3,w9],[w0,w1,w2,w3,w9,w103],[w66,w0,w1,w2,w3,w9],[w104,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_4 : LevelN true s30_T 7 s30_d_7_4 := levelStep_fast (nl := 43) (nx := s30_x_6) (decHints s30_P 258 [4927134491040541451,7054117113810777092,8413274870255119339,3755531785663169652,2613271085515592180,3324857558263354690,2190352308577117253,2459017207364473314,8238693754914086496,3627197729984377378,4910153007324344866,4920662478237729796,2469172456136328007,6062485063539485106,4799469864399294648,11599113346466159444,2315453969810001750,3635005967732715296,16581879181775872610,12334833721305013793,1475690182353381]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := ((s30_d_7_0 ++ s30_d_7_1) ++ (s30_d_7_2 ++ (s30_d_7_3 ++ s30_d_7_4)))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) (LevelN_append s30_l_7_2 (LevelN_append s30_l_7_3 s30_l_7_4)))
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 18 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 18) (nx := s30_x_7) (decHints s30_P 28 [15480784807724331495,4166883506573723591,17514253695581869036,52544]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 1518862150327866644
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s31_B s10_B s10_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,4,8,10,12],[0,3,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,16,256,1024,4096]
def s31_QM : List Nat := [1,8,32,64,512,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 5 6 64 17043521 1073741823 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2016]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 287760884753650944
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,16,20),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s32_B s11_B s11_L (by decide +kernel)
def s32_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[8,14,17,18,19,20,21,25],[0,2,3,5,9,15,16,27,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [256,16384,131072,262144,524288,1048576,2097152,33554432]
def s32_QM : List Nat := [1,4,8,32,512,32768,65536,134217728,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 8 9 512 9241421688590303745 (ofL [1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [131040]) s32_cfg (LevelN_nil true s32_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 374735553065866240
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,7,[1,2,4,3],false) := mkSlice (w := 0) s33_B s11_B s11_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,7,[1,2,4,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[10,12,14,17,20,24,26],[1,2,4,8,11,13,19,22,25,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [1024,4096,16384,131072,1048576,16777216,67108864]
def s33_QM : List Nat := [2,4,16,256,2048,8192,524288,4194304,33554432,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 2047 7 11 2048 (ofL [36046397799139329,64]) (ofL [1152921504606846975,131071]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 9186357512620507004
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s10_B s10_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s34_QM : List Nat := [1,2,128,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 10 4 16 73300775185 1099511627775 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1504]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 17583447147272270852
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s35_B s0_B s0_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[2,10,12,14],[0,3,6,8,9])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,1024,4096,16384]
def s35_QM : List Nat := [1,8,64,256,512]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 4 5 32 33825 1048575 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 8607636129915893620
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,16,32,256,512]
def s36_QM : List Nat := [1,2,8,128]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 15 5 4 16 69905 1048575 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 1248641688676864256
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,16,20),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (18446462603027742720,5,[0,1,3,2],false) := mkSlice (w := 16) s37_B s31_B s31_L (by decide +kernel)
def s37_Z : List SliceD := [(18446462603027742720,5,[0,1,3,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[8,12,18,20],[0,2,4,9,10,14,16,19,21,26])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [256,4096,262144,1048576]
def s37_QM : List Nat := [1,4,16,512,1024,16384,65536,524288,2097152,67108864]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 1023 4 10 1024 1074791425 1099511627775 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_5 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [3552]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 1388885771221880896
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (71776119077928960,4,[2,0,1],false) := mkSlice (w := 16) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (5787213827046133840,4,[4,1,3],false) := mkSlice (w := 4) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (18446462603027742720,6,[2,0,1,3],false) := mkSlice (w := 16) s38_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (4919131752989213764,3,[3,4,2],false) := mkSlice (w := 2) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (6124988953138320640,3,[1,4,2],false) := mkSlice (w := 8) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (1085086035472220160,4,[1,0,3],false) := mkSlice (w := 16) s38_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s38_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (3689292520605548544,3,[2,0,3],false) := mkSlice (w := 16) s38_B s3_B s3_L (by decide +kernel)
def s38_Z : List SliceD := [(71776119077928960,4,[2,0,1],false),(5787213827046133840,4,[4,1,3],false),(18446462603027742720,6,[2,0,1,3],false),(3674993371882992384,3,[0,2,4],false),(4919131752989213764,3,[3,4,2],false),(6124988953138320640,3,[1,4,2],false),(1085086035472220160,4,[1,0,3],false),(18374966859414961920,5,[0,1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(17361376567555522560,4,[0,1,3],false),(3689292520605548544,3,[2,0,3],false)]
set_option maxRecDepth 16384 in
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(4,[]),(5,[]),(6,[(1,1,2)]),(7,[(3,0,2)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(7,[(3,1,3)]),(8,[(3,0,2)]),(6,[(3,1,2)]),(7,[]),(0,[(3,0,1)]),(9,[(1,0,2)]),(9,[]),(6,[]),(10,[]),(8,[]),(2,[(1,1,2),(1,1,3)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(2,[(2,1,2)]),(8,[(3,1,3)]),(0,[(2,0,2)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[6,12,14,17,18,22,24,25,28],[0,1,2,4,7,8,9,10,13,15,16,19,20,21,23,26,27,29,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [64,4096,16384,131072,262144,4194304,16777216,33554432,268435456]
def s38_QM : List Nat := [1,2,4,16,128,256,512,1024,8192,32768,65536,524288,1048576,2097152,8388608,67108864,134217728,536870912,1073741824]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 27 27 524287 9 19 524288 (ofL [144115462954287105,18014432869285888,4294975488]) (ofL [1152921504606846975,1152921504606846975,2251799813685247]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[1,0,3,7,2,5,18,14,20,17,6,16,4,12,23,13],[22,9,10,19,33,11,30,29,35,38,8,32,34,36,37,27],[28,31,15,49,71,93,94,40,46,48,50,51,54,56,58,59],[65,73,120,25,129,130,39,43,44,47,52,53,60,61,66,72],[75,77,78,79,84,85,86,88,89,90,92,95,96,97,98,100],[101,102,103,105,106,107,110,111,113,116,119,122,124,126,127,128],[131,132,41,42,45,55,57,62,63,64,67,68,69,70,74,76],[80,81,83,87,99,104,109,112,114,115,117,118,121,123,125,134],[135,82,91,24,108,133,26,147,148,149,155,156,157,158,159,163],[164,165,170,181,21,136,137,138,139,140,141,142,143,144,145,146],[150,151,152,153,154,160,161,162,166,167,168,169,171,172,173,174],[175,176,177,178,179,180,182,183]]
def s38_d_4 : List (List Nat) := [[w105,w106,w1,w2,w9],[w28,w1,w107,w2,w9],[w28,w1,w108,w2,w43],[w109,w0,w2,w3,w9],[w0,w110,w1,w3,w9],[w0,w1,w111,w3,w9],[w0,w1,w112,w113,w9],[w56,w0,w1,w113,w9],[w65,w61,w0,w2,w113],[w114,w1,w112,w3,w9],[w0,w1,w112,w3,w115],[w114,w1,w2,w116,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [1]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 12 = s38_d_4.length := rfl
def s38_d_5_0 : List (List Nat) := [[w117,w0,w1,w2,w98,w3],[w118,w117,w0,w1,w2,w3],[w0,w1,w2,w3,w119,w9],[w28,w1,w4,w2,w43,w9],[w0,w106,w4,w2,w43,w9],[w0,w62,w4,w2,w43,w9],[w0,w1,w21,w2,w43,w9],[w0,w1,w120,w2,w43,w9],[w28,w0,w62,w4,w2,w9],[w28,w0,w1,w120,w2,w9],[w56,w0,w1,w4,w3,w9],[w61,w0,w1,w120,w2,w3],[w121,w0,w4,w2,w3,w9],[w0,w1,w120,w2,w98,w3],[w122,w0,w1,w2,w3,w9],[w0,w1,w123,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_0 : LevelN true s38_T 5 s38_d_5_0 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 14 [151785522927313920]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_1 : List (List Nat) := [[w0,w1,w4,w2,w3,w124],[w1,w4,w2,w3,w116,w9],[w125,w0,w1,w2,w3,w9],[w126,w0,w1,w127,w3,w9],[w0,w1,w2,w3,w128,w9],[w11,w1,w2,w3,w116,w9],[w6,w28,w61,w1,w2,w9],[w6,w56,w0,w1,w3,w9],[w0,w17,w129,w2,w3,w9],[w0,w130,w129,w2,w3,w9],[w131,w0,w17,w1,w2,w3],[w132,w17,w1,w2,w43,w9],[w105,w1,w2,w43,w9],[w132,w106,w1,w2,w43,w9],[w0,w1,w133,w2,w3,w9],[w132,w1,w21,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_1 : LevelN true s38_T 5 s38_d_5_1 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 28 [5476396183537583121,301267608076298]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_2 : List (List Nat) := [[w0,w1,w108,w5,w3],[w134,w0,w1,w2,w3,w9],[w114,w1,w2,w5,w3,w9],[w0,w1,w2,w135,w3,w9],[w0,w1,w2,w136,w3,w9],[w0,w1,w137,w2,w3,w9],[w7,w17,w1,w2,w43,w9],[w8,w7,w1,w2,w43,w9],[w7,w106,w1,w2,w43,w9],[w138,w7,w1,w2,w43,w9],[w7,w1,w21,w2,w3,w9],[w7,w139,w1,w2,w3,w9],[w16,w28,w1,w2,w43,w9],[w56,w0,w1,w3,w43,w9],[w61,w0,w1,w2,w3,w140],[w0,w1,w107,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_2 : LevelN true s38_T 5 s38_d_5_2 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 29 [286875984038417715,3781734832095232257,92]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_3 : List (List Nat) := [[w0,w1,w108,w2,w3,w43],[w138,w0,w1,w2,w98,w9],[w61,w56,w0,w1,w43,w9],[w56,w0,w1,w43,w9],[w61,w0,w1,w2,w140,w43],[w0,w1,w107,w2,w43,w9],[w0,w1,w108,w2,w43],[w141,w0,w1,w2,w43,w9],[w138,w0,w1,w2,w140,w9],[w0,w1,w142,w2,w43,w9],[w1,w142,w2,w43,w9],[w143,w0,w1,w43,w9],[w0,w144,w1,w2,w43,w9],[w28,w145,w1,w2,w3,w9],[w28,w0,w1,w108,w2,w3],[w28,w0,w1,w2,w124]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_3 : LevelN true s38_T 5 s38_d_5_3 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 53 [246290617557200051,14651110445203337595,1953173774708878131,3588000359512138530]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_4 : List (List Nat) := [[w28,w146,w0,w1,w2],[w28,w61,w56,w0,w1,w9],[w28,w56,w0,w1,w9],[w28,w145,w1,w2,w9],[w28,w0,w1,w108,w2],[w28,w0,w1,w142,w2,w9],[w143,w28,w0,w1,w9],[w147,w0,w54,w2,w3,w9],[w147,w0,w1,w112,w3,w9],[w147,w56,w0,w1,w3,w9],[w0,w1,w54,w112,w3,w9],[w56,w0,w1,w54,w3,w9],[w148,w55,w0,w2,w3,w9],[w148,w0,w1,w112,w3,w9],[w148,w56,w0,w1,w3,w9],[w55,w0,w1,w112,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_4 : LevelN true s38_T 5 s38_d_5_4 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 38 [513410817161040177,5414651342894093488,1949138400782791243,8166252]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_5 : List (List Nat) := [[w55,w56,w0,w1,w3,w9],[w61,w0,w1,w2,w113,w9],[w65,w61,w55,w0,w2,w3],[w0,w1,w112,w3,w149,w9],[w150,w0,w1,w112,w3,w9],[w65,w61,w0,w1,w112,w3],[w0,w1,w112,w3,w46,w9],[w48,w0,w1,w112,w3,w9],[w56,w0,w1,w3,w149,w9],[w150,w56,w0,w1,w3,w9],[w65,w61,w56,w0,w1,w3],[w56,w0,w1,w3,w46,w9],[w48,w56,w0,w1,w3,w9],[w151,w0,w1,w2,w3,w9],[w152,w0,w1,w2,w3,w9],[w114,w61,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_5 : LevelN true s38_T 5 s38_d_5_5 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 24 [7772046451402631964,2522152388654792827,336580]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_6 : List (List Nat) := [[w153,w0,w1,w2,w3,w9],[w154,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w115],[w48,w65,w61,w0,w2,w3],[w114,w0,w62,w2,w3,w9],[w114,w0,w1,w2,w98,w9],[w68,w0,w62,w2,w3,w46],[w68,w0,w1,w2,w98,w46],[w68,w0,w1,w2,w3,w155],[w0,w1,w2,w116,w46,w9],[w0,w1,w2,w3,w156,w9],[w65,w0,w157,w2,w3,w9],[w68,w0,w1,w2,w3,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_6 : LevelN true s38_T 5 s38_d_5_6 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 14 [12839396623249325104,58]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5 : List (List Nat) := ((s38_d_5_0 ++ (s38_d_5_1 ++ s38_d_5_2)) ++ ((s38_d_5_3 ++ s38_d_5_4) ++ (s38_d_5_5 ++ s38_d_5_6)))
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := (LevelN_append (LevelN_append s38_l_5_0 (LevelN_append s38_l_5_1 s38_l_5_2)) (LevelN_append (LevelN_append s38_l_5_3 s38_l_5_4) (LevelN_append s38_l_5_5 s38_l_5_6)))
def s38_x_5 := toC16 s38_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_5 : 109 = s38_d_5.length := by decide +kernel
def s38_d_6_0 : List (List Nat) := [[w0,w1,w12,w3,w9],[w158,w0,w1,w3,w9],[w0,w1,w2,w159,w9],[w160,w0,w1,w2,w9],[w117,w0,w1,w2,w3,w9],[w117,w0,w1,w2,w3],[w10,w0,w1,w2,w98,w3,w9],[w0,w1,w4,w2,w3,w43,w9],[w0,w1,w4,w2,w43,w9],[w28,w0,w1,w4,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_0 : LevelN true s38_T 6 s38_d_6_0 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 156 [2980825660611653600,3914528447577063947,370753284536459299,1576486437982250846,2612655408330956830,16164072713724498400,16151405927479321793,135674228865377729,13496234137122597150,2314850286332682584,889112246297014272,11912322010578624005,100692357409]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_1 : List (List Nat) := [[w28,w0,w1,w4,w2,w9],[w61,w0,w1,w4,w2,w3,w9],[w0,w62,w4,w2,w3,w9],[w65,w0,w4,w2,w3,w9],[w0,w1,w161,w4,w2,w3,w9],[w0,w1,w22,w4,w2,w3,w9],[w162,w0,w1,w4,w2,w3,w9],[w0,w1,w120,w4,w2,w3,w9],[w0,w1,w120,w2,w3,w9],[w148,w0,w1,w2,w3,w9],[w0,w1,w4,w26,w2,w3,w9],[w163,w0,w1,w4,w2,w3,w9],[w0,w1,w4,w51,w2,w3,w9],[w0,w1,w4,w2,w98,w3,w9],[w104,w0,w1,w4,w2,w3,w9],[w0,w1,w4,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_1 : LevelN true s38_T 6 s38_d_6_1 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 200 [361695388410466491,2906248015717456670,874261615711355988,2464407429355133147,289426667621522244,311974008490711120,4995706419376628526,5782708463838806600,13957136080266526773,2405854588270695868,3563179740063184146,4061355951024060496,13939083902935969973,16149943448425861708,379528402029118851]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_2 : List (List Nat) := [[w0,w1,w2,w164,w9],[w0,w1,w165,w2,w9],[w0,w1,w127,w2,w3,w9],[w11,w0,w1,w2,w98,w3,w9],[w0,w166,w1,w2,w3,w9],[w6,w0,w1,w2,w43,w9],[w6,w28,w0,w1,w2,w3,w9],[w6,w28,w0,w1,w2,w9],[w6,w61,w0,w1,w2,w3,w9],[w65,w6,w0,w2,w3,w9],[w6,w0,w1,w26,w2,w3,w9],[w6,w0,w1,w51,w2,w3,w9],[w6,w0,w1,w2,w98,w3,w9],[w0,w1,w129,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_2 : LevelN true s38_T 6 s38_d_6_2 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 209 [6774862094582946528,2162027992407090983,289356335669970401,1589140512291705886,1063255295488033058,2391414718925263956,365106173185286674,1235979859046575618,13033506884865380727,10105520123050873106,18159170403495652096,13056873349698114956,5991215018896794666,14992448074235847986,6999176426053589584,394564]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_3 : List (List Nat) := [[w0,w129,w2,w3,w9],[w167,w0,w2,w3,w9],[w0,w1,w2,w168,w9],[w169,w0,w1,w2,w9],[w131,w0,w1,w2,w3],[w132,w1,w2,w3,w43,w9],[w132,w1,w2,w43,w9],[w132,w0,w17,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_3 : LevelN true s38_T 6 s38_d_6_3 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 133 [16164323249345294304,5995102947509493861,6773886639017054176,1230102229593305826,6778445333990006288,262165551127945696,6439127982473982,3810144592184606992,3278068778134659840,17374377420393428389,274736143529742514,29]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_4 : List (List Nat) := [[w16,w0,w1,w5,w3,w9],[w67,w0,w1,w2,w3,w9],[w0,w17,w1,w2,w5,w3,w9],[w0,w1,w2,w5,w3,w46,w9],[w48,w0,w1,w2,w5,w3,w9],[w8,w0,w1,w2,w5,w3,w9],[w0,w1,w170,w2,w3,w9],[w0,w1,w2,w171,w9],[w0,w1,w2,w172,w9],[w14,w0,w17,w1,w2,w3,w9],[w7,w1,w2,w3,w43,w9],[w7,w1,w2,w43,w9],[w7,w0,w17,w1,w2,w3,w9],[w7,w0,w1,w2,w3,w46,w9],[w48,w7,w0,w1,w2,w3,w9],[w8,w7,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_4 : LevelN true s38_T 6 s38_d_6_4 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 182 [152564755978015200,667747851628982358,2373415630920505662,131431232138513455,5265307327176368161,3687926789350395988,16213264185918184965,1301789813801819652,3463549661439135744,877423432039261,17558973500467904515,16154445055958711282,89811413093179442,3472279689324867677,860927254659579]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_5 : List (List Nat) := [[w0,w1,w173,w2,w3,w9],[w28,w0,w1,w2,w9],[w28,w0,w1,w2,w43,w9],[w28,w1,w2,w43,w9],[w61,w0,w1,w2,w3,w43,w9],[w16,w0,w1,w2,w3,w43,w9],[w0,w17,w1,w2,w43,w9],[w8,w0,w1,w2,w43,w9],[w138,w0,w1,w2,w3,w9],[w65,w0,w1,w2,w3,w43,w9],[w0,w1,w26,w2,w43,w9],[w0,w1,w51,w2,w3,w43,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_5 : LevelN true s38_T 6 s38_d_6_5 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 218 [16221404973715494112,2167885765127771202,2166249090620199392,6301294409073953712,9536068972843488,423622069542052508,1471854729639367695,11255919419021472050,1158006839599761841,81347510087324179,1306346323433300273,583841515311361,4895943112366769426,13090646399900525074,1319854857780199706,3607718721321238785,733745]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_6 : List (List Nat) := [[w0,w1,w2,w98,w43,w9],[w0,w1,w2,w3,w140,w9],[w61,w0,w1,w2,w43,w9],[w0,w25,w1,w2,w43,w9],[w16,w0,w1,w2,w43,w9],[w0,w106,w1,w2,w43,w9],[w138,w0,w1,w2,w43,w9],[w0,w62,w1,w2,w43,w9],[w65,w0,w1,w2,w43,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_6 : LevelN true s38_T 6 s38_d_6_6 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 260 [4897403262665470259,3765316153983046401,5931829416408727923,4643571516381016338,1093814324147856353,77089213204860678,5621539134458016001,863332218187778,3698567050706158051,11241862107025839025,2792523896273960963,2463472441318387501,2310911925898506514,4562799606825680946,1092420887823704656,158155071643845130,2464378490578743808,1226474580944298258,3698900619053314051,5087076625496849]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_7 : List (List Nat) := [[w0,w1,w174,w2,w43,w9],[w0,w1,w51,w2,w43,w9],[w0,w1,w2,w140,w43,w9],[w0,w1,w175,w2,w3,w9],[w0,w1,w2,w43,w9],[w0,w1,w2,w3,w176,w9],[w0,w1,w90,w2,w3,w9],[w28,w0,w25,w1,w2,w3,w9],[w16,w28,w0,w1,w2,w3,w9],[w28,w0,w1,w2,w46,w9],[w48,w28,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_7 : LevelN true s38_T 6 s38_d_6_7 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 245 [3626365484478436064,3459609149522838275,2526856198283976755,16229569187138240691,2482599752554836913,1306626062862713603,16164019731005767713,76981229724967441,1360152032440410129,1171288915070490369,1243345417653015122,1248589285524066561,16232117739346657329,13902957371355967905,1302131610775287568,1184529294572323095,1490699246383404830,17912366]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_8 : List (List Nat) := [[w163,w28,w0,w1,w2,w9],[w28,w0,w1,w90,w2,w9],[w28,w177,w0,w1,w2,w9],[w28,w31,w0,w1,w2,w9],[w28,w61,w0,w1,w2,w9],[w28,w0,w25,w1,w2,w9],[w16,w28,w0,w1,w2,w9],[w28,w0,w62,w1,w2,w9],[w65,w28,w0,w1,w2,w9],[w28,w0,w1,w51,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_8 : LevelN true s38_T 6 s38_d_6_8 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 235 [17398778837209309200,1519153525354922464,1513292067370370385,12758831889407677742,1157727169788817410,3122449324531843376,1174894176367850721,13902879094306319134,2311787037802103050,12759454568583731728,360668490110402564,17633018699278704828,12705973964107717633,13669181410114408980,2254943317474324754,16220581646010855762,12760187583956276481,1161389207467675923,16213263409325793310,1]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_9 : List (List Nat) := [[w0,w1,w178,w2,w3,w9],[w0,w1,w2,w179,w9],[w180,w0,w1,w2,w9],[w147,w61,w0,w1,w2,w3,w9],[w61,w0,w1,w54,w2,w3,w9],[w0,w1,w54,w2,w3,w9],[w148,w61,w0,w1,w2,w3,w9],[w61,w55,w0,w1,w2,w3,w9],[w61,w0,w1,w112,w3,w9],[w0,w1,w112,w3,w9],[w61,w56,w0,w1,w3,w9],[w56,w0,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_9 : LevelN true s38_T 6 s38_d_6_9 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 221 [2386350742798861312,1225280012731833106,77370687914648288,2167885971286204695,2530836098123174368,2256851327109953855,9579689946513736790,10025087542184050741,2702716401800833888,17312282244581291807,2279935352354376627,16176017245917175913,8938235739029635252,16181627771851898143,17590834744777182103,16284523034129735521,3526589054129995883,7161676698611873328,1134973103420475059,13115338388313011215,3942395040195609846,1715]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_10 : List (List Nat) := [[w61,w0,w1,w2,w3,w149,w9],[w150,w61,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w46,w9],[w48,w61,w0,w1,w2,w3,w9],[w65,w61,w0,w1,w2,w3],[w0,w1,w32,w2,w3,w9],[w0,w145,w1,w2,w3,w9],[w0,w1,w108,w2,w3],[w0,w1,w21,w2,w3,w9],[w114,w0,w1,w2,w3,w9],[w0,w62,w2,w3,w46,w9],[w65,w0,w2,w3,w46,w9],[w0,w1,w51,w2,w3,w46,w9],[w68,w0,w1,w2,w3,w46,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_10 : LevelN true s38_T 6 s38_d_6_10 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 281 [17786404951441013535,15136686110705328065,2472235414997758503,2521769311531385135,2612092458225500165,6220983187757249525,7317789751685109093,373909021186399750,4977077226006384446,5556094159008694372,2292602019993572917,6401177690010104672,1959544358304953907,2513460565427163426,16213410639420411936,1526723576779117633,5913038656231253793,17668456211891431207,1234287715200083778,5855824251555361057,3825052867460612369,219324206118147347,19474193529516080]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_11 : List (List Nat) := [[w0,w1,w2,w98,w46,w9],[w0,w1,w2,w3,w155,w9],[w0,w157,w1,w2,w3,w9],[w0,w1,w2,w3,w115,w9],[w48,w65,w0,w2,w3,w9],[w48,w0,w1,w51,w2,w3,w9],[w48,w68,w0,w1,w2,w3,w9],[w0,w139,w1,w2,w3,w9],[w0,w1,w142,w2,w3,w9],[w0,w1,w181,w3,w9],[w143,w0,w1,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_11 : LevelN true s38_T 6 s38_d_6_11 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 251 [3687905010210248239,742814062359288529,17366728234834859389,8246620959915906130,1883192045218038178,104796125884531873,4702065002101797003,1230630953232302866,1459539265843040530,225376944023843105,4562745763021406259,2391414709796540946,17429512341648695553,313944731675587216,4925550551208514820,2356194083317330357,3906369315354009097,17476260356160893490,3702556705678226100,2419781217830]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_12 : List (List Nat) := [[w68,w0,w62,w1,w2,w3],[w0,w182,w1,w2,w3,w9],[w0,w1,w2,w38,w3,w9],[w0,w1,w2,w183,w3,w9],[w184,w0,w1,w2,w3,w9],[w0,w185,w1,w2,w3,w9],[w0,w1,w186,w2,w3,w9],[w0,w1,w2,w3,w124],[w40,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_12 : LevelN true s38_T 6 s38_d_6_12 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 227 [5035504059662161507,16541049849059351348,5846256157811017908,5931822419903775300,1230681032819282656,3473367347149951061,1157792345702542864,3481882974193209650,5160145627643936,6296039170893799441,1153240492719342850,3651524459954835457,7150274684752312955,3609128368782649267,1157809942213898513,121017650503758]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_13 : List (List Nat) := [[w187,w1,w2,w3,w9],[w0,w1,w188,w2,w3,w9],[w68,w0,w1,w2,w98,w3],[w0,w1,w2,w3,w116,w9],[w0,w1,w2,w3,w76,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_13 : LevelN true s38_T 6 s38_d_6_13 := levelStep_fast (nl := 109) (nx := s38_x_5) (decHints s38_P 107 [3450071795846157792,1288062547514174976,1230346301107946542,1232535840596495995,1418972450015949075,217071436678180686,5855856078984660913,1446784692754121985,5185]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_6 : List (List Nat) := (((s38_d_6_0 ++ (s38_d_6_1 ++ s38_d_6_2)) ++ ((s38_d_6_3 ++ s38_d_6_4) ++ (s38_d_6_5 ++ s38_d_6_6))) ++ ((s38_d_6_7 ++ (s38_d_6_8 ++ s38_d_6_9)) ++ ((s38_d_6_10 ++ s38_d_6_11) ++ (s38_d_6_12 ++ s38_d_6_13))))
set_option maxRecDepth 16384 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := (LevelN_append (LevelN_append (LevelN_append s38_l_6_0 (LevelN_append s38_l_6_1 s38_l_6_2)) (LevelN_append (LevelN_append s38_l_6_3 s38_l_6_4) (LevelN_append s38_l_6_5 s38_l_6_6))) (LevelN_append (LevelN_append s38_l_6_7 (LevelN_append s38_l_6_8 s38_l_6_9)) (LevelN_append (LevelN_append s38_l_6_10 s38_l_6_11) (LevelN_append s38_l_6_12 s38_l_6_13))))
def s38_x_6 := toC16 s38_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_6 : 157 = s38_d_6.length := by decide +kernel
def s38_d_7_0 : List (List Nat) := [[w10,w0,w1,w2,w3,w9],[w0,w1,w4,w2,w3,w9],[w11,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_0 : LevelN true s38_T 7 s38_d_7_0 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 158 [1178867800448467680,4908373499221686016,359733816537645120,183286070967948002,15788545007788818560,576476902907429568,18214111317005272350,14804765941889369714,15876414940764819799,6628179007404687597,8070853021466103131,289356283861925903,6509954352424028719,47375356878936152]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_1 : List (List Nat) := [[w6,w0,w1,w2,w3,w9],[w132,w0,w1,w2,w3,w9],[w0,w1,w2,w5,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_1 : LevelN true s38_T 7 s38_d_7_1 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 163 [1325498676986051973,12895285974347706994,5549510260995163392,2674577569202503951,17303061748924962862,17645148086567743714,1288033857619046192,2162360117097658112,15280641009877270596,3916534356503850502,864139394278613075,1108154060525536527,6775959258732134647,290764780518583817,38840012804]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_2 : List (List Nat) := [[w14,w0,w1,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w42,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_2 : LevelN true s38_T 7 s38_d_7_2 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 134 [5031914971067360,288238343615964407,6438556538373015812,2164555391539479819,74027924210450438,16190715606453191686,18235005588694294630,3702487083951273696,1261308564598751510,4688793605232464129,1288150508793499969,766]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_3 : List (List Nat) := [[w0,w1,w2,w3,w43,w9],[w0,w1,w2,w43,w9],[w44,w0,w1,w2,w3,w9],[w28,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_3 : LevelN true s38_T 7 s38_d_7_3 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 240 [1877719587068445120,1225280073221865488,2819850475082358815,2972137328218414871,8076959663080611601,1288048605764460550,4729896099363886879,1917810501513793,2234824165649206031,4573287748600893944,8125615363774460411,1674069396096602608,8638044826609123345,9083548260178595359,2455271110506250257,4472093125972922657,1157733040778055959,15000365644614866449,16213446956604792324,17371774720088797682,3343773522649346]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_4 : List (List Nat) := [[w28,w0,w1,w2,w9],[w93,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w9],[w0,w25,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_4 : LevelN true s38_T 7 s38_d_7_4 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 228 [1391349703947304108,76283842361700112,12510155627452895534,19210741835181841,8070756061189022960,16158991668879557711,11894816123806285847,17917000350968127041,7389949440649093045,17732631062794794480,293143472782643494,17392902173774375684,7125825127245684481,5705570160946910720,17726201394333048862,2243601994581475414,3458870274219253513,4846826554878202726,7148952200046215267,619438171762742]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_5 : List (List Nat) := [[w0,w1,w2,w45,w3,w9],[w29,w0,w1,w2,w3,w9],[w16,w0,w1,w2,w3,w9],[w0,w17,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_5 : LevelN true s38_T 7 s38_d_7_5 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 201 [10774158850010439648,504404260341960885,651627284255738113,281505060226686,12889873913907577860,8020913183308777760,7437520195845752374,535759255081727537,17374612485846336773,1748236538204321,217128478478718984,9723572188275422723,1108152960921243905,1231574047218828281,2891614512922104080,66983960]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_6 : List (List Nat) := [[w0,w1,w2,w3,w46,w9],[w48,w0,w1,w2,w3,w9],[w8,w0,w1,w2,w3,w9],[w0,w62,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_6 : LevelN true s38_T 7 s38_d_7_6 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 269 [2819747002105275730,1555702311178147057,3321160089524684017,7427035044957517042,8225245351373140482,1448592787331309335,1229613726709065508,1447669177530845042,1128168897936912244,3264847634549076509,10020933685854935080,1612026252437361759,76966982462566222,2689230899502997777,5625874521164960757,9232414289533424210,10845384613163994735,7083681526132449641,1227220478917537929,1613016700130783858,4693340417339618546,507993902]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_7 : List (List Nat) := [[w65,w0,w1,w2,w3,w9],[w0,w1,w26,w2,w3,w9],[w0,w1,w2,w3,w49,w9],[w163,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_7 : LevelN true s38_T 7 s38_d_7_7 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 240 [7297028067729863941,4690313791733630217,1610419700134335816,5705573846455809055,6884603005566015086,15014510127244149780,76581530622570254,1734870460964737310,1446849650913116209,16145404758089142289,17501128967316177175,1165886950042833479,16159269025217540097,3926900487323221873,1461162099032004647,1288065691538122548,1369153733401710706,1373615483199234338,1896964353]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_8 : List (List Nat) := [[w30,w0,w1,w2,w3,w9],[w0,w1,w51,w2,w3,w9],[w68,w0,w1,w2,w3,w9],[w0,w1,w2,w98,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_8 : LevelN true s38_T 7 s38_d_7_8 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 215 [1267745832178745825,1458620996680525809,1288115324345778452,12686128914983948462,7057527682843738256,10427576844205231391,6192835497823713547,4630007417089904193,472317089749930753,293015932081817088,3315462968644304388,1289285084542608881,11177450899083641088,13254394323520007676,10817154898172436737,3887135900918944105,7197140336724820241,94084240540380737]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_9 : List (List Nat) := [[w104,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_9 : LevelN true s38_T 7 s38_d_7_9 := levelStep_fast (nl := 157) (nx := s38_x_6) (decHints s38_P 65 [1256804948334678273,946901492890145137,2442095688715770410,8205873260860085801,776023617]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s38_d_7 : List (List Nat) := (((s38_d_7_0 ++ s38_d_7_1) ++ (s38_d_7_2 ++ (s38_d_7_3 ++ s38_d_7_4))) ++ ((s38_d_7_5 ++ s38_d_7_6) ++ (s38_d_7_7 ++ (s38_d_7_8 ++ s38_d_7_9))))
set_option maxRecDepth 16384 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := (LevelN_append (LevelN_append (LevelN_append s38_l_7_0 s38_l_7_1) (LevelN_append s38_l_7_2 (LevelN_append s38_l_7_3 s38_l_7_4))) (LevelN_append (LevelN_append s38_l_7_5 s38_l_7_6) (LevelN_append s38_l_7_7 (LevelN_append s38_l_7_8 s38_l_7_9))))
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 34 = s38_d_7.length := rfl
def s38_d_8 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_8 : LevelN true s38_T 8 s38_d_8 := levelStep_fast (nl := 34) (nx := s38_x_7) (decHints s38_P 42 [2061254915598801996,5129543616665758939,14906291549088088820,2089951514186467534,4921657333055150639,271]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 9 := lowSearch s38_B s38_l_8 (by decide +kernel)

def s39_T : Nat := 1239427832773563660
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s39_B s21_B s21_L (by decide +kernel)
def s39_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[2,3,8,14,16,21,28],[0,5,6,7,9,15,23,29,30])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,8,256,16384,65536,2097152,268435456]
def s39_QM : List Nat := [1,32,64,128,512,32768,8388608,536870912,1073741824]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [126944]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 18441941703271051332
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,4,[2,4,3,1],false) := mkSlice (w := 0) s40_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (93823560602965,3,[3,2,1],false) := mkSlice (w := 0) s40_B s0_B s0_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,4,[2,4,3,1],false),(67555025218437360,3,[0,4,1],false),(93823560602965,3,[3,2,1],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[],[2,6,12,14,15,17,18,19,23,24,26],[0,3,4,7,8,10,11,16])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [4,64,4096,16384,32768,131072,262144,524288,8388608,16777216,67108864]
def s40_QM : List Nat := [1,8,16,128,256,1024,2048,65536]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 3 3 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[1,0,2]]
def s40_d_5 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 7 [585109521]) s40_cfg (LevelN_nil true s40_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 6 := lowSearch s40_B s40_l_5 (by decide +kernel)

def s41_T : Nat := 1517736233240892688
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_Z : List SliceD := []
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := fun _ h => by cases h
def s41_C : List (Nat × List (Nat × Nat × Nat)) := []
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide)) (by decide +kernel)
def s41_PM : List Nat := [16,256,1024]
def s41_QM : List Nat := [1,4,32,64,512,16384]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 0 0 63 3 6 64 4161 262143 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := []
def s41_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_3 : LevelN true s41_T 3 s41_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 4 := lowSearch s41_B s41_l_3 (by decide +kernel)

def s42_T : Nat := 320889307545208608
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (2459565876494606882,4,[4,3,2],false) := mkSlice (w := 1) s42_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (361700864190383365,3,[4,1,3],false) := mkSlice (w := 0) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (1080880403494997760,3,[1,0,4],true) := mkSlice (w := 8) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (6148820867675914240,3,[3,2,1],false) := mkSlice (w := 16) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (18446462603027742720,5,[0,3,1,2],false) := mkSlice (w := 16) s42_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (12297829382473034410,5,[1,4,3,2],false) := mkSlice (w := 1) s42_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s42_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s42_B s4_B s4_L (by decide +kernel)
def s42_Z : List SliceD := [(2459565876494606882,4,[4,3,2],false),(361700864190383365,3,[4,1,3],false),(67555025218437360,3,[1,0,4],false),(1080880403494997760,3,[1,0,4],true),(187647121205930,4,[1,2,3],false),(6148820867675914240,3,[3,2,1],false),(4919131752989213764,3,[2,3,4],false),(1085102592571150095,5,[0,4,1,3],false),(18446462603027742720,5,[0,3,1,2],false),(71776119077928960,3,[0,1,2],false),(12297829382473034410,5,[1,4,3,2],false),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,5,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(8,[(3,0,2)]),(12,[]),(4,[(1,0,1)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(7,[(3,0,2)]),(0,[(2,0,2)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(12,[(3,0,2)]),(8,[(3,1,3)]),(12,[(1,1,3)]),(12,[(3,1,3)]),(7,[(3,1,3)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[5,8,9,10,18,20,21,22,26],[0,1,2,4,6,7,11,12,13,14,16,17,19,23,24,25,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [32,256,512,1024,262144,1048576,2097152,4194304,67108864]
def s42_QM : List Nat := [1,2,4,16,64,128,2048,4096,8192,16384,65536,131072,524288,8388608,16777216,33554432,134217728,268435456,536870912,1073741824]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 26 26 1048575 9 20 1048576 (ofL [1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0,7,4,10,8,1,3,13,2,11,6,5,9,26,23,36],[17,54,24,34,35,39,41,42,43,44,45,46,47,48,49,50],[22,53,55,56,58,64,27,28,29,30,31,32,33,37,38,21],[51,57,59,60,65,66,68,88,89,92,93,95,97,100,101,103],[16,40,52,61,62,63,67,69,70,74,81,83,85,90,91,96],[99,102,104,117,18,71,72,73,75,76,77,78,79,80,82,84],[86,87,94,98,25,106,107,113,114,115,116,121,122,123,125,126],[127,130,131,132,136,139,140,146,147,148,153,156,157,158,159,161],[162,164,168,169,174,175,176,177,178,187,198,199,200,207,216,12],[14,15,19,20,105,108,109,110,111,112,118,119,120,124,128,129],[133,134,135,137,138,141,142,143,144,145,149,150,151,152,154,155],[160,163,165,166,167,170,171,172,173,179,180,181,182,183,184,185],[186,188,189,190,191,192,193,194,195,196,197,201,202,203,204,205],[206,208,209,210,211,212,213,214,215,217,218,219,220,221,222,223],[224,225,226]]
def s42_d_5_0 : List (List Nat) := [[w189,w1,w2,w3,w9],[w189,w1,w12,w3,w9],[w44,w1,w12,w3,w9],[w0,w2,w45,w159,w9],[w0,w1,w2,w3,w49,w190],[w117,w0,w1,w2,w3,w49],[w30,w117,w0,w1,w2,w3],[w10,w1,w2,w3,w168,w9],[w10,w1,w2,w3,w191],[w10,w1,w2,w3,w89],[w30,w10,w0,w45,w3,w9],[w192,w0,w1,w2,w3,w9],[w122,w0,w1,w2,w3,w9],[w0,w1,w4,w2,w3,w193],[w0,w1,w194,w2,w3,w9],[w30,w11,w0,w45,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5_0 : LevelN true s42_T 5 s42_d_5_0 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 42 [23925572065318144,11580413951135252485,4786614898648354]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_d_5_1 : List (List Nat) := [[w6,w1,w2,w3,w168,w9],[w6,w1,w2,w3,w191],[w6,w1,w2,w3,w89],[w6,w0,w1,w2,w3,w193],[w0,w195,w2,w3,w9],[w196,w0,w1,w2,w3,w9],[w0,w197,w2,w3,w49,w9],[w163,w0,w197,w2,w3,w9],[w198,w0,w2,w3,w49,w9],[w163,w198,w0,w2,w3,w9],[w0,w1,w2,w3,w199,w9],[w61,w0,w2,w183,w3,w9],[w66,w163,w61,w0,w1,w2],[w61,w0,w1,w2,w101,w3],[w0,w1,w2,w98,w200,w9],[w0,w1,w2,w3,w201,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5_1 : LevelN true s42_T 5 s42_d_5_1 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 7 [37900882]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_d_5_2 : List (List Nat) := [[w0,w25,w1,w3,w81,w9],[w0,w202,w1,w2,w3,w9],[w189,w1,w2,w203,w3,w9],[w189,w1,w2,w3,w204,w9],[w189,w1,w2,w3,w205],[w206,w189,w1,w2,w3],[w104,w189,w1,w2,w3,w9],[w207,w208,w1,w2,w3,w9],[w0,w1,w26,w45,w9,w103],[w209,w30,w0,w1,w9],[w210,w1,w2,w3,w9],[w0,w1,w2,w211,w3,w9],[w0,w1,w2,w212,w3,w9],[w0,w1,w2,w3,w213,w9],[w214,w0,w1,w2,w3,w9],[w0,w1,w2,w215,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5_2 : LevelN true s42_T 5 s42_d_5_2 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 17 [6147618047958276696,1126]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_d_5_3 : List (List Nat) := [[w0,w1,w2,w3,w216,w9],[w0,w1,w217,w2,w3,w9],[w0,w1,w2,w3,w218,w9],[w219,w0,w1,w2,w3,w9],[w220,w1,w2,w3,w221],[w222,w220,w1,w2,w3],[w0,w1,w2,w223,w3,w9],[w39,w62,w1,w2,w3,w9],[w0,w1,w2,w224,w3,w9],[w0,w62,w2,w183,w3,w9],[w225,w0,w1,w2,w3,w9],[w184,w0,w62,w2,w3,w9],[w0,w1,w2,w3,w226,w9],[w0,w1,w2,w3,w227,w9],[w182,w1,w26,w2,w3,w9],[w182,w1,w2,w3,w49,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5_3 : LevelN true s42_T 5 s42_d_5_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 26 [1991067902658552082,649158195976148309]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_d_5_4 : List (List Nat) := [[w163,w182,w1,w2,w3,w9],[w30,w182,w1,w2,w3,w9],[w228,w1,w2,w3,w49,w9],[w30,w228,w1,w2,w3,w9],[w0,w1,w2,w229,w3,w9],[w65,w0,w1,w26,w2,w103],[w0,w230,w1,w2,w3,w9],[w163,w65,w0,w1,w2,w103],[w0,w2,w231,w183,w3,w9],[w232,w1,w2,w3,w9],[w163,w233,w0,w1,w9],[w104,w234,w0,w1,w2,w3],[w235,w1,w2,w3,w9],[w0,w1,w236,w2,w3,w103],[w237,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5_4 : LevelN true s42_T 5 s42_d_5_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 11 [1659602178937171]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_d_5 : List (List Nat) := ((s42_d_5_0 ++ s42_d_5_1) ++ (s42_d_5_2 ++ (s42_d_5_3 ++ s42_d_5_4)))
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := (LevelN_append (LevelN_append s42_l_5_0 s42_l_5_1) (LevelN_append s42_l_5_2 (LevelN_append s42_l_5_3 s42_l_5_4)))
def s42_x_5 := toC16 s42_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_n_5 : 79 = s42_d_5.length := by decide +kernel
def s42_d_6_0 : List (List Nat) := [[w0,w1,w2,w12,w3,w9],[w0,w1,w12,w3,w9],[w158,w0,w1,w3,w9],[w0,w1,w2,w3,w159,w9],[w0,w1,w2,w159,w9],[w160,w0,w1,w2,w9],[w0,w1,w2,w3,w190]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_0 : LevelN true s42_T 6 s42_d_6_0 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 137 [16163420167166222416,6365935209610817841,14258603326047528790,9275310241086828044,7345423631377110367,229127435124236470,7282039540727244035,16202826650331915787,7282128135868798552,16669921317565105675,4665694603045961217,25301835461]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_1 : List (List Nat) := [[w117,w0,w1,w2,w3],[w10,w132,w1,w2,w3,w9],[w44,w10,w1,w2,w3,w9],[w70,w10,w1,w2,w3,w9],[w10,w0,w2,w45,w3,w9],[w10,w0,w1,w2,w3,w49,w9],[w30,w10,w0,w1,w2,w3,w9],[w238,w0,w1,w2,w3,w9],[w162,w0,w1,w2,w3,w9],[w0,w1,w4,w26,w2,w3,w9],[w0,w1,w4,w2,w3,w49,w9],[w163,w0,w1,w4,w2,w3,w9],[w30,w0,w1,w4,w2,w3,w9],[w239,w0,w1,w2,w3,w9],[w240,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_1 : LevelN true s42_T 6 s42_d_6_1 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 258 [5778083541839520480,361185183304570364,10019195379913852222,5764695514115212629,14722323624640598837,2306408295713239776,370667489696305152,992491767561519136,361698657382171934,14037826098841144144,13213989224866602958,8300415662091972817,135952543443593062,3688487961559982366,10388310366857306880,388215020899939855,10206171134690603,6072068357913380101,5365794]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_2 : List (List Nat) := [[w11,w0,w2,w45,w3,w9],[w11,w0,w1,w2,w3,w49,w9],[w30,w11,w0,w1,w2,w3,w9],[w0,w1,w2,w241,w3,w9],[w0,w1,w2,w3,w242,w9],[w6,w132,w1,w2,w3,w9],[w44,w6,w1,w2,w3,w9],[w6,w0,w1,w26,w2,w3,w9],[w6,w0,w1,w2,w3,w49,w9],[w163,w6,w0,w1,w2,w3,w9],[w30,w6,w0,w1,w2,w3,w9],[w14,w0,w1,w2,w3,w9],[w0,w1,w129,w2,w3,w9],[w0,w1,w2,w3,w168,w9],[w0,w1,w2,w3,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_2 : LevelN true s42_T 6 s42_d_6_2 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 240 [5766016079856926976,361700991802802227,16362563928153373520,8531937771970887809,3702347287656342594,12911823980862841922,6557304978831422908,8302389361566692187,3905459849988150177,3991092738100167594,2834542290130770083,3655003172420915780,8531821074803916848,3834064192686335042,10039161448851071142,1289196234684084818,2181397114744347422]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_3 : List (List Nat) := [[w131,w0,w1,w2,w3],[w44,w1,w2,w5,w3,w9],[w83,w0,w1,w2,w3,w9],[w0,w1,w170,w2,w3,w9],[w0,w1,w2,w3,w171,w9],[w243,w0,w1,w2,w3,w9],[w14,w1,w2,w3,w43,w9],[w44,w14,w1,w2,w3,w9],[w0,w15,w2,w3,w9],[w41,w0,w2,w3,w9],[w0,w1,w2,w3,w244,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_3 : LevelN true s42_T 6 s42_d_6_3 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 215 [1288625522718152162,5995227757584916254,2162591158206922754,2473939801132438865,689060982192943360,3554787348751782705,6138742083661366833,383027315189498502,3459368438922106192,5841541799302366819,7301798447373555025,16149369379003425539,1229501519655755285,135774386872260064,4765474786581033235,36]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_4 : List (List Nat) := [[w44,w0,w1,w2,w3,w9],[w0,w1,w173,w2,w3,w9],[w0,w1,w2,w86,w3,w9],[w245,w0,w1,w2,w3,w9],[w0,w1,w175,w2,w3,w9],[w0,w1,w2,w246,w3,w9],[w44,w0,w1,w2,w3,w89],[w0,w1,w2,w3,w89],[w44,w0,w1,w2,w3,w176],[w0,w1,w2,w3,w176],[w0,w1,w2,w247,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_4 : LevelN true s42_T 6 s42_d_6_4 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 262 [4919376862759739445,216176301121405474,3569402420403699715,9611052506679616256,4769614750950951173,2402128556182417700,8731919091360805444,110637691910882051,396687669079580723,5927899512812426505,6150319372253157973,5931907779183466018,7357570484543570514,6508358850945818186,16308979370387709530,16331851966944268319,7147548180306351697,163296243440890336]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_5 : List (List Nat) := [[w0,w1,w178,w2,w3,w9],[w0,w1,w2,w92,w3,w9],[w0,w1,w2,w3,w179,w9],[w93,w0,w1,w2,w3,w49,w9],[w30,w93,w0,w1,w2,w3,w9],[w0,w197,w2,w3,w9],[w198,w0,w2,w3,w9],[w0,w1,w2,w3,w49,w9,w60],[w163,w0,w1,w2,w3,w9,w60],[w248,w0,w1,w2,w3,w9],[w249,w0,w1,w2,w3,w9],[w70,w0,w1,w2,w3,w49,w9],[w0,w1,w2,w112,w3,w9],[w0,w1,w2,w3,w149,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_5 : LevelN true s42_T 6 s42_d_6_5 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 228 [2308464382376423424,1450774821396224145,2474765724654510612,11976254630541882725,4913957576310624352,16368159350946406787,3883258723952213517,1971815893360631854,3706730939330774500,3681065783830712902,3680638772261887489,3681236526930543752,2469767012516373220,3593926590022820324,16158407562308776483,16312639499657418339,149057]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_6 : List (List Nat) := [[w61,w0,w1,w26,w2,w3,w9],[w61,w0,w1,w2,w3,w49,w9],[w163,w61,w0,w1,w2,w3,w9],[w30,w61,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w75],[w66,w61,w0,w1,w2,w3],[w0,w1,w2,w3,w200,w9],[w0,w25,w1,w2,w98,w3,w9],[w66,w0,w25,w1,w2,w3,w9],[w189,w0,w1,w2,w3,w9],[w189,w1,w2,w45,w3,w9],[w189,w1,w2,w3,w9],[w208,w1,w2,w45,w3,w9],[w208,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_6 : LevelN true s42_T 6 s42_d_6_6 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 242 [15150227941903904945,4834636340723922484,6995291040311064418,2604282162559853602,483242388085832778,7549688006778749696,1269021970013430850,5849614276284978301,368734578573387606,9606266311056293968,38655875248435200,400979493454911624,817500155157724245,649935660031629583,831011267712452873,11027345174290107080,16368853093079089152,103499729600527]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_7 : List (List Nat) := [[w0,w2,w45,w3,w46,w9],[w48,w0,w2,w45,w3,w9],[w0,w1,w26,w45,w3,w9],[w30,w0,w1,w45,w3,w9],[w0,w1,w2,w3,w250,w9],[w209,w0,w1,w2,w3,w9],[w0,w1,w2,w203,w45,w3,w9],[w207,w0,w1,w2,w45,w3,w9],[w0,w1,w2,w45,w3,w9,w103],[w104,w0,w1,w2,w45,w3,w9],[w0,w1,w2,w45,w3,w9],[w0,w1,w2,w3,w47,w9],[w29,w0,w2,w3,w46,w9],[w29,w0,w1,w2,w3,w9,w103],[w104,w29,w0,w1,w2,w3,w9],[w251,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_7 : LevelN true s42_T 6 s42_d_6_7 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 291 [7017001846032079104,1153235990993790569,6133445297789339649,7354660770690437136,1049854844580225,9852551146196303974,13647508818676639249,2613849364284793683,7016608636072907573,15594574757991957542,15135354374926275624,2416538270550095898,13330936381701888809,73765204603711538,216175273855841201,6919242162858102787,1233429970886476840,2427669929439557120,7290782520553050688,5787144217166103157,17]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_8 : List (List Nat) := [[w0,w1,w2,w3,w252,w9],[w30,w16,w0,w1,w3,w9],[w16,w0,w1,w2,w98,w3,w9],[w66,w16,w0,w1,w2,w3,w9],[w0,w1,w2,w37,w3,w9],[w0,w1,w2,w3,w253],[w254,w0,w1,w2,w3],[w0,w17,w1,w51,w2,w3,w9],[w255,w0,w1,w2,w3,w9],[w256,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w46,w9,w75],[w68,w0,w1,w2,w3,w46,w9],[w0,w1,w2,w3,w155,w46,w9],[w257,w0,w1,w2,w3,w46,w9],[w0,w1,w2,w258,w3,w9],[w0,w1,w258,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_8 : LevelN true s42_T 6 s42_d_6_8 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 194 [6994530440792061237,1288053838411031521,12822066593518730001,1157425311197985556,16151107217149853702,424004694321295535,5927031912180155134,4770121457824104496,3820547841299120164,2612668332022128979,17465652478074644073,16154467802712007889,1612718038337982482,13287921693359088706,408419]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_9 : List (List Nat) := [[w0,w1,w259,w3,w9],[w0,w1,w2,w3,w46,w9],[w48,w0,w1,w2,w3,w9,w75],[w48,w68,w0,w1,w2,w3,w9],[w139,w1,w2,w3,w9],[w220,w0,w1,w2,w3,w9],[w220,w1,w2,w3,w9],[w0,w1,w2,w260,w3,w9],[w8,w0,w1,w51,w2,w3,w9],[w0,w1,w2,w181,w3,w9],[w0,w1,w2,w3,w261,w9],[w0,w62,w1,w26,w2,w3,w9],[w0,w62,w1,w2,w3,w49,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_9 : LevelN true s42_T 6 s42_d_6_9 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 241 [1576328133254975968,445909141407824734,9386662733859391006,7026194994706711553,3482938507362623031,5908726215825756928,22606310719771716,136521479822311504,3389891307778831616,6294071880014170369,7032710795376482391,4756100391809541777,3473084652631183908,8531825986588643328,1613942539050557714,2238010031479981590,162131748589732655,4540300799750]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_10 : List (List Nat) := [[w163,w0,w62,w1,w2,w3,w9],[w30,w0,w62,w1,w2,w3,w9],[w262,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w49,w9,w63],[w163,w0,w1,w2,w3,w9,w63],[w263,w0,w1,w2,w3,w9],[w104,w0,w1,w2,w3,w63],[w264,w0,w1,w2,w3,w9],[w0,w1,w2,w265,w3,w9],[w0,w1,w2,w3,w266,w9],[w64,w0,w1,w2,w3,w49,w9],[w64,w163,w0,w1,w2,w3,w9],[w182,w1,w2,w3,w9],[w228,w1,w2,w3,w9],[w0,w1,w2,w267,w3,w9],[w0,w1,w2,w3,w268,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_10 : LevelN true s42_T 6 s42_d_6_10 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 256 [217325101982810497,229124433784426800,4923265624580620368,4693337071900169238,5303304400240338548,5153316725996783684,307395280471348021,1152974487327905344,1459577940148224016,438562640523964416,9314115763905642048,2296217463518389008,26493978310488562,2315009157969748512,11034437256918949589,1186248949869199681,7367960004209551361,292089389409]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_11 : List (List Nat) := [[w65,w0,w1,w26,w2,w3,w9],[w65,w0,w1,w2,w3,w49,w9],[w163,w65,w0,w1,w2,w3,w9],[w30,w65,w0,w1,w2,w3,w9],[w65,w0,w1,w2,w3,w103],[w1,w2,w38,w3,w9],[w39,w0,w1,w2,w3,w9],[w39,w1,w2,w3,w9],[w0,w1,w2,w183,w3,w9],[w0,w2,w183,w3,w9],[w269,w0,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_11 : LevelN true s42_T 6 s42_d_6_11 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 214 [4655041278691448269,4751968416038715634,1114104698809450896,4909764934746928673,1081129855518667304,1576293065667187745,16214524436611982238,2169145479909552977,16259583497725113701,7430394805241730641,7451027574734393206,17827063586090231189,4910894407786543361,5887741167286951442,10500568005278818668,6773714010834495335,1819098524549601]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_12 : List (List Nat) := [[w0,w1,w2,w3,w193],[w270,w0,w1,w2,w3],[w0,w1,w26,w2,w9,w103],[w95,w0,w1,w2,w3,w49,w9],[w95,w0,w1,w2,w3,w9],[w271,w0,w1,w2,w3,w49,w9],[w0,w272,w1,w2,w3,w49,w9],[w184,w0,w1,w2,w3,w49,w9],[w184,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w273,w49,w9],[w96,w0,w1,w2,w3,w49,w9],[w274,w0,w1,w2,w3,w9],[w0,w1,w186,w2,w3,w9],[w0,w1,w2,w3,w49,w9],[w163,w0,w1,w2,w9,w103],[w66,w163,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_12 : LevelN true s42_T 6 s42_d_6_12 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 227 [2181807454167980725,2181397114694037985,1288625531308086754,13163210691617122078,7439491551461769457,1238864901204956515,3822242602549396515,1613752493297108630,7537497747651363191,5026622223565787638,4770828361043345686,10615918877040054564,4909035752096407059,6994530439167032082,7072448455666438497,7431207554613887526,30219125609887879]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_13 : List (List Nat) := [[w187,w0,w1,w2,w3,w9],[w0,w1,w188,w2,w3,w9],[w0,w1,w2,w58,w3,w9],[w0,w1,w2,w3,w275,w9],[w97,w0,w1,w2,w3,w9],[w234,w0,w1,w2,w3,w9],[w104,w0,w1,w2,w3,w75],[w276,w0,w1,w2,w3,w9],[w277,w0,w1,w2,w3,w9],[w0,w1,w278,w2,w3,w9],[w0,w1,w2,w3,w279,w9],[w0,w1,w236,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_13 : LevelN true s42_T 6 s42_d_6_13 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 272 [5914124703290986581,3834082076292961348,2612668330684788327,8205877818032333598,1803132150237636454,2379466600475665022,2473356978386461970,2455663783549616725,9843260887400932977,4910121039894103113,1182482095178785551,77764489172500770,5923433581385748569,3834286858993685009,8531821091505692985,432827378848564288,2171618074860748313,1153333164677079689,9231]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_14 : List (List Nat) := [[w0,w1,w2,w3,w280,w9],[w0,w1,w2,w280,w9],[w0,w1,w281,w2,w9],[w68,w0,w1,w2,w3,w103],[w0,w1,w2,w3,w76,w9],[w0,w1,w2,w3,w81,w9],[w100,w0,w1,w2,w3,w9],[w282,w0,w1,w2,w3,w9],[w233,w0,w1,w2,w3,w9],[w77,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_14 : LevelN true s42_T 6 s42_d_6_14 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 239 [16613885155759764194,7917913365318734865,18312170577066362504,2173320558810359560,2612722154343637479,2468554676145124898,1806473928581984818,3616920465960878152,1449639530855963682,5838231114242729492,5919227669667521301,9314695228859585860,4748652200153194521,2460676514031940436,4760074357614854422,4837765491861065758,10208026244231710]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_15 : List (List Nat) := [[w0,w1,w283,w2,w3,w9],[w0,w1,w2,w101,w3,w9],[w0,w1,w284,w2,w3,w9],[w0,w1,w2,w285,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6_15 : LevelN true s42_T 6 s42_d_6_15 := levelStep_fast (nl := 79) (nx := s42_x_5) (decHints s42_P 107 [4933562844713399706,3851708254770043025,5154216155581760565,3631049469535003252,306271786287637042,2477138572246917122,36361532940902]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s42_d_6 : List (List Nat) := ((((s42_d_6_0 ++ s42_d_6_1) ++ (s42_d_6_2 ++ s42_d_6_3)) ++ ((s42_d_6_4 ++ s42_d_6_5) ++ (s42_d_6_6 ++ s42_d_6_7))) ++ (((s42_d_6_8 ++ s42_d_6_9) ++ (s42_d_6_10 ++ s42_d_6_11)) ++ ((s42_d_6_12 ++ s42_d_6_13) ++ (s42_d_6_14 ++ s42_d_6_15))))
set_option maxRecDepth 16384 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s42_l_6_0 s42_l_6_1) (LevelN_append s42_l_6_2 s42_l_6_3)) (LevelN_append (LevelN_append s42_l_6_4 s42_l_6_5) (LevelN_append s42_l_6_6 s42_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s42_l_6_8 s42_l_6_9) (LevelN_append s42_l_6_10 s42_l_6_11)) (LevelN_append (LevelN_append s42_l_6_12 s42_l_6_13) (LevelN_append s42_l_6_14 s42_l_6_15))))
def s42_x_6 := toC16 s42_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_n_6 : 201 = s42_d_6.length := by decide +kernel
def s42_d_7_0 : List (List Nat) := [[w10,w0,w1,w2,w3,w9],[w0,w1,w4,w2,w3,w9],[w11,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_0 : LevelN true s42_T 7 s42_d_7_0 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 177 [16193865639389245440,14347921739732798481,230196082277359119,12682981182714950400,11385891520507818041,12732279826421202258,4170386044357718816,13489185993404658481,16995401039843894067,284992555311867,144117112228548620,3472328097366148096,14207132979103281200,147223654830328915]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_1 : List (List Nat) := [[w6,w0,w1,w2,w3,w9],[w132,w0,w1,w2,w3,w9],[w0,w1,w2,w5,w3,w9],[w14,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_1 : LevelN true s42_T 7 s42_d_7_1 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 237 [3688785876060668643,3617292320282720015,3615887705657585726,1251483680472812000,1098333024741822845,2441391851162767640,3320022377136065039,722266856960963893,3539321381636149770,85070047381164849,4022679850849599744,4166730649817940353,76875805190468147,17903272174945676704,2469451104594417072,13903545746374864944,720866293642940661,802230175387486728,40]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_2 : List (List Nat) := [[w7,w0,w1,w2,w3,w9],[w42,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w43,w9],[w44,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_2 : LevelN true s42_T 7 s42_d_7_2 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 244 [2234314975786963729,1445962317616332315,6787262055879553553,5900381909855309841,1513339019449131255,6084964748841312757,8463164557727302180,11560863734510531123,227275811633591584,9081758732521633251,3688784434477327107,2171826780110790449,3431751116008928035,6617216071319428176,6849766328071500593,12899324182543937316,8206531851110237014,2351002564459246130,692839708255589]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_3 : List (List Nat) := [[w28,w0,w1,w2,w3,w9],[w93,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w60],[w70,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_3 : LevelN true s42_T 7 s42_d_7_3 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 222 [3693781907380831203,13705072915332412179,4919586788527316535,5976859447254970880,3707063251643798050,4842252658173739779,2324034018131063620,226378604783426773,2446303137252985827,2017028909189759715,2626428796497240804,4914605935126065636,4918565486247165954,3796590776859903041,2176438338119213616,2257433754383747588,98835284]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_4 : List (List Nat) := [[w61,w0,w1,w2,w3,w9],[w0,w25,w1,w2,w3,w9],[w0,w1,w2,w45,w3,w9],[w29,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_4 : LevelN true s42_T 7 s42_d_7_4 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 233 [3679708158545298403,3617361590786142995,1090140626504384766,17600597600682271219,16221404076386095729,1232120693224726017,16153866583206531351,202779834620796437,6892189689109873344,6905692788343490043,16212976322134188174,651062422718839042,9332007050271715584,2337220828971792760,1438904445323800393,2589570958267265024,18014879548370944,4888432993361952,1736160609527922945,5770359834648]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_5 : List (List Nat) := [[w16,w0,w1,w2,w3,w9],[w0,w17,w1,w2,w3,w9],[w0,w1,w2,w3,w46,w9],[w48,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_5 : LevelN true s42_T 7 s42_d_7_5 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 218 [1314788543885816081,1230627388947459902,361700915915333122,1803983047130013957,7511836224262651694,17298378808654573568,7418587501600702550,16671770833566245344,440791907354317809,14281062826698082058,3742705665058054913,3344214106369454086,7655953818649632609,5055976021577173823,1432197664222890863,1040069696323088128,1143949490797986800,4552683890013164272,27757789037]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_6 : List (List Nat) := [[w8,w0,w1,w2,w3,w9],[w0,w62,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w63],[w64,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_6 : LevelN true s42_T 7 s42_d_7_6 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 215 [17329700943330242679,8607081963251005207,11664366221979484161,648694955514032256,17431059832790020105,844433109137651,72061438050762243,5179174785913224960,2544292933319061984,723401814149702212,4913523898949043210,4612812539234914352,16436824673294697028,7274127483284505618,16154468902556066932,10948250762866061331,17416559944076914688,404829523828]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_7 : List (List Nat) := [[w65,w0,w1,w2,w3,w9],[w0,w1,w26,w2,w3,w9],[w0,w1,w2,w3,w49,w9],[w163,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_7 : LevelN true s42_T 7 s42_d_7_7 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 286 [13254694245676294178,2459284446027785284,2314852536460389759,648522744926838816,17964647825602578697,5711167146650455972,17379691662828446285,6220562938864333287,17372900619273444183,1288858393006637352,1823706176969729649,10313772325104654126,15454072393535942933,17827061004337663411,14787727420050345832,8531814961959411693,13329123305269365135,1662291119570219343,8534622016764340065,1230156531201394934,1233862126612713747,5913529849486454288,6905554680799483371,6121042213504684815,17758222693522798671,102102789]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_8 : List (List Nat) := [[w30,w0,w1,w2,w3,w9],[w0,w1,w51,w2,w3,w9],[w0,w1,w2,w3,w9,w75],[w52,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_8 : LevelN true s42_T 7 s42_d_7_8 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 235 [1870690434585933431,5055027932921464439,1765864383359690311,17876509972185839207,1960463757255579890,9331864248115810075,4472658343967745895,16213286248861942498,4472712349650162675,16232065014210565023,9332041216867583009,3767811123062251698,10178033968838947908,9331838807466836708,4782609783624635409,11461963684023053895,11474626566200168727,5900037828768108825,4735079474840617554,776462622]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_9 : List (List Nat) := [[w68,w0,w1,w2,w3,w9],[w0,w1,w2,w98,w3,w9],[w0,w1,w2,w3,w9,w103],[w66,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_9 : LevelN true s42_T 7 s42_d_7_9 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 251 [2497793559331222050,16341869383714620418,2387490415107219313,18104331448472577070,1459474245909489891,3612514594571895361,8356581043628819170,4909459202074341890,4764370942663008546,12836460103492453412,16439870511147780896,4540743553662585586,4901276434166081380,6944382283996132356,3095121126539784932,4248077750287721588,6553885366289101828,2355957942865630276,17807002314569056779,2193785313023723698,19174551903]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_10 : List (List Nat) := [[w104,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7_10 : LevelN true s42_T 7 s42_d_7_10 := levelStep_fast (nl := 201) (nx := s42_x_6) (decHints s42_P 59 [2480060635798450722,2613233623082603010,7383180934736135390,6864082188932281383,306087846466]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s42_d_7 : List (List Nat) := (((s42_d_7_0 ++ s42_d_7_1) ++ (s42_d_7_2 ++ (s42_d_7_3 ++ s42_d_7_4))) ++ ((s42_d_7_5 ++ (s42_d_7_6 ++ s42_d_7_7)) ++ (s42_d_7_8 ++ (s42_d_7_9 ++ s42_d_7_10))))
set_option maxRecDepth 16384 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := (LevelN_append (LevelN_append (LevelN_append s42_l_7_0 s42_l_7_1) (LevelN_append s42_l_7_2 (LevelN_append s42_l_7_3 s42_l_7_4))) (LevelN_append (LevelN_append s42_l_7_5 (LevelN_append s42_l_7_6 s42_l_7_7)) (LevelN_append s42_l_7_8 (LevelN_append s42_l_7_9 s42_l_7_10))))
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 40 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 40) (nx := s42_x_7) (decHints s42_P 40 [2093607496044035115,13118892518794828683,14033709912354045115,10123084175917831363,1121669052897270893,645834]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 9182979761359585136
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s43_B s3_B s3_L (by decide +kernel)
def s43_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s43_QM : List Nat := [1,128]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 3 7 2 4 5461 16383 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 1 [0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def s44_T : Nat := 1528784057359881472
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,17,19),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_1 : SliceProp true s44_R s44_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s44_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_2 : SliceProp true s44_R s44_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_3 : SliceProp true s44_R s44_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_4 : SliceProp true s44_R s44_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s44_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_5 : SliceProp true s44_R s44_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s44_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_6 : SliceProp true s44_R s44_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s44_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_s_7 : SliceProp true s44_R s44_T (18446462603027742720,4,[2,3,0,1],true) := mkSlice (w := 16) s44_B s25_B s25_L (by decide +kernel)
def s44_Z : List SliceD := [(3472328296227680304,3,[0,3,4],false),(6148914691236517205,4,[1,2,4,3],false),(217020518514230019,3,[0,3,4],false),(5787213827046133840,3,[1,4,3],false),(4919131752989213764,3,[2,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(14757395258967641292,4,[0,2,4,3],false),(18446462603027742720,4,[2,3,0,1],true)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(3,0,2)]),(6,[]),(7,[]),(5,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[8,10,12,14,17,18,20,21,26,28],[1,2,4,6,11,13,15,19,22,25,29,30])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [256,1024,4096,16384,131072,262144,1048576,2097152,67108864,268435456]
def s44_QM : List Nat := [2,4,16,64,2048,8192,32768,524288,4194304,33554432,536870912,1073741824]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 9 9 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0,6,7,1,8,4,2,12,14,9,10,11,13,3,5,15],[16,17,18]]
def s44_d_4 : List (List Nat) := [[w0,w1,w2,w149,w9],[w286,w0,w1,w2,w9],[w287,w0,w1,w3,w9],[w104,w0,w62,w2,w3],[w0,w1,w288,w3,w9],[w104,w0,w1,w51,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 6 = s44_d_4.length := rfl
def s44_d_5 : List (List Nat) := [[w7,w0,w1,w3,w9],[w0,w1,w2,w3,w43,w9],[w28,w0,w1,w2,w3,w9],[w61,w0,w1,w2,w3,w9],[w0,w25,w1,w3,w9],[w0,w62,w2,w3,w9],[w65,w0,w2,w3,w9],[w0,w1,w51,w3,w9],[w0,w1,w2,w98,w3,w9],[w104,w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_5 : LevelN true s44_T 5 s44_d_5 := levelStep_fast (nl := 6) (nx := s44_x_4) (decHints s44_P 58 [6525825490756173872,432627110877597701,5932649258569306398,610272943007996706]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_x_5 := toC16 s44_d_5
theorem s44_n_5 : 10 = s44_d_5.length := rfl
def s44_d_6 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_6 : LevelN true s44_T 6 s44_d_6 := levelStep_fast (nl := 10) (nx := s44_x_5) (decHints s44_P 48 [3509328391574848275,9227893314586085170,4629800748451148033,8069739]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 7 := lowSearch s44_B s44_l_6 (by decide +kernel)

def s45_T : Nat := 18325426507588107856
def s45_R : List Nat := [0,1,2,3]
def s45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
def s45_Z : List SliceD := []
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := fun _ h => by cases h
def s45_C : List (Nat × List (Nat × Nat × Nat)) := []
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[],[4,6,9,10,13],[0,2,5,7,8])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide)) (by decide +kernel)
def s45_PM : List Nat := [16,64,512,1024,8192]
def s45_QM : List Nat := [1,4,32,128,256]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 0 0 31 5 5 32 1082401 33554431 s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := []
def s45_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_l_3 : LevelN true s45_T 3 s45_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 0 []) s45_cfg (LevelN_nil true s45_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 4 := lowSearch s45_B s45_l_3 (by decide +kernel)

def s46_T : Nat := 6148568091670616602
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s46_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (14699973487531969536,4,[2,0,4],false) := mkSlice (w := 10) s46_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (1095216660735,4,[1,2,0],false) := mkSlice (w := 0) s46_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s46_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (280375465148160,4,[1,2,0],false) := mkSlice (w := 8) s46_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s46_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s46_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_7 : SliceProp true s46_R s46_T (57421771435671756,4,[2,0,4],false) := mkSlice (w := 2) s46_B s9_B s9_L (by decide +kernel)
def s46_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(14699973487531969536,4,[2,0,4],false),(1095216660735,4,[1,2,0],false),(14355442858917939,4,[4,0,2],false),(280375465148160,4,[1,2,0],false),(6148914691236517205,4,[1,3,2,4],false),(23925738098196565,3,[1,4,2],false),(57421771435671756,4,[2,0,4],false)]
set_option maxRecDepth 16384 in
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  unfold s46_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s46_s_7
  exact absurd hs (by simp)
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(0,0,1),(1,3,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[(1,0,2)]),(5,[]),(4,[(2,0,2)]),(6,[]),(1,[(0,0,1)]),(1,[(3,0,1)]),(7,[]),(4,[]),(1,[(1,0,2)]),(1,[(2,0,2)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[1,3,4,9,11,12,18,20,22,24,26,30],[0,2,6,7,8,13,14,16,17,19,21,25,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [2,8,16,512,2048,4096,262144,1048576,4194304,16777216,67108864,1073741824]
def s46_QM : List Nat := [1,4,64,128,256,8192,16384,65536,131072,524288,2097152,33554432,2147483648]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 16 16 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[4,3,2,7,5,13,9,12,8,33,26,6,17,19,20,21],[23,24,27,28,29,31,32,35,16,18,22,25,30,34,36,39],[40,44,81,0,1,10,11,37,38,41,42,43,45,14,46,47],[48,50,57,49,51,52,53,58,59,60,61,62,63,64,65,66],[67,70,15,54,55,56,68,69,71,72,73,74,75,76,77,78],[79,80,82,83,84,85,86,87,88]]
def s46_d_4_0 : List (List Nat) := [[w0,w289,w2,w3,w9],[w290,w4,w2,w3,w9],[w0,w291,w2,w3,w9],[w104,w0,w1,w2,w191],[w0,w1,w2,w46,w191],[w0,w1,w2,w49,w191],[w292,w0,w1,w2,w191],[w293,w1,w2,w3,w9],[w294,w0,w1,w2,w9],[w295,w0,w1,w2,w9],[w0,w1,w247,w5,w9],[w271,w1,w2,w5,w9],[w40,w1,w2,w5,w9],[w0,w188,w2,w5,w9],[w0,w296,w2,w5,w9],[w0,w2,w5,w76,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_4_0 : LevelN true s46_T 4 s46_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 2 [40076]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_d_4_1 : List (List Nat) := [[w0,w1,w5,w81,w9],[w0,w1,w2,w297,w9],[w0,w1,w285,w5,w9],[w0,w1,w2,w298,w9],[w14,w271,w1,w2,w9],[w299,w0,w1,w2,w9],[w7,w0,w300,w2,w9],[w7,w0,w1,w247,w9],[w7,w0,w188,w2,w9],[w0,w1,w2,w301,w9],[w7,w0,w2,w76,w9],[w7,w0,w1,w81,w9],[w302,w0,w1,w2,w9],[w7,w0,w1,w285,w9],[w80,w0,w1,w2,w9],[w0,w1,w81,w297,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_4_1 : LevelN true s46_T 4 s46_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 4 [4626]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_d_4_2 : List (List Nat) := [[w80,w0,w1,w81,w9],[w303,w0,w1,w2,w9],[w304,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_4_2 : LevelN true s46_T 4 s46_d_4_2 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 1 [2]) s46_cfg (LevelN_nil true s46_T 3) rfl rfl (by decide +kernel)
def s46_d_4 : List (List Nat) := (s46_d_4_0 ++ (s46_d_4_1 ++ s46_d_4_2))
theorem s46_l_4 : LevelN true s46_T 4 s46_d_4 := (LevelN_append s46_l_4_0 (LevelN_append s46_l_4_1 s46_l_4_2))
def s46_x_4 := toC16 s46_d_4
theorem s46_n_4 : 35 = s46_d_4.length := rfl
def s46_d_5_0 : List (List Nat) := [[w0,w4,w2,w5,w3,w9],[w7,w0,w4,w2,w3,w9],[w0,w4,w2,w3,w9,w60],[w0,w4,w2,w3,w9,w75],[w52,w0,w4,w2,w3,w9],[w6,w0,w2,w5,w3,w9],[w6,w7,w0,w2,w3,w9],[w6,w0,w2,w3,w9,w60],[w6,w0,w2,w3,w9,w75],[w52,w6,w0,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w191],[w0,w1,w2,w3,w191],[w132,w1,w2,w5,w3,w9],[w132,w0,w1,w2,w46,w9],[w132,w0,w1,w2,w49,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_5_0 : LevelN true s46_T 5 s46_d_5_0 := levelStep_fast (nl := 35) (nx := s46_x_4) (decHints s46_P 59 [3580432840682389568,328393355148921664,14538713616244344896,4612350103691944889,22774872195387]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_1 : List (List Nat) := [[w104,w132,w0,w1,w2,w9],[w7,w1,w2,w5,w3,w9],[w0,w1,w2,w5,w43,w9],[w28,w0,w1,w2,w5,w9],[w0,w1,w2,w5,w46,w9],[w8,w0,w1,w2,w5,w9],[w0,w1,w2,w5,w49,w9],[w30,w0,w1,w2,w5,w9],[w0,w1,w5,w3,w9,w75],[w52,w0,w1,w5,w3,w9],[w0,w1,w2,w5,w305,w9],[w306,w0,w1,w2,w5,w9],[w0,w1,w2,w3,w9,w307],[w84,w0,w1,w2,w3,w9],[w0,w1,w2,w5,w98,w9],[w104,w0,w1,w2,w5,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_5_1 : LevelN true s46_T 5 s46_d_5_1 := levelStep_fast (nl := 35) (nx := s46_x_4) (decHints s46_P 49 [74890348621471756,9298165976160928770,81075911001537409,223390270728976]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_2 : List (List Nat) := [[w0,w1,w2,w5,w3,w9],[w0,w1,w2,w3,w9,w308],[w14,w7,w1,w2,w3,w9],[w14,w0,w1,w2,w46,w9],[w14,w0,w1,w2,w49,w9],[w104,w14,w0,w1,w2,w9],[w7,w0,w1,w2,w244,w9],[w7,w0,w19,w1,w2,w9],[w0,w1,w2,w3,w9,w50],[w309,w0,w1,w2,w3,w9],[w7,w0,w1,w2,w43,w9],[w7,w28,w0,w1,w2,w9],[w7,w0,w1,w2,w46,w9],[w8,w7,w0,w1,w2,w9],[w7,w0,w1,w2,w49,w9],[w30,w7,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_5_2 : LevelN true s46_T 5 s46_d_5_2 := levelStep_fast (nl := 35) (nx := s46_x_4) (decHints s46_P 43 [1153691437663715600,5081668136258620,13123559821616898305,1478]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_3 : List (List Nat) := [[w7,w0,w1,w3,w9,w75],[w52,w7,w0,w1,w3,w9],[w7,w0,w1,w2,w98,w9],[w104,w7,w0,w1,w2,w9],[w245,w0,w1,w2,w9],[w0,w1,w2,w247,w9],[w0,w1,w2,w3,w60,w75],[w0,w1,w53,w2,w3,w9],[w248,w0,w1,w2,w3,w9],[w0,w1,w2,w71,w3,w9],[w0,w1,w94,w2,w3,w9],[w271,w0,w1,w2,w9],[w0,w40,w1,w2,w9],[w0,w188,w2,w9],[w310,w0,w1,w2,w3,w9],[w0,w311,w2,w3,w9,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_5_3 : LevelN true s46_T 5 s46_d_5_3 := levelStep_fast (nl := 35) (nx := s46_x_4) (decHints s46_P 99 [2091571144223916824,28712720165634577,3836523879468419655,16221404011642949634,7544779612166271009,11197125293087400487,2314309119900521926,4768257]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5_4 : List (List Nat) := [[w234,w0,w2,w3,w9,w75],[w52,w0,w1,w2,w3,w75],[w0,w290,w1,w2,w3,w9],[w0,w1,w2,w116,w9],[w0,w2,w76,w9],[w0,w1,w2,w81,w9],[w0,w1,w81,w9],[w0,w312,w1,w2,w9],[w0,w1,w2,w285,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_5_4 : LevelN true s46_T 5 s46_d_5_4 := levelStep_fast (nl := 35) (nx := s46_x_4) (decHints s46_P 97 [2167481572817793744,3442627394086781554,9603211365061678,2458477046102996551,15442108942494204897,1225542452625284629,14635902751420041984,33054104150125]) s46_cfg s46_l_4 s46_n_4 rfl (by decide +kernel)
def s46_d_5 : List (List Nat) := ((s46_d_5_0 ++ s46_d_5_1) ++ (s46_d_5_2 ++ (s46_d_5_3 ++ s46_d_5_4)))
theorem s46_l_5 : LevelN true s46_T 5 s46_d_5 := (LevelN_append (LevelN_append s46_l_5_0 s46_l_5_1) (LevelN_append s46_l_5_2 (LevelN_append s46_l_5_3 s46_l_5_4)))
def s46_x_5 := toC16 s46_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_n_5 : 73 = s46_d_5.length := by decide +kernel
def s46_d_6_0 : List (List Nat) := [[w0,w4,w2,w3,w9],[w6,w0,w2,w3,w9],[w132,w0,w1,w2,w3,w9],[w0,w1,w2,w5,w3,w9],[w14,w0,w1,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w0,w1,w2,w43,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_6_0 : LevelN true s46_T 6 s46_d_6_0 := levelStep_fast (nl := 73) (nx := s46_x_5) (decHints s46_P 245 [3972210200464273408,2327833379982062571,146121469081990944,3319068586137362434,9279306679617542964,3459646472523472960,4086932072776598298,14612705124262555923,4157750288107088737,4378556576793020841,14988256768986238403,231042375997985040,3458818790127772195,13561302948104425745,2332191527265541564,1265775380245066498,7870391856226214129,1085631461671689677,563297645441266,18302968703728038595,8445354535751425]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6_1 : List (List Nat) := [[w28,w0,w1,w2,w9],[w0,w1,w2,w3,w9,w60],[w70,w0,w1,w2,w3,w9],[w0,w1,w2,w46,w9],[w8,w0,w1,w2,w9],[w0,w1,w2,w49,w9],[w30,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_6_1 : LevelN true s46_T 6 s46_d_6_1 := levelStep_fast (nl := 73) (nx := s46_x_5) (decHints s46_P 231 [495889575577526752,2314320053999501938,1249114142860648480,6985454665593852209,1165902405413163249,3459646472487899216,3535607195617935119,76932077296104241,3318829478930546720,6774027376415298836,170576438653703444,2294245772883124256,12321850780013682718,6129714850257939932,2162010525834268161,2530777937214578449,7206447714731557122,144680345123485260,7698]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w9,w75],[w52,w0,w1,w2,w3,w9],[w0,w1,w2,w98,w9],[w104,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_6_2 : LevelN true s46_T 6 s46_d_6_2 := levelStep_fast (nl := 73) (nx := s46_x_5) (decHints s46_P 144 [3558109040370019115,630808706585588588,16235848712272872735,17544916184386639809,1426135871356273,5985261967073853713,13911990133719003377,1108965504285941271,2450523367229485332,2238605812162400753,16195492780466446106,13474772284432503288,2167885215455755597]) s46_cfg s46_l_5 s46_n_5 rfl (by decide +kernel)
def s46_d_6 : List (List Nat) := (s46_d_6_0 ++ (s46_d_6_1 ++ s46_d_6_2))
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := (LevelN_append s46_l_6_0 (LevelN_append s46_l_6_1 s46_l_6_2))
def s46_x_6 := toC16 s46_d_6
theorem s46_n_6 : 18 = s46_d_6.length := rfl
def s46_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 18) (nx := s46_x_6) (decHints s46_P 50 [5420974865241004832,2310565073880414977,12687205332297580576,1205576751860265224,144]) s46_cfg s46_l_6 s46_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 8 := lowSearch s46_B s46_l_7 (by decide +kernel)

def stop_T : Nat := 506411304836934252
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,5,21),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (252645135,4,[0,4,3,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (67555025218437360,4,[4,0,1],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,4,3,5,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,6,[2,3,5,4,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,7,[3,5,1,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914689804861440,4,[2,3,1,4],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14355442858917939,5,[2,4,5,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (71776119077928960,5,[2,0,1,5],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4222189076152335,6,[0,4,5,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348813882916864,3,[2,4,0],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,5,[1,2,5,3],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829382473034410,7,[2,1,4,5,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (858993459,5,[2,4,3,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18374966855136706560,5,[1,2,0,4],false) := mkSlice (w := 40) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,1,5],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71777214277877760,6,[2,4,0,1],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,2,3,0],true) := mkSlice (w := 34) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,3,0,1,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214294589695,9,[2,4,0,5,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4294967295,9,[2,4,3,0,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4042322160,5,[4,3,1,0],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297641735351828480,5,[2,1,5,3],false) := mkSlice (w := 17) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (65535,7,[3,2,1,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (281470681808895,8,[3,2,5,1,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12297735558912431445,8,[2,3,5,0,1],false) := mkEqSlice (src := 0) (dst := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1085086035472220160,5,[0,1,5,3],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (868082074056920076,4,[4,3,0,5],true) := mkSlice (w := 2) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2459565876494606882,4,[4,2,3,5],false) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (11068046444225730969,6,[2,5,3,0,4],false) := mkEqSlice (src := 0) (dst := 1) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14714328930390887475,9,[2,1,4,5,0],false) := mkEqSlice (src := 1) (dst := 3) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,1,3,4,0],false) := mkSlice (w := 32) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (17361641477096079360,5,[4,3,1,0],false) := mkSlice (w := 36) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,3,5,0,2],true) := mkSlice (w := 2) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (14757395256390660915,9,[2,4,0,1,3],false) := mkEqSlice (src := 1) (dst := 5) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (225176545447116,4,[2,5,0,3],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,1,5,4,0],false) := mkSlice (w := 8) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (11936128518282651045,8,[0,3,1,5,4],false) := mkEqSlice (src := 0) (dst := 2) stop_B s46_B s46_L (by decide +kernel)
def stop_Z : List SliceD := [(252645135,4,[0,4,3,1],false),(67555025218437360,4,[4,0,1],false),(3689348814741910323,6,[2,4,3,5,0],false),(6148914691236517205,6,[2,3,5,4,1],false),(16557098929935,7,[3,5,1,0],false),(6148914689804861440,4,[2,3,1,4],false),(14355442858917939,5,[2,4,5,0],false),(71776119077928960,5,[2,0,1,5],false),(4222189076152335,6,[0,4,5,1],false),(3689348813882916864,3,[2,4,0],false),(187647121205930,5,[1,2,5,3],false),(12297829382473034410,7,[2,1,4,5,3],false),(858993459,5,[2,4,3,0],false),(18374966855136706560,5,[1,2,0,4],false),(47851476196393130,6,[4,2,1,5],false),(4919131752989213764,3,[4,2,3],true),(71777214277877760,6,[2,4,0,1],false),(14757395255531667456,4,[4,2,3,0],true),(1085102592571150095,8,[5,3,0,1,4],false),(71777214294589695,9,[2,4,0,5,1],false),(4294967295,9,[2,4,3,0,1],false),(4042322160,5,[4,3,1,0],false),(12297641735351828480,5,[2,1,5,3],false),(65535,7,[3,2,1,0],false),(281470681808895,8,[3,2,5,1,0],false),(12297735558912431445,8,[2,3,5,0,1],false),(1085086035472220160,5,[0,1,5,3],false),(868082074056920076,4,[4,3,0,5],true),(2459565876494606882,4,[4,2,3,5],false),(11068046444225730969,6,[2,5,3,0,4],false),(14714328930390887475,9,[2,1,4,5,0],false),(18446744069414584320,7,[2,1,3,4,0],false),(17361641477096079360,5,[4,3,1,0],false),(14757395258967641292,6,[4,3,5,0,2],true),(14757395256390660915,9,[2,4,0,1,3],false),(225176545447116,4,[2,5,0,3],true),(18374966859414961920,7,[2,1,5,4,0],false),(11936128518282651045,8,[0,3,1,5,4],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(1,0,3)]),(3,[(1,0,2)]),(4,[(0,2,3),(1,4,0)]),(5,[]),(4,[(0,2,3)]),(6,[(1,0,2)]),(7,[(1,0,3)]),(8,[(0,0,3),(1,4,1)]),(9,[]),(10,[(1,1,2)]),(11,[(3,0,3)]),(12,[]),(13,[]),(14,[(1,1,3)]),(15,[]),(0,[]),(4,[]),(16,[(0,2,3),(1,4,1)]),(3,[]),(4,[(2,2,3),(3,2,3)]),(4,[(0,2,3),(3,2,3)]),(11,[(1,0,3)]),(7,[(0,1,2)]),(17,[]),(18,[]),(19,[(1,0,3),(0,2,4)]),(6,[]),(20,[(0,3,4),(1,5,1)]),(18,[(0,2,3)]),(11,[(1,0,1),(1,0,3)]),(21,[]),(20,[]),(19,[(0,2,4),(1,5,1)]),(22,[(1,1,3)]),(11,[(1,1,4)]),(23,[(0,2,3),(1,4,0)]),(2,[(1,1,4)]),(19,[(1,0,3)]),(11,[(1,1,2),(1,0,3)]),(24,[]),(11,[(1,1,2)]),(25,[(2,3,4)]),(7,[]),(11,[(1,0,1),(1,1,2)]),(26,[]),(27,[]),(28,[]),(29,[]),(22,[]),(10,[]),(4,[(0,2,3),(1,2,3)]),(2,[(3,1,4)]),(20,[(0,3,4),(1,3,4)]),(14,[]),(4,[(3,2,3)]),(4,[(2,2,3)]),(23,[(0,2,3)]),(30,[(1,0,3)]),(31,[(0,1,4)]),(4,[(0,1,2),(0,4,3)]),(31,[]),(16,[(0,2,3)]),(4,[(0,2,3),(3,4,1)]),(31,[(2,1,4)]),(18,[(2,0,3)]),(4,[(2,1,2)]),(20,[(1,3,4),(0,5,0)]),(16,[(1,2,3)]),(16,[(2,2,3)]),(18,[(0,0,2),(2,5,3)]),(4,[(2,1,2),(0,4,3)]),(18,[(2,2,3),(3,5,0)]),(4,[(3,2,3),(3,4,1)]),(4,[(2,2,3),(3,4,1)]),(30,[(3,0,4),(1,5,2)]),(32,[]),(11,[(1,0,1),(1,5,4)]),(33,[(1,1,3)]),(19,[(1,0,4),(0,5,2)]),(21,[(1,1,3)]),(18,[(0,0,2),(1,5,3)]),(4,[(0,1,3),(1,4,2)]),(4,[(0,1,3),(3,4,2)]),(4,[(0,1,3),(1,4,0)]),(4,[(2,1,2),(0,1,3)]),(4,[(2,1,3),(1,4,2)]),(4,[(2,1,3),(3,4,2)]),(18,[(0,0,3),(3,5,2)]),(4,[(0,1,2),(3,4,3)]),(4,[(2,1,2),(3,4,3)]),(34,[(2,0,3),(1,5,4)]),(4,[(2,1,2),(1,4,0)]),(19,[(1,0,3),(2,2,4)]),(19,[(0,2,4),(1,5,0)]),(20,[(0,3,4)]),(11,[(1,0,1)]),(19,[]),(19,[(0,2,4)]),(19,[(0,2,4),(3,5,1)]),(11,[]),(19,[(1,1,2),(0,2,4)]),(20,[(1,1,3),(0,3,4)]),(33,[]),(19,[(3,1,2),(0,2,4)]),(30,[(1,0,1)]),(19,[(1,0,4)]),(30,[(1,1,2)]),(18,[(2,2,3)]),(18,[(1,2,3)]),(19,[(1,2,4),(1,0,3)]),(4,[(1,2,3)]),(20,[(1,3,4),(2,5,1)]),(35,[]),(20,[(2,3,4)]),(20,[(3,1,3),(3,3,4)]),(19,[(3,2,4),(1,0,3)]),(19,[(3,0,2),(1,5,4)]),(19,[(3,0,2),(1,5,1)]),(20,[(3,0,3),(1,5,1)]),(20,[(1,1,3),(1,1,4)]),(20,[(1,1,3),(2,5,0)]),(4,[(3,1,3)]),(25,[]),(19,[(3,1,2),(1,5,4)]),(36,[]),(36,[(1,0,1)]),(14,[(1,1,2)]),(19,[(1,1,4),(0,5,2)]),(16,[]),(4,[(0,1,3)]),(4,[(2,1,3)]),(4,[(0,1,2)]),(34,[(2,0,3)]),(37,[]),(30,[]),(20,[(1,3,4)]),(19,[(2,2,4)]),(34,[]),(20,[(3,3,4)]),(19,[(3,0,2)]),(20,[(1,1,3)]),(19,[(3,1,2)]),(20,[(3,1,3)]),(19,[(3,0,4)]),(19,[(1,1,4)]),(20,[(1,1,4)]),(19,[(3,1,4)]),(20,[(3,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,5,6,9,11,13,18,24,25,26,27,33,34,38,41,45,48,49,50,56,57,58],[0,1,4,7,8,10,12,14,15,16,17,21,22,28,29,30,31,32,35,36,40,42,43,44,47,51,52,54,59,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,32,64,512,2048,8192,262144,16777216,33554432,67108864,134217728,8589934592,17179869184,274877906944,2199023255552,35184372088832,281474976710656,562949953421312,1125899906842624,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,2,16,128,256,1024,4096,16384,32768,65536,131072,2097152,4194304,268435456,536870912,1073741824,2147483648,4294967296,34359738368,68719476736,1099511627776,4398046511104,8796093022208,17592186044416,140737488355328,2251799813685248,4503599627370496,18014398509481984,576460752303423488,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 150 150 2147483647 23 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,4194304]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,9007199254740991]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[32,6,23,3,46,13,18,26,2,62,5,41,7,20,30,101],[25,22,4,14,33,28,11,52,98,56,57,15,1,10,39,29],[94,27,44,8,112,17,50,104,21,109,54,96,55,42,48,60],[110,40,77,59,34,47,115,37,111,35,61,67,124,24,58,75],[107,150,151,66,131,135,38,63,85,161,65,80,97,99,152,154],[93,138,153,51,158,117,12,36,155,157,70,71,159,160,163,164],[165,102,103,16,156,53,162,168,175,176,197,202,64,79,84,166],[91,170,171,173,180,130,133,134,136,143,31,49,78,167,105,174],[179,181,183,187,126,194,132,137,141,147,9,19,43,69,73,82],[86,92,169,106,108,172,113,177,116,178,118,119,182,184,185,186],[188,189,190,191,192,193,195,196,198,199,200,201,140,142,144,145],[146,148,0,45,68,72,74,76,81,83,87,88,89,90,95,100],[114,120,121,122,123,125,127,128,129,139,203,149,204,205,206,207]]
def stop_d_5 : List (List Nat) := [[w1,w12,w159,w9,w60,w313],[w314,w0,w1,w159,w190,w313],[w68,w0,w315,w1,w316,w9],[w317,w1,w2,w318,w9,w60],[w68,w317,w0,w1,w318,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [116607]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 5 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w0,w1,w12,w159,w9,w313],[w314,w0,w1,w12,w3,w190,w319],[w0,w1,w12,w3,w190,w313],[w314,w0,w1,w2,w159,w190,w319],[w0,w1,w2,w159,w190,w313],[w314,w10,w0,w1,w3,w190,w313],[w160,w0,w1,w2,w190,w313],[w320,w0,w1,w2,w3,w190,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 5) (nx := stop_x_5) (decHints stop_P 41 [4049760240679653176,17849752841154048787,9345405118479760240,1958132694201463226]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w321,w1,w2,w3,w9,w313],[w0,w315,w1,w2,w316,w9],[w0,w322,w1,w2,w323,w308,w319],[w324,w0,w322,w1,w2,w3,w319],[w324,w235,w1,w2,w3,w308,w319],[w0,w1,w325,w2,w326,w9,w313],[w327,w0,w1,w2,w326,w9,w313],[w317,w0,w1,w2,w318,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 5) (nx := stop_x_5) (decHints stop_P 37 [868680755169967035,13957142065833949231,1957989056965784058,10023918398013709339,1160725698912139]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w320,w0,w1,w2,w3,w328,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 5) (nx := stop_x_5) (decHints stop_P 3 [2196791084]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 17 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w10,w1,w2,w3,w9,w329,w319],[w11,w10,w1,w2,w3,w9,w313],[w0,w1,w2,w12,w159,w9,w319],[w0,w1,w2,w12,w3,w190,w319],[w10,w0,w1,w12,w3,w9,w313],[w0,w1,w12,w3,w9,w313],[w0,w1,w2,w159,w9,w190,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 237 [2375282026353515563,8206453983744995855,16625067978382338851,9803908917992052128,18049049735259195320,16696752260382177888,1374498752831007313,17380335105374425777,13455262210810945904,12935238959105842705,3585343823126672243,4051614797223108371,9508211120008180499,1437760935144666035,9491401342017802545,7611541546448923,11169958075816829211,12910467599403430369,9779702404272585527,8893618722680049275,408232906930223980]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w2,w159,w190,w319],[w117,w0,w1,w2,w159,w319],[w10,w1,w2,w159,w9,w60,w319],[w10,w0,w1,w2,w159,w9,w313],[w10,w1,w2,w3,w190,w60,w319],[w314,w10,w0,w1,w2,w3,w190,w319],[w10,w0,w1,w2,w3,w190,w313],[w0,w1,w2,w45,w3,w190,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 305 [1959826129572561747,9779664050680705715,1971073035402328091,13195401693121706923,8870856631762821031,12902385452884273691,13236556388609260423,8878905178831958455,8901991598584969139,12805328589614188472,13238254669936048055,868204596588993185,15185046313373477755,1135460963857515004,2248276410452993979,3895467663873524220,2268463171917821875,12914135953202197300,1255780408956054583,12780983930393275179,12750483370532732114,1239284651983556881,15128009452138066707,3679778660131504947,3896619669396922139,15128015229435787834,1734287413755805601,12804037309239765777,345269471374588602]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w1,w2,w3,w190,w313],[w321,w1,w2,w3,w9,w319],[w330,w10,w1,w2,w3,w9,w319],[w10,w1,w4,w2,w3,w9,w313],[w331,w10,w1,w2,w3,w9,w319],[w10,w1,w2,w3,w60,w63,w319],[w332,w0,w1,w2,w3,w9,w313],[w333,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 262 [3581326186736269011,1982067750448279857,1244930707703732241,4638613175258061644,12467357789726057642,15837963960577665819,6348810728464981587,12473752344319252568,13066510376816852156,12890739546256423601,2376263559887397116,17474567904207614479,2520923749238433937,17775956983953811122,7759978200296024853,1090147151959125294,1282907951013625531,1094639772571333135,9453949714931199259,10199865662785887031,15232919157687991347,5552654137597575124,13220925364107418445,7191139901106789289,1135174536865723978,5295178730892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w320,w10,w0,w1,w2,w3,w9,w313],[w0,w1,w334,w2,w3,w9,w313],[w11,w6,w1,w2,w3,w9,w313],[w335,w0,w1,w2,w3,w9,w313],[w0,w1,w336,w2,w3,w9,w313],[w0,w315,w1,w2,w3,w9,w313],[w0,w315,w1,w2,w3,w9],[w320,w6,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 224 [17422377533160214287,6598374417087074273,10033027908426750777,9204156019847347339,17463758392529368505,13284249129839239825,13382265093257034683,7188804078597782649,12101224915000768052,6568826832992575535,13419734828209385247,18122262744266335176,2598333523146287669,3187556474826625822,2478182919482117771,17416927995776004344,4682546311875795952,10002230349522808802,13920358284028910370,10066687838854889914,1117376610883830799,13482441326433385348,1088670147863121851,48573892987171252]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w322,w1,w2,w3,w308,w319],[w324,w0,w1,w2,w3,w308,w319],[w248,w0,w1,w3,w308,w319],[w337,w0,w1,w2,w3,w308],[w338,w248,w0,w1,w3,w9],[w189,w0,w1,w2,w45,w204,w9,w319],[w0,w1,w2,w45,w204,w9,w319],[w317,w0,w1,w325,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 209 [13992556915876717411,5624851402434856951,4904773903609760416,28219220125183667,12250319820532730054,6773948675972361024,10154980464041789030,8974581150954339565,6773946132073843836,9054445809121929732,11529369698349129738,12162795034993679085,5244379956191970468,813655855743022,11395459464649638626,3620800731942231580,12844120430846612723,13308171104471479271,2592575296988971512,733109564930099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w1,w325,w2,w3,w9,w313],[w327,w317,w0,w1,w2,w3,w9,w313],[w327,w0,w1,w2,w3,w9,w313],[w317,w0,w1,w2,w326,w9,w313],[w0,w1,w2,w326,w9,w313],[w320,w317,w0,w1,w2,w3,w9],[w0,w1,w339,w2,w3,w9,w313],[w340,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 287 [8072521304343390515,2995566954981067580,3645019259734062175,518919089756521203,9396837848395365496,9836775503463327897,3580842547883540239,4234259085114158899,2063722799867051036,14612548717154081843,881206392968237306,14090508943656497347,14612555922062193089,10024679557983551937,1129308990368091050,13623139081554411981,3082919178751615976,13456766246870239266,14454790893750407928,2025494674029972170,6894038558722684255,13771826370621026853,14463939607800772597,12825050743918971491,14373977127431412026,5591560492033824979,13030277154923586082,1303509947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w341,w0,w1,w2,w3,w9,w313],[w320,w0,w342,w1,w2,w3,w9,w313],[w320,w343,w0,w1,w2,w3,w9,w313],[w343,w0,w1,w2,w3,w9,w313],[w320,w0,w1,w2,w318,w9,w313],[w0,w1,w2,w318,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 17) (nx := stop_x_6) (decHints stop_P 180 [14090422323904719155,17706526709290251363,2281726935769135857,3646449786149873087,68749717335190619,3674997947637148824,3694137226684218487,15219140015668433766,6578930384532127988,3178464206608161580,6849460853374925838,5907250339442248390,2066075099939482796,16510067780805700636,3209812181270067377,6569726210297506844,14461842023537598252,2066057467481146050,10028543900738766111,153021842140716]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 53 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w11,w10,w1,w2,w3,w9,w319],[w10,w0,w1,w2,w12,w3,w9,w319],[w0,w1,w2,w12,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 233 [12910482862288123331,3113692870565112630,12928485658533798763,4194376504740787025,9346529097585231242,1975860995505548165,13452732961979510379,3122589294710077105,8134539120278221653,5852703372458568533,6148170320464409073,2572602375988781875,12949009616543787835,5552126998857037507,2178425765450419533,1293297507047170992,12690645800076815147,1924632806913241571,17333856902881337374,12721261631227444177,10416996365411355421,33062123346352]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w10,w0,w1,w2,w159,w9,w319],[w10,w0,w1,w2,w3,w9,w190,w319],[w10,w0,w1,w2,w3,w190,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 288 [5994842488531594067,17678796615687371643,4116144201073041298,3856547116149454245,3398870555652764459,9779664050680703793,12140444034393055003,18027481716379818842,11652977976247933474,13970541163689179994,1241261514433731928,6137032229176349715,1310876330919799605,1231823944305814321,1989779680294284818,5483716635414615745,3843869917666168077,11336040959482208081,12759152518323584543,3122342870326594608,1959825682770265397,5882724838998602419,9333008419496507416,3394519066295225514,13389681924297128475,345269486567406033]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w3,w9,w190,w319],[w0,w1,w2,w3,w190,w319],[w117,w10,w0,w1,w2,w3,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 226 [14029514116433097425,12773346735662829848,1785006052447741120,13884918756596257809,1481146689630638564,5515587605289976084,11188086152178700574,15083314729004078228,4912069482042299058,15392548523431027905,1860440821258601561,11334518016056235028,5481237830867656004,6407307176851870540,12344847297420531253,11904297681020074271,3545886745030927669,13267070389524310833,1981044708154378929,1450]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w10,w1,w4,w2,w3,w9,w319],[w10,w1,w2,w3,w9,w60,w319],[w70,w10,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 247 [10139951609916248610,14437617182887871771,1985164224587234447,14698781376401211832,13020692814237476018,13452730358135137524,18215867521572843964,2016517292311649276,4472675849081768956,1598509771881066252,17631786815711146251,15911981849386937205,18090787037661371932,2644209012116098146,16270855604464897099,13889700243614405161,12817573369927721712,797334162637530292,3115579114997363379,1346905260313219854,1238793341985596323,3103177141247980211,2169849063853306131,17532411040266252815,71526369612390688,129333109263]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w10,w0,w1,w2,w45,w3,w9,w319],[w10,w0,w1,w2,w3,w9,w63,w319],[w10,w0,w1,w2,w3,w9,w313],[w29,w0,w1,w4,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 286 [18157202234586518965,6219746742177344341,5845396684218122993,16408930367201026901,13169567339207809712,958507014434507450,6893701262339298741,797490423957865817,15372242511577724171,6572077533172743954,6129707030643020331,12352436358601748795,6661091087337983361,4404304115039416866,7792061625962794555,3392956285118235533,15510175432215703315,1097804235031614356,1374216027473326631,2167329566118523442,12948251605562873048,12876395095752360147,15396494128383351996,9654686245407280317,11298218423464003757,4927424778328277109,1439716614]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w238,w0,w1,w2,w3,w9,w319],[w330,w0,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 171 [8070552817011647088,12743779607901831714,651062272835191808,874263614741171099,16149943627484438722,14541191643518780882,14541199471140539577,4662384640049155257,289483867797701643,2462822777729430644,2472277850771245492,4759223721024336459,10096580305116865570,14750970769975311484,10123120006906301279,124028]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w4,w2,w3,w9,w313],[w11,w0,w1,w2,w344,w3,w9,w319],[w0,w1,w2,w344,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 202 [15902874419302510370,13387456431907452373,4334468497424901564,7080259369491280418,14654092111881848050,1079943682884094813,11298158028145941963,4523500431588695243,12957616795494017792,16334603389578952374,2789335321176914640,15406478713064969653,12274207560763296467,14042483139508097717,4407683917087966990,508562475125042027,7758925547306747650,3853031811312619,49609964830699659,13744624021428801691,24070]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w11,w0,w1,w2,w3,w9,w329,w319],[w0,w1,w2,w3,w9,w329,w319],[w11,w6,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 222 [16999767885344615211,4894123311597082820,12957616795387225780,12960447348529152226,13168172048115479989,6410253694837634750,16050501482635240755,13009821722824559566,3101644514543742542,14395695469008071661,12973535997251497544,4631827202128528350,10037877352313012295,5280952031015369868,12835896607588588361,12805346388053703381,6349615654416141253,2676582602384942373,9347315089705095765,15900832975614924827,1969582869917391899,13037687227030443]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w29,w11,w0,w1,w2,w3,w9,w319],[w64,w11,w0,w1,w2,w3,w9,w319],[w11,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 203 [6581648785937914581,11919724977592839004,12329571581747771482,6545987901220854699,17032250588606589784,16937593111676992853,12273915767731635893,12329570170239373701,17114211895533575083,6155107235303648133,17037999352063145451,6644434269843664944,17538903938221423708,16316809481601391330,2547970601409303281,6659676351381054243,6605192322560518974,17071754669168729692,66333997648362988]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w1,w2,w241,w3,w9,w319],[w0,w1,w2,w3,w9,w345,w319],[w70,w6,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 269 [155095049200356133,1079506847135744551,4253374068285374978,16202930790573192560,61799217976320545,793759437291194544,14535842825176615344,4776952915645415357,4765971972732011074,16439460605614891531,12993698926700443841,4631791971068494144,10037877352313012295,5310557745933221004,13486956645625579849,13815844964615239711,13486911080168665291,12897178077782326059,12878899794718502351,18218385069457481915,3394883837367147568,6891347180804354250,13816427645943915261,13677361415235423691,13965886468891852735,17299050050000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w6,w0,w1,w2,w45,w3,w9,w319],[w6,w0,w1,w2,w3,w9,w313],[w0,w346,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 229 [6031363818741519829,6160173350718715307,2500108899678377216,9654552521550134267,18139122348288860088,176268404744109051,2576659926395023906,2491221898657145894,13394500186669383263,1982068568463257135,1987205574449401784,13536937278825028859,13524801925948765627,13542600856307495153,2573567242020797435,2360478994823586386,13203179877368402209,1985393445152781027,9897144014280372699,13081463472527219465,12817735175225482769,504372049]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w67,w0,w1,w2,w3,w9,w319],[w0,w1,w170,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 212 [12835887083188018267,10033416730731208822,13036526104218471259,674297193977047877,13979853988613475227,2716236734247603232,15266294199917600875,6582862696494314929,13835175731755943600,6559139633630724110,13101730736759308379,14734848195328524981,6857845280498257074,16166615397591272639,6614762887839616177,14629298735517834443,10041861465464373767,14167211497987214284,674297193977072457,3572085858290587,12739448168188280925,54655976885]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w13,w1,w2,w3,w9,w319],[w0,w1,w2,w3,w308,w319],[w0,w1,w2,w3,w60,w63,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 241 [14423716068708394360,13673406458589200397,541470445443858927,13319551048734954112,11205155194898451889,9225794928042875221,601327685695813712,12682378502318440475,13050266357971243023,16626212011520643073,13528846728798388913,17852390998613812738,7953494917784749156,14398144642287560527,17496527398196801543,15619581015430622563,5103751835365593814,15479671071206885076,15300008300377816674,15532700770351990486,7885039775976403187,5495596372969702116,5103782155212637293,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w197,w1,w2,w3,w9,w319],[w198,w0,w1,w2,w3,w9,w319],[w248,w0,w1,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 251 [5918023642189079473,2387225295533973794,13670802981474149669,15842345968554839377,11205151454100000945,9993971487531702421,18308686657317048757,2721777131111914240,2575149350129437675,15806354884978766882,822992203849370429,6599385018986312164,12836862218238277049,4785955046811415108,12737564423298426034,7718684557546085573,13092778766008327771,6560736698784541518,288765042477440347,10306037449819948036,2360531775642857480,15118797576999952908,136805462172393665,509611037]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w347,w0,w1,w2,w3,w9],[w0,w1,w348,w2,w3,w9,w319],[w0,w349,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 256 [4776952206368242153,2604402795336377522,13905066967356135380,5480679211644766239,13601630330980929310,11244287061608543675,5196920533088910091,5529209486754225339,13500590103961747727,6614762542072447460,844215910124348619,9365441848623448220,14646871521199111051,11221727521472731915,11261754182112922052,10329950761848720284,13525078289093971130,18139171275224220288,6607989779839300020,8360938721512240571,13320270617578159544,10994865042502091840,4936429094901746101,4734685203138132808,13524789185458713902,5202475555665]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w189,w0,w1,w2,w45,w3,w9,w319],[w189,w0,w1,w2,w3,w9,w319],[w208,w0,w1,w2,w45,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 214 [1294568544452164352,141950258076691232,12817351287972212767,1292536391652324789,266012423091862289,135389596943858491,3130973381592101034,15796159343481829170,3110733045893376811,12901424459964210139,3115579118900033961,3653328848184128299,2178514765527192363,12250320727747379231,135401146614014896,12948164969685022544,451603171617864371,17295429719566387247,13835074526481875473,904942882828057357,772780219]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w29,w0,w1,w45,w3,w9,w319],[w29,w0,w34,w1,w2,w3,w9,w319],[w29,w350,w0,w1,w2,w3,w9,w319],[w350,w0,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 276 [2189233322212132872,13452729139800311816,9347352357582561722,7039128075162084891,16573721734220472350,12748754907166146689,914402251402575884,13186670917775910942,377746309512870577,625159783057458588,1058533974822906624,33589477725872235,2163491857533415863,4252242879852961928,216299730008943475,12878240544783546219,11182638759859129149,240153909073187738,12964511697421643824,13090652055909579318,12712266057295771322,17008667114769246982,765623620774652779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w262,w0,w1,w2,w3,w9,w319],[w64,w0,w1,w2,w3,w63,w319],[w351,w0,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 257 [3614995429654737987,12937482575073587479,1390506936557744824,12942124019304565521,3653284695777164226,1889876943544455979,14780277198724824094,2079164187604536746,2188996483811723294,9548905604317938104,16436920016401492053,16190924563690167889,1964048943761687936,2499694692508389813,3981235858401088963,810000014352526299,12193964052538147652,12917426770489856923,5348647655054715698,7729421244180022763,16979385244429081253,7735677190090255194,1194]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w317,w0,w1,w2,w3,w9,w313],[w352,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 186 [3402028987830974873,3004915831700158206,12945307654247103543,5264535599785963976,158244158000664387,10444465195959726595,3386710159237746931,16798023028267594176,10443899220436755698,12810930016584991472,11029203608609010120,8270563996624626254,2489122537105729970,16326276672551003074,10561703044290716165,2056890610085833774,126639256947609531,2277608289543630876,1664364730588315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w353,w1,w2,w3,w9,w313],[w320,w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 53) (nx := stop_x_7) (decHints stop_P 187 [13270123439120413688,10055161366492054965,9577465032036318491,15110641626197302023,15313465136209694088,13329819270490880367,16860779605727611057,12970316013212779507,1984710390155513808,16354173238901926397,11069689446799191407,2051406788824168463,10055134959682685756,69243891232685852,4583608434249957620,9290934894265218488,5733610156127390492,12810505761714019994,16844580938555965928,1083132756841202114,2056769094246469384,387467]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ stop_d_8_16) ++ (stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 stop_l_8_16) (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 58 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w10,w0,w1,w2,w3,w9,w319],[w0,w1,w4,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 214 [17814915538029514539,15811139634749185904,14471706014488064543,2252345935350407670,13339399378996007677,12743231536400224432,5428543078517748921,7794406508316019515,2165420046332130481,2446052097328361275,2165410304378020341,12770822844027379515,2264199063140495571,1211764532472190658,5414651325101853453,877588722606191794,15326395150390471106,14762057764599878843,14770853212300565789,4896737373433351247,15790131311770590578,13885201234558847900,15120230684988877247,14195286402094456277,15977889416178162735,11294180128510049436,252]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w11,w0,w1,w2,w3,w9,w319],[w6,w0,w1,w2,w3,w9,w319],[w0,w1,w2,w5,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 274 [6881149369120591659,15806648198466593783,13670050081127134751,16938305080819708094,11222297205968452875,5470892722295803691,5470567513389329451,14145750269094128427,14765997020107556302,17033165478926662959,3440166188417281116,16959538005085511374,13685240712887319900,6866707458280436914,3260338790647679788,3341471959916093325,16787531934611536715,16479316835241866642,876547319959094256,5414775149478752178,6494008925344055122,2304468598713726396,17724871746832691130,2242053442501409559,16655633358721369434,280948044557350065,2644201171432449202,6972084392773503819,14692795283924307998,823510144708718000,7616308879177069286,2087366807582]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w14,w0,w1,w2,w3,w9,w319],[w0,w1,w2,w3,w9,w60,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 183 [1081549597703079799,1142514951109189882,823518883166082298,49735198492238070,12877113745160048795,12877113735609284468,17424962432080559716,565149107167776724,132803542974424807,16594397599485964774,16191762138921705667,13971937514948326578,830052873013416400,17632914476882676494,16605601404013719398,8531636793469165745,873147740407679846,2093079867873866459,12817443210468470540,8040249942125163700,39720]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w70,w0,w1,w2,w3,w9,w319],[w0,w1,w2,w45,w3,w9,w319],[w29,w0,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 229 [17624539238772248075,13002708471453388560,15785381741973147901,17962907253397474059,17632354219500215056,16191763049465767508,3119640985791935664,16428638293012451147,17545804190328949628,2164892635984160304,3395163474027757436,8044820811313106123,5833494604979129099,3395274853354432030,16630814844656758399,18151743967698209795,823507882412661584,7615745920633713382,1081398294951817246,9182812103835899642,15047646472591847198,11169123776982792888,8450148384570904720,136985164214414110,13076059884937575805,16626850384738429786,130470870273]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w1,w2,w3,w9,w63,w319],[w64,w0,w1,w2,w3,w9,w319],[w0,w1,w2,w3,w9,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 194 [13581764024588813103,1012048710566921599,5457255489886781372,14394602532976182031,16190510058671216124,801197417076371698,13970366045536810526,14505950206053273015,283921059629783031,5324654754390810123,18141823436325975195,13669677103124974584,283935386186863610,18142077481716921355,13454081385117410770,12345464237504352736,16505141795913513653,5899913312783244897,14047904943761438335,2189281315829120559,7053694639978156447,8603818443043741470,33405781796507]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 13 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w3,w9,w319]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 13) (nx := stop_x_9) (decHints stop_P 48 [4753393220731336207,16283097652543585567,15812472070637263627,2205369503291738910,3430459474196528567,836274657846598523,155]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17940332768872617363
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 10) (p3 := 58) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127495__k13

theorem PEqualNP.Outside.V_meta_127495__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940332768872617363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940332768872617363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127495__k13.upper, PEqualNP.Outside.V_meta_127495__k13.lower⟩
