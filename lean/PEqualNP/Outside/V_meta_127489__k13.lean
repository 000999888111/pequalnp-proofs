import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127489__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 13902824189954408688
def w4 : Nat := 17216961135462248174
def w5 : Nat := 18374966859414961920
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3472328296227680304
def w8 : Nat := 16927600444109941482
def w9 : Nat := 17294086455919964160
def w10 : Nat := 15914838024376868060
def w11 : Nat := 18085043209519168250
def w12 : Nat := 4919131752989213764
def w13 : Nat := 5787213827046133840
def w14 : Nat := 17506321826814554866
def w15 : Nat := 12153149036796881064
def w16 : Nat := 9838263505978427528
def w17 : Nat := 2459565876494606882
def w18 : Nat := 18229723555195321596
def w19 : Nat := 868082074056920076
def w20 : Nat := 10127624197330734220
def w21 : Nat := 1012762419733073422
def w22 : Nat := 18397485201154441040
def w23 : Nat := 12611397291195281156
def w24 : Nat := 12731870419501494448
def w25 : Nat := 18080539541171272426
def w26 : Nat := 18394107449893519172
def w27 : Nat := 4991190446555546948
def w28 : Nat := 17316604797659443280
def w29 : Nat := 16204198715729174752
def w30 : Nat := 17651002172490708212
def w31 : Nat := 13474975696904305408
def w32 : Nat := 12610271374108307200
def w33 : Nat := 1075813776603614958
def w34 : Nat := 17213020425657839328
def w35 : Nat := 4968672104816067828
def w36 : Nat := 18378344610675883788
def w37 : Nat := 13473286821273844474
def w38 : Nat := 17365019232399323388
def w39 : Nat := 16207576466990096620
def w40 : Nat := 11596945995831746800
def w41 : Nat := 17366145149486297344
def w42 : Nat := 16208139425533583598
def w43 : Nat := 16205324632816148708
def w44 : Nat := 18378907569219370766
def w45 : Nat := 17365582190942810366
def w46 : Nat := 12320347724212513530
def w47 : Nat := 1148435428713435120
def w48 : Nat := 5714029216392826700
def w49 : Nat := 1084258154755919628
def w50 : Nat := 13455272147882261178
def w51 : Nat := 18109250426889108304
def w52 : Nat := 5859272520612467024
def w53 : Nat := 1082006320581971716
def w54 : Nat := 5711777382218878788
def w55 : Nat := 17312101129311547456
def w56 : Nat := 4679311413463761136
def w57 : Nat := 18062524867779689130
def w58 : Nat := 6147507294877799760
def w59 : Nat := 18422818335611355050
def w60 : Nat := 13479479365252201232
def w61 : Nat := 17241168352832188228
def w62 : Nat := 17721934948970067440
def w63 : Nat := 5714592174936313678
def w64 : Nat := 67555025218437360
def w65 : Nat := 17072280789786094828
def w66 : Nat := 5497853135693827148
def w67 : Nat := 6510615555426900570
def w68 : Nat := 18400299993871875930
def w69 : Nat := 11889684438444975360
def w70 : Nat := 11574427654092267680
def w71 : Nat := 790956753599204090
def w72 : Nat := 11285066962739960988
def w73 : Nat := 13767714139517533968
def w74 : Nat := 17240042435745214272
def w75 : Nat := 12632789715847786320
def w76 : Nat := 17279449533789302732
def w77 : Nat := 4669178159680995532
def w78 : Nat := 17532780878358442832
def w79 : Nat := 12613649125369229068
def w80 : Nat := 6144129543616877892
def w81 : Nat := 12249977906276641280
def w82 : Nat := 18432388630850633676
def w83 : Nat := 1128731879691390890
def w84 : Nat := 14983141634905919470
def w85 : Nat := 13854409755214528580
def w86 : Nat := 17577817561837401072
def w87 : Nat := 14973571339666640844
def w88 : Nat := 47851476196393130
def w89 : Nat := 6076574518398440532
def w90 : Nat := 1446803456761533460
def w91 : Nat := 13744632839234567870
def w92 : Nat := 4340410370284600380
def w93 : Nat := 12587190073825341102
def w94 : Nat := 12316969972951591662
def w95 : Nat := 17940362863843014904
def w96 : Nat := 8102099357864587376
def w97 : Nat := 1080880403494997760
def w98 : Nat := 17908837185407744136
def w99 : Nat := 8606510212828919664
def w100 : Nat := 9869789184413698296
def w101 : Nat := 10342674360942759816
def w102 : Nat := 6124988953138320640
def w103 : Nat := 18442521884633399280
def w104 : Nat := 17510262536618963712
def w105 : Nat := 17197820544983690922
def w106 : Nat := 18226345803934399728
def w107 : Nat := 3526372316402430192
def w108 : Nat := 17307597460963651632
def w109 : Nat := 57421771435671756
def w110 : Nat := 17153909778591706638
def w111 : Nat := 17149969068787297792
def w112 : Nat := 17339123139398922400
def w113 : Nat := 1083695196212432650
def w114 : Nat := 66992066674950382
def w115 : Nat := 18370463191067066096
def w116 : Nat := 1220494122279768304
def w117 : Nat := 17298590124267859984
def w118 : Nat := 12658122850304700330
def w119 : Nat := 15046755950319947984
def w120 : Nat := 17447774138291909154
def w121 : Nat := 15983518966682279376
def w122 : Nat := 2518113565017252594
def w123 : Nat := 3396328892856938274
def w124 : Nat := 17348130476094714048
def w125 : Nat := 13522827173100698538
def w126 : Nat := 3674993371882992384
def w127 : Nat := 17601461820663854148
def w128 : Nat := 13524516048731159472
def w129 : Nat := 18154287110368066544
def w130 : Nat := 6655295901103053916
def w131 : Nat := 12442509728149187756
def w132 : Nat := 17050888365133589664
def w133 : Nat := 6866968313454157644
def w134 : Nat := 11595820078744772844
def w135 : Nat := 12943542831852598176
def w136 : Nat := 6868094230541131600
def w137 : Nat := 12655308057587265440
def w138 : Nat := 13892690936171643084
def w139 : Nat := 4195730024608447034
def w140 : Nat := 14612714913291487946
def w141 : Nat := 3673304496252531450
def w142 : Nat := 18070969245931993800
def w143 : Nat := 18028747355170470450
def w144 : Nat := 14482108531202509050
def w145 : Nat := 18017488184300730890
def w146 : Nat := 14902075604643794638
def w147 : Nat := 14178673876263027908
def w148 : Nat := 18377781652132396810
def w149 : Nat := 17654379923751630080
def w150 : Nat := 723401728380766730
def w151 : Nat := 14846905667382070794
def w152 : Nat := 17709549861013353924
def w153 : Nat := 778571665642490574
def w154 : Nat := 4254277713131092746
def w155 : Nat := 18392981532806545216
def w156 : Nat := 13763210471169638144
def w157 : Nat := 4629771061636907072
def w158 : Nat := 18379470527762857744
def w159 : Nat := 17222027762353630976
def w160 : Nat := 1157442765409226768
def w161 : Nat := 5764695485306654720
def w162 : Nat := 22518341739479120
def w163 : Nat := 15875430926332779600
def w164 : Nat := 1175457438800810064
def w165 : Nat := 5782710158698238016
def w166 : Nat := 12649678472152395660
def w167 : Nat := 5826620925090222300
def w168 : Nat := 5769199153654550544
def w169 : Nat := 8309268101867795280
def w170 : Nat := 4634274729984802896
def w171 : Nat := 5832250510525092080
def w172 : Nat := 16915778314696714944
def w173 : Nat := 6123863036051346684
def w174 : Nat := 12541590431802895884
def w175 : Nat := 13416428008381659696
def w176 : Nat := 6192543978356758000
def w177 : Nat := 4551519824092217130
def w178 : Nat := 18206079296368868520
def w179 : Nat := 17555862178641408930
def w180 : Nat := 14954993707731570570
def w181 : Nat := 17364456273855836410
def w182 : Nat := 13891565019084669128
def w183 : Nat := 3472891254771167282
def w184 : Nat := 13853283838127554624
def w185 : Nat := 18220716218499529948
def w186 : Nat := 904111420840086668
def w187 : Nat := 3463320959531888656
def w188 : Nat := 13901135314323947754
def w189 : Nat := 18182435037542415444
def w190 : Nat := 913681716079365294
def w191 : Nat := 3511172435728281786
def w192 : Nat := 15402545749803718080
def w193 : Nat := 12176793295623334140
def w194 : Nat := 6704836252929907980
def w195 : Nat := 8444378152304670000
def w196 : Nat := 4553208699722678064
def w197 : Nat := 14970193588405718976
def w198 : Nat := 18398611118241414996
def w199 : Nat := 12322036599842974464
def w200 : Nat := 935637099275357436
def w201 : Nat := 18162168529976884236
def w202 : Nat := 16186184042337591456
def w203 : Nat := 6075448601311466576
def w204 : Nat := 11578931322440163504
def w205 : Nat := 12659248767391674286
def w206 : Nat := 11592442327483850976
def w207 : Nat := 5788339744133107796
def w208 : Nat := 18067028536127584954
def w209 : Nat := 12727366751153598624
def w210 : Nat := 16932104112457837306
def w211 : Nat := 17289019829028581358
def w212 : Nat := 4630896978723881028
def w213 : Nat := 16928726361196915438
def w214 : Nat := 14699973487531969536
def w215 : Nat := 14468034567615334600
def w216 : Nat := 3617008641903833650
def w217 : Nat := 18014673391583296000
def w218 : Nat := 70369817935872250
def w219 : Nat := 17207390840222969548
def w220 : Nat := 4957412933946328268
def w221 : Nat := 18082228416801733360
def w222 : Nat := 14766965554206919918
def w223 : Nat := 14719114078010526788
def w224 : Nat := 18446462603027742720
def w225 : Nat := 17216945682169913568
def w226 : Nat := 18446727516610621680
def w227 : Nat := 8608349214746279936
def w228 : Nat := 18374403900871474942
def w229 : Nat := 14916149568230969088
def w230 : Nat := 18446515585744318512
def w231 : Nat := 18446475848706886668
def w232 : Nat := 8598835140628919040
def w233 : Nat := 6149085781258793200
def w234 : Nat := 6148820867675914240
def w235 : Nat := 14757183328101338124
def w236 : Nat := 14051445245434970880
def w237 : Nat := 14106118461138862080
def w238 : Nat := 225176545447116
def w239 : Nat := 264913582878960
def w240 : Nat := 7378697629483820646
def w241 : Nat := 11024980115648977152
def w242 : Nat := 18446575191300466278
def w243 : Nat := 280375465148160
def w244 : Nat := 18374742559042843392
def w245 : Nat := 8536140394893047414
def w246 : Nat := 18374702976624234240
def w247 : Nat := 8608419858368380992
def w248 : Nat := 18446674533894045888
def w249 : Nat := 4539697694678990592
def w250 : Nat := 18446687779573189836
def w251 : Nat := 8608353629972661252
def w252 : Nat := 13455119822572105776
def w253 : Nat := 12297641735351828480
def w254 : Nat := 6149046044221361356
def w255 : Nat := 9838338564826909900
def w256 : Nat := 4485090715960753726
def w257 : Nat := 14757170082422194176
def w258 : Nat := 17216698429492559872
def w259 : Nat := 18374176516712837168
def w260 : Nat := 3675217672255110912
def w261 : Nat := 3617233818449280766
def w262 : Nat := 18374178724326027826
def w263 : Nat := 14772032181098302720
def w264 : Nat := 18446517793357509170
def w265 : Nat := 267121196069618
def w266 : Nat := 15986934255957377024
def w267 : Nat := 15986947501636520972
def w268 : Nat := 18301837447681355824
def w269 : Nat := 18446537661876225092
def w270 : Nat := 8463724059399893040
def w271 : Nat := 2459795468266435314
def w272 : Nat := 2459808713945579262
def w273 : Nat := 15986951916862902288
def w274 : Nat := 13527405908887011328
def w275 : Nat := 13527458891603587120
def w276 : Nat := 4919326022949991668
def w277 : Nat := 3689292520605548544
def w278 : Nat := 4919281870686178508
def w279 : Nat := 12587011257156897804
def w280 : Nat := 8608404405076046386
def w281 : Nat := 14195562632567637248
def w282 : Nat := 14829509151453675520
def w283 : Nat := 18389040823002136370
def w284 : Nat := 3617229403222899450
def w285 : Nat := 3675204478115574528
def w286 : Nat := 14757382013288497344
def w287 : Nat := 15914683491453522000
def w288 : Nat := 12297917687000660730
def w289 : Nat := 17216923606038006988
def w290 : Nat := 3689345503322124336
def w291 : Nat := 18085032171453214960
def w292 : Nat := 14772034380121558784
def w293 : Nat := 15987159432502824140
def w294 : Nat := 18391855615719571260
def w295 : Nat := 8608441934500287572
def w296 : Nat := 3689557434188427504
def w297 : Nat := 216439963489727232
def w298 : Nat := 17578393774649966592
def w299 : Nat := 13455066839855529984
def w300 : Nat := 18229710309516177648
def w301 : Nat := 3689517697150995660
def w302 : Nat := 3472540227093983472
def w303 : Nat := 13455342791504362234
def w304 : Nat := 18374399485645093626
def w305 : Nat := 6148895926524396612
def w306 : Nat := 18432387754677305088
def w307 : Nat := 13527668614856699630
def w308 : Nat := 1229839232383665220
def w309 : Nat := 12297904441321516782
def w310 : Nat := 12297679264776069666
def w311 : Nat := 18085034379066405618
def w312 : Nat := 18085047624745549566
def w313 : Nat := 18422593451123684130
def w314 : Nat := 18422817751495802658
def w315 : Nat := 8246779703540740722
def w316 : Nat := 8391460049216894068
def w317 : Nat := 8608424273594762308
def w318 : Nat := 8608472841084956784
def w319 : Nat := 9838387132317104376
def w320 : Nat := 4919319400110419694
def w321 : Nat := 3327647950551526958
def w322 : Nat := 2459791053040053998
def w323 : Nat := 262705969688302
def w324 : Nat := 18374123533996261376
def w325 : Nat := 280366875213566
def w326 : Nat := 1157690018086580464
def w327 : Nat := 1225259474395135744
def w328 : Nat := 18374388447579140336
def w329 : Nat := 1013009672410427118
def w330 : Nat := 1081144286285725440
def w331 : Nat := 17216713882784894478
def w332 : Nat := 15924971278159633664
def w333 : Nat := 278159262022908
def w334 : Nat := 15987163847729205456
def w335 : Nat := 6148909172203540560
def w336 : Nat := 18086732085149629184
def w337 : Nat := 17650997757264326896
def w338 : Nat := 13475050463695011584
def w339 : Nat := 17650807902529930308
def w340 : Nat := 275951648832250
def w341 : Nat := 18084988019189401800
def w342 : Nat := 18084822448200102450
def w343 : Nat := 18084767257870336000
def w344 : Nat := 14468089757945101050
def w345 : Nat := 289581452671372492
def w346 : Nat := 360568345738673920
def w347 : Nat := 18374348710541708492
def w348 : Nat := 14757390843741259976
def w349 : Nat := 3689347710935314994
def w350 : Nat := 14757174497648575492
def w351 : Nat := 14757450449297407742
def w352 : Nat := 14829734327999122636
def w353 : Nat := 14468038982841715916
def w354 : Nat := 18302009641510227148
def w355 : Nat := 578937728797297868
def w356 : Nat := 17723071912712929280
def w357 : Nat := 17723288258805613764
def w358 : Nat := 723618074473451214
def w359 : Nat := 8318992938620354560
def w360 : Nat := 14757240726044295232
def w361 : Nat := 3689310181511073808
def w362 : Nat := 8319081243147980880
def w363 : Nat := 14468025737162571968
def w364 : Nat := 3617006434290642992
def w365 : Nat := 6125175870115086080
def w366 : Nat := 6149008514797120170
def w367 : Nat := 16927554084232937664
def w368 : Nat := 6076759957906455804
def w369 : Nat := 12297866911897275596
def w370 : Nat := 14757448241684217084
def w371 : Nat := 14757432788391882478
def w372 : Nat := 18229538115687306324
def w373 : Nat := 868260890725363374
def w374 : Nat := 17723336826295808240
def w375 : Nat := 14178669461036646592
def w376 : Nat := 3544667365259161648
def w377 : Nat := 15408433634571829440
def w378 : Nat := 17578605705516269760
def w379 : Nat := 18229445395933298688
def w380 : Nat := 18229498378649874480
def w381 : Nat := 18229458641612442636
def w382 : Nat := 216453157629263616
def w383 : Nat := 12297643942965019138
def w384 : Nat := 12297922102227042046
def w385 : Nat := 17510275730758500096
def w386 : Nat := 12297833797699415726
def w387 : Nat := 18374953665275425536
def w388 : Nat := 17578658688232845552
def w389 : Nat := 14757434996005073136
def w390 : Nat := 18229670572478745804
def w391 : Nat := 1085350949055099120
def w392 : Nat := 15987177093408349404
def w393 : Nat := 9838267921204808844
def w394 : Nat := 9838265713591618186
def w395 : Nat := 9838334149600528584
def w396 : Nat := 2459583537400132146
def w397 : Nat := 18446612720724707464
def w398 : Nat := 18446725308997431022
def w399 : Nat := 1229764173535182848
def w400 : Nat := 17361376567555522560
def w401 : Nat := 18446500132451983906
def w402 : Nat := 289360691352306692
def w403 : Nat := 4919056694140731392
def w404 : Nat := 75058848482372
def w405 : Nat := 18446639212082995360
def w406 : Nat := 6872211557990727680
def w407 : Nat := 18446738554676574970
def w408 : Nat := 361695345157406720
def w409 : Nat := 18446473641093696010
def w410 : Nat := 18446550907555369040
def w411 : Nat := 12659337080509235200
def w412 : Nat := 5787390436101386480
def w413 : Nat := 18446650250148948650
def w414 : Nat := 14757320200119158920
def w415 : Nat := 3689330050029789730
def w416 : Nat := 1085097073538173450
def w417 : Nat := 14757245141270676548
def w418 : Nat := 17361652519204354810
def w419 : Nat := 187647121205930
def w420 : Nat := 4557361348983324672
def w421 : Nat := 18446740762289765628
def w422 : Nat := 217017207094444032
def w423 : Nat := 868068828377776128
def w424 : Nat := 13245679143948
def w425 : Nat := 9982943851654580874
def w426 : Nat := 14974187289516638208
def w427 : Nat := 17216886076613765802
def w428 : Nat := 12297791853048793224
def w429 : Nat := 1085099281151364108
def w430 : Nat := 17361654726817545468
def w431 : Nat := 13527593556008217258
def w432 : Nat := 13889366167627297008
def w433 : Nat := 18084954904991541930
def w434 : Nat := 868294004923223244
def w435 : Nat := 1085086035472220160
def w436 : Nat := 12297652773417781770
def w437 : Nat := 12659524727630441130
def w438 : Nat := 14974412466062085324
def w439 : Nat := 13889326430589865164
def w440 : Nat := 18446744069414584320

def s0_T : Nat := 15336116641672254676
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,128]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8391460049216894068
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 15064770623711531280
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[3,1,0],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[2]],[4,8,12,14,15],[0,5,6,7,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,256,4096,16384,32768]
def s2_QM : List Nat := [1,32,64,128,512,1024,2048,8192]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 255 5 8 256 4311810305 1099511627775 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,4,3,1,8,5,7,10,9,6]]
def s2_d_2 : List (List Nat) := [[w3,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w6,w4,w2,w5],[w7,w4,w2,w5],[w1,w8,w2,w5],[w0,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 2 [50]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 4 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w1,w4,w2,w5],[w0,w6,w1,w2,w5],[w7,w0,w1,w2,w5],[w0,w1,w9,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 4) (nx := s2_x_3) (decHints s2_P 13 [325743311004416]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 4 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 4) (nx := s2_x_4) (decHints s2_P 17 [1915232024764744448,20]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w1,w11],[w7,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1446803456761533460
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16]
def s4_QM : List Nat := [1,8,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w4,w11],[w12,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w1,w11],[w12,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12306]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 6365935209750747224
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16,64]
def s5_QM : List Nat := [1,2,4,32,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w0,w14],[w15,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w16,w0,w2],[w17,w0,w2],[w0,w2,w18],[w19,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 8970181431921507452
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64]
def s6_QM : List Nat := [1,2,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w16,w1,w2],[w12,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 13048253120941176084
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14757395258967641292,4,[3,0,2],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,1,0],true),(14757395258967641292,4,[3,0,2],true),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,3,[3,0,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(1,[(3,0,1),(3,0,2)]),(2,[(1,1,2),(0,3,0)]),(1,[(1,0,1),(1,0,2)]),(1,[(3,0,1)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,3,0)]),(0,[]),(0,[(1,1,2)]),(2,[(2,0,1),(1,3,2)]),(2,[(2,1,2)]),(0,[(1,0,2)]),(3,[(3,0,1),(3,3,2)]),(1,[(1,0,1)]),(3,[(0,0,1)]),(4,[]),(3,[]),(2,[(1,1,2)]),(3,[(3,0,1)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(2,[(2,0,1)]),(2,[(0,0,1)]),(1,[(1,0,2)]),(5,[]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,8,10,12,13,15],[0,1,3,5,6,7,9,11,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,16,256,1024,4096,8192,32768]
def s7_QM : List Nat := [1,2,8,32,64,128,512,2048,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 29 29 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[7,16,15,4,10,28,26,27,17,13,5,20,8,11,19,18],[21,6,22,25,33,44,45,24,29,42,62,1,30,32,43,48],[49,50,51,117,34,35,36,37,38,39,58,65,69,98,31,14],[40,41,46,54,57,23,77,79,80,99,118,47,52,55,59,64],[67,68,81,86,89,90,96,107,108,109,112,114,127,128,147,148],[191,53,60,61,70,78,82,92,93,97,100,101,105,110,113,120],[123,125,129,149,153,163,170,230,0,2,56,63,66,71,72,76],[83,84,85,87,91,94,95,102,103,104,106,111,115,119,121,122],[124,126,130,131,132,137,200,201,202,211,217,229,232,234,253,257],[3,9,12,73,74,75,88,116,133,138,140,141,142,143,144,145],[146,150,156,164,165,166,167,168,169,171,172,173,176,181,184,185],[187,188,192,193,194,199,203,204,205,207,209,210,214,216,221,222],[226,227,228,231,233,239,248,250,254,255,256,314,135,136,139,151],[152,154,155,158,160,161,162,174,175,177,182,183,186,189,190,195],[196,197,198,206,208,212,213,215,218,219,220,223,224,225,235,236],[237,238,242,245,246,247,249,251,252,258,264,286,287,295,303,311],[312,316,322,323,333,339,340,343,347,351,352]]
def s7_d_2 : List (List Nat) := [[w21,w12,w22],[w0,w23,w24],[w24,w25,w26],[w27,w28,w2],[w27,w28]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3375]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3_0 : List (List Nat) := [[w0,w29,w30,w5],[w24,w4,w11,w5],[w0,w29,w2,w26],[w31,w4,w2,w11],[w12,w4,w2,w22],[w12,w32,w4,w2],[w21,w12,w13,w5],[w33,w12,w2,w5],[w12,w34,w2,w5],[w35,w4,w2,w5],[w0,w1,w29,w22],[w21,w0,w1,w22],[w0,w29,w2,w36],[w37,w4,w2,w5],[w0,w29,w38,w5],[w0,w39,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [15106202864859]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_1 : List (List Nat) := [[w32,w4,w2,w11],[w40,w4,w11,w5],[w0,w4,w41,w11],[w0,w42,w11,w5],[w0,w29,w4,w22],[w21,w0,w4,w22],[w13,w0,w4,w41],[w13,w0,w42,w5],[w0,w43,w2,w5],[w0,w29,w2,w44],[w0,w29,w45,w5],[w46,w29,w4,w5],[w21,w46,w4,w5],[w47,w0,w4,w2],[w48,w0,w2,w5],[w49,w0,w24,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 6 [6196441869434338607]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_2 : List (List Nat) := [[w0,w23,w1,w2],[w0,w50,w2,w26],[w0,w1,w2,w51],[w12,w2,w25,w5],[w12,w52,w2,w5],[w53,w0,w24,w5],[w0,w24,w11,w26],[w13,w0,w24,w26],[w54,w0,w2,w26],[w0,w24,w55,w26],[w53,w0,w24,w26],[w56,w0,w2,w26],[w12,w2,w57,w26],[w12,w0,w23,w2],[w12,w2,w25,w26],[w12,w58,w31,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 8 [911616258153484]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_3 : List (List Nat) := [[w12,w0,w2,w51],[w12,w52,w31,w2],[w12,w2,w11,w22],[w12,w9,w11,w59],[w54,w0,w11,w5],[w12,w0,w60,w2],[w13,w0,w61,w2],[w12,w0,w61,w2],[w0,w61,w2],[w12,w13,w62,w5],[w54,w13,w0,w5],[w63,w0,w2,w5],[w12,w58,w9,w2],[w47,w12,w0,w2],[w64,w54,w0,w2],[w46,w65,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 8 [121808757538737455]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_4 : List (List Nat) := [[w66,w2,w57,w5],[w67,w1,w2,w68],[w67,w69,w1,w2],[w70,w8,w18,w5],[w27,w70,w2,w5],[w71,w13,w1,w5],[w67,w1,w2,w22],[w67,w32,w1,w2],[w32,w1,w8,w2],[w72,w0,w2,w5],[w0,w73,w1,w2],[w0,w1,w74,w2],[w50,w1,w2,w22],[w0,w75,w1,w2],[w0,w76,w2,w22],[w77,w0,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_4 : LevelN true s7_T 3 s7_d_3_4 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 3 [112615275]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_5 : List (List Nat) := [[w0,w1,w2,w78],[w27,w13,w2,w5],[w27,w13,w32,w2],[w0,w79,w1,w2],[w13,w80,w1,w9],[w81,w8,w2,w82],[w83,w0,w84,w2],[w83,w0,w85,w2],[w50,w1,w28,w5],[w0,w1,w28,w86],[w0,w87,w28,w2],[w0,w87,w28],[w0,w1,w28,w78],[w88,w27,w2],[w40,w1,w8,w5],[w89,w8,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_5 : LevelN true s7_T 3 s7_d_3_5 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 20 [3941410589245490783,15680256205143590495,41653692084]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_6 : List (List Nat) := [[w90,w0,w2,w5],[w80,w8,w2,w5],[w0,w91,w2,w5],[w92,w0,w9,w5],[w93,w50,w2,w5],[w0,w50,w2,w36],[w94,w50,w2,w5],[w64,w27,w0,w2],[w27,w0,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_6 : LevelN true s7_T 3 s7_d_3_6 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 2 [875]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3 : List (List Nat) := ((s7_d_3_0 ++ (s7_d_3_1 ++ s7_d_3_2)) ++ ((s7_d_3_3 ++ s7_d_3_4) ++ (s7_d_3_5 ++ s7_d_3_6)))
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append (LevelN_append s7_l_3_0 (LevelN_append s7_l_3_1 s7_l_3_2)) (LevelN_append (LevelN_append s7_l_3_3 s7_l_3_4) (LevelN_append s7_l_3_5 s7_l_3_6)))
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 105 = s7_d_3.length := by decide +kernel
def s7_d_4_0 : List (List Nat) := [[w0,w1,w9,w95,w5],[w96,w0,w1,w9,w5],[w97,w96,w0,w1,w5],[w0,w1,w2,w98,w5],[w16,w1,w2,w57,w5],[w99,w0,w1,w2,w5],[w58,w16,w1,w2,w5],[w100,w0,w1,w2,w5],[w101,w0,w1,w2,w5],[w0,w4,w2,w30,w5],[w0,w24,w4,w2,w5],[w0,w4,w2,w26],[w0,w31,w4,w2],[w12,w4,w2,w11,w5],[w12,w13,w4,w2,w5],[w12,w4,w2,w5,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 40 [2313742841648787968,12880903597796350082,14540348663060875587,538]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w12,w102,w4,w2,w5],[w12,w0,w29,w2,w5],[w21,w12,w0,w2,w5],[w12,w4,w9,w2,w5],[w12,w4,w2,w5,w103],[w64,w12,w4,w2,w5],[w97,w12,w4,w2,w5],[w0,w1,w29,w11,w5],[w0,w1,w4,w2,w22],[w0,w32,w1,w4,w2],[w13,w0,w1,w29,w5],[w21,w13,w0,w1,w5],[w0,w8,w4,w2,w5],[w0,w93,w4,w2,w5],[w0,w4,w2,w36],[w0,w4,w2,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 37 [1928457642839835681,14258055233115638972,9808324067558604825,2251629]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w19,w0,w29,w2,w5],[w0,w105,w4,w2,w5],[w0,w4,w2,w106,w5],[w107,w0,w4,w2,w5],[w0,w94,w4,w2,w5],[w0,w4,w2,w38,w5],[w0,w4,w108,w2,w5],[w109,w0,w29,w2,w5],[w0,w1,w29,w5,w103],[w64,w0,w1,w29,w5],[w64,w21,w0,w1,w5],[w33,w0,w1,w2,w5],[w0,w1,w34,w2,w5],[w46,w1,w4,w2,w5],[w0,w1,w110,w2,w5],[w0,w1,w42,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 26 [4371776138263031056,2453559935454343441,576]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_3 : List (List Nat) := [[w13,w4,w2,w11,w5],[w102,w4,w2,w11,w5],[w0,w29,w4,w11,w5],[w21,w0,w4,w11,w5],[w0,w4,w9,w11,w5],[w97,w0,w4,w11,w5],[w13,w0,w4,w2,w22],[w0,w4,w2,w22],[w13,w0,w32,w4,w2],[w0,w32,w4,w2],[w13,w0,w29,w4,w5],[w21,w13,w0,w4,w5],[w13,w0,w4,w9,w5],[w97,w13,w0,w4,w5],[w0,w111,w4,w2,w59],[w0,w4,w9,w2,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 44 [1080881871996173056,11189569239734640384,11149677069964176476,1220487347888832777,42168]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_4 : List (List Nat) := [[w0,w4,w112,w2,w5],[w113,w0,w4,w2,w5],[w0,w4,w2,w62,w5],[w40,w0,w4,w2,w5],[w114,w102,w0,w4,w2],[w64,w102,w0,w4,w2],[w21,w0,w29,w2,w5],[w114,w0,w29,w2,w5],[w0,w29,w4,w5,w103],[w64,w0,w29,w4,w5],[w21,w0,w4,w2,w44],[w0,w4,w2,w44],[w21,w0,w4,w2,w41],[w0,w4,w2,w41],[w21,w0,w4,w5,w103],[w64,w21,w0,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 41 [7673181741539825,3395203820854155473,10198501727651688735,15067240879493953627,153]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_5 : List (List Nat) := [[w0,w4,w2,w115,w5],[w116,w0,w4,w2,w5],[w0,w111,w4,w2,w103],[w0,w4,w2,w45,w5],[w0,w4,w117,w2,w5],[w114,w97,w0,w4,w2],[w0,w4,w2,w57,w5],[w33,w0,w4,w2,w5],[w0,w4,w9,w2,w103],[w58,w0,w4,w2,w5],[w0,w34,w4,w2,w5],[w0,w46,w4,w2,w5],[w46,w4,w2,w5],[w0,w110,w4,w2,w5],[w64,w97,w0,w4,w2],[w0,w118,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 31 [10599135488920719595,9934711129505332412,160622029079048]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_6 : List (List Nat) := [[w0,w42,w4,w2,w5],[w0,w42,w2,w5],[w0,w1,w9,w14,w5],[w0,w1,w119,w9,w5],[w97,w0,w1,w119,w5],[w0,w1,w2,w120,w5],[w0,w1,w121,w2,w5],[w122,w0,w1,w2,w5],[w17,w46,w1,w2,w5],[w123,w0,w1,w2,w5],[w13,w0,w1,w30,w5],[w0,w24,w1,w11,w5],[w13,w0,w24,w1,w5],[w0,w24,w2,w18,w5],[w0,w24,w2,w5,w82],[w0,w1,w2,w11,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 20 [13988603795677858850,1322102385750017]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_7 : List (List Nat) := [[w13,w0,w1,w2,w26],[w7,w0,w2,w26],[w0,w31,w1,w2,w11],[w13,w0,w31,w1,w2],[w12,w0,w1,w2,w22],[w12,w0,w32,w1,w2],[w12,w89,w0,w2,w5],[w12,w0,w50,w2,w5],[w12,w80,w0,w2,w5],[w12,w0,w9,w2,w82],[w12,w0,w124,w2,w5],[w49,w12,w0,w2,w5],[w12,w0,w125,w2,w5],[w12,w0,w2,w86,w5],[w12,w0,w3,w2,w5],[w64,w126,w12,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 43 [3613223575372121266,13381553696507956909,12916941635681623092,946907244154274034,52003]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_8 : List (List Nat) := [[w0,w1,w2,w127,w5],[w12,w1,w2,w57,w5],[w0,w128,w1,w2,w5],[w12,w58,w1,w2,w5],[w35,w0,w1,w2,w5],[w54,w0,w1,w2,w5],[w0,w24,w2,w30,w5],[w12,w0,w30,w11,w5],[w12,w13,w0,w30,w5],[w0,w24,w2,w5,w26],[w0,w24,w2,w26],[w12,w0,w24,w11,w5],[w12,w13,w0,w24,w5],[w0,w31,w2,w26],[w12,w102,w0,w2,w26],[w12,w0,w9,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 54 [350190128952709680,13812891020431589921,17951098740946194676,3761632005189475363,12250702774678515]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_9 : List (List Nat) := [[w97,w12,w0,w2,w26],[w12,w0,w55,w2,w5],[w53,w12,w0,w2,w5],[w12,w0,w2,w11,w26],[w12,w13,w0,w2,w26],[w12,w80,w0,w2,w26],[w12,w0,w55,w2,w26],[w53,w12,w0,w2,w26],[w12,w0,w31,w2,w59],[w12,w0,w2,w129,w5],[w56,w12,w0,w2,w5],[w12,w0,w31,w2,w103],[w64,w12,w0,w31,w2],[w12,w0,w31,w125,w2],[w12,w0,w31,w2,w11],[w12,w13,w0,w31,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 47 [1086478240819769885,3140685012420197157,15288495849428108163,12916079849369648929,16672800048235507]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_10 : List (List Nat) := [[w12,w0,w31,w2,w129],[w56,w12,w0,w31,w2],[w12,w13,w2,w11,w5],[w12,w2,w11,w5,w59],[w12,w0,w9,w11,w5],[w97,w12,w0,w11,w5],[w12,w13,w0,w2,w22],[w12,w0,w2,w22],[w12,w13,w0,w32,w2],[w12,w0,w32,w2],[w12,w13,w102,w2,w5],[w12,w13,w0,w9,w5],[w97,w12,w13,w0,w5],[w12,w0,w9,w2,w59],[w12,w0,w112,w2,w5],[w113,w12,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 53 [4454285445298790203,9921909149815340496,11841073807308468724,1100060782082914716,14991428195033546952,45478829]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_11 : List (List Nat) := [[w12,w0,w2,w62,w5],[w12,w40,w0,w2,w5],[w64,w12,w102,w0,w2],[w12,w0,w2,w127,w5],[w12,w0,w2,w57,w5],[w12,w2,w57,w5],[w12,w0,w9,w2,w103],[w12,w0,w128,w2,w5],[w12,w58,w0,w2,w5],[w12,w58,w2,w5],[w12,w35,w0,w2,w5],[w12,w0,w46,w2,w5],[w64,w97,w12,w0,w2],[w12,w54,w0,w2,w5],[w54,w0,w2,w5],[w12,w0,w118,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 56 [1234007195869988879,2379203494719207519,10444327214799471028,2131321993193964612,7725994915101741347,52532211]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_12 : List (List Nat) := [[w0,w65,w9,w2,w5],[w0,w65,w2,w5,w103],[w64,w0,w65,w2,w5],[w97,w0,w65,w2,w5],[w66,w0,w9,w2,w5],[w66,w0,w2,w5,w103],[w64,w66,w0,w2,w5],[w97,w66,w0,w2,w5],[w13,w0,w1,w2,w22],[w13,w0,w32,w1,w2],[w67,w1,w2,w5],[w7,w70,w1,w11,w5],[w70,w1,w8,w2,w5],[w70,w0,w6,w18,w5],[w130,w0,w1,w2,w5],[w0,w131,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 20 [3616655285423246367,796885411031917556,52]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_13 : List (List Nat) := [[w70,w0,w1,w2,w36],[w70,w0,w1,w2,w104],[w70,w50,w1,w2,w5],[w0,w1,w132,w2,w5],[w133,w0,w1,w2,w5],[w80,w70,w1,w2,w5],[w134,w0,w1,w2,w5],[w0,w135,w1,w2,w5],[w70,w0,w1,w86,w5],[w70,w0,w3,w1,w5],[w70,w1,w2,w57,w5],[w136,w0,w1,w2,w5],[w70,w46,w1,w2,w5],[w0,w137,w1,w2,w5],[w70,w0,w87,w2,w5],[w70,w0,w138,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 29 [1297108298396840539,3526655079573430035,11473647283]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_14 : List (List Nat) := [[w0,w1,w2,w11,w22],[w0,w32,w1,w2,w11],[w13,w1,w2,w11,w22],[w13,w32,w1,w2,w11],[w13,w1,w9,w11,w5],[w0,w1,w9,w11,w59],[w0,w1,w112,w11,w5],[w40,w0,w1,w11,w5],[w139,w0,w1,w2,w5],[w0,w140,w1,w2,w5],[w141,w0,w1,w2,w5],[w0,w1,w9,w11,w82],[w0,w1,w124,w11,w5],[w0,w1,w2,w142,w5],[w94,w1,w2,w11,w5],[w0,w1,w108,w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 11 [2308053977531726797]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_15 : List (List Nat) := [[w0,w1,w2,w143,w5],[w125,w1,w2,w11,w5],[w0,w144,w1,w2,w5],[w71,w0,w1,w2,w5],[w71,w0,w1,w11,w5],[w0,w1,w2,w145,w5],[w0,w146,w9,w2,w5],[w64,w0,w146,w2,w5],[w0,w147,w9,w2,w5],[w64,w0,w147,w2,w5],[w0,w6,w1,w2,w148],[w7,w0,w1,w2,w148],[w0,w6,w1,w2,w149],[w7,w0,w1,w2,w149],[w13,w67,w1,w2,w5],[w150,w13,w1,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 11 [17437610114796030129,237]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_16 : List (List Nat) := [[w150,w13,w32,w1,w2],[w150,w13,w6,w1,w5],[w64,w150,w13,w1,w5],[w0,w1,w151,w2,w5],[w0,w1,w2,w152,w5],[w153,w0,w1,w2,w5],[w150,w94,w1,w2,w5],[w154,w0,w1,w2,w5],[w150,w125,w1,w2,w5],[w150,w0,w3,w1,w5],[w13,w1,w8,w2,w5],[w13,w0,w1,w2,w155],[w13,w0,w156,w1,w2],[w157,w0,w10,w2,w5],[w157,w0,w1,w2,w22],[w157,w0,w32,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 22 [3544614666225508127,3446375488257524464,58352]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_17 : List (List Nat) := [[w0,w1,w10,w2,w22],[w0,w32,w1,w10,w2],[w13,w50,w1,w2,w5],[w13,w0,w1,w2,w158],[w13,w0,w1,w159,w2],[w160,w20,w0,w2,w5],[w160,w0,w1,w2,w22],[w160,w0,w32,w1,w2],[w20,w0,w1,w2,w22],[w20,w0,w32,w1,w2],[w13,w1,w2,w57,w5],[w13,w40,w0,w1,w5],[w161,w0,w1,w2,w22],[w0,w32,w1,w2,w22],[w13,w0,w1,w9,w22],[w97,w13,w0,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 20 [17010936090920751856,1135187752159280703,1788493]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_18 : List (List Nat) := [[w13,w0,w1,w28,w22],[w0,w6,w1,w2,w22],[w0,w1,w2,w18,w22],[w19,w0,w1,w2,w22],[w7,w0,w1,w2,w22],[w13,w46,w1,w2,w5],[w13,w0,w1,w112,w5],[w162,w0,w32,w1,w2],[w13,w0,w76,w2,w5],[w77,w13,w0,w2,w5],[w13,w0,w32,w76,w2],[w77,w13,w0,w32,w2],[w0,w32,w6,w1,w2],[w0,w32,w1,w2,w18],[w19,w0,w32,w1,w2],[w7,w0,w32,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 23 [4539658192775233978,1098050424653725951,17364194599189021948,3]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_19 : List (List Nat) := [[w13,w0,w1,w9,w59],[w113,w13,w0,w1,w5],[w13,w0,w1,w62,w5],[w13,w0,w1,w2,w36],[w13,w0,w1,w2,w104],[w0,w1,w163,w2,w5],[w164,w0,w1,w2,w5],[w165,w0,w1,w2,w5],[w0,w166,w1,w2,w5],[w13,w80,w1,w2,w5],[w13,w0,w1,w9,w82],[w13,w0,w1,w124,w5],[w49,w13,w0,w1,w5],[w167,w0,w1,w2,w5],[w168,w0,w1,w2,w5],[w13,w0,w1,w38,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 38 [17362602658580613632,17586892111016616182,3544967600682480690,66]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_20 : List (List Nat) := [[w13,w0,w1,w108,w5],[w169,w0,w1,w2,w5],[w170,w0,w1,w2,w5],[w13,w0,w1,w9,w103],[w13,w0,w87,w2,w5],[w13,w0,w138,w2,w5],[w13,w136,w0,w1,w5],[w171,w0,w1,w2,w103],[w171,w0,w1,w2,w82],[w0,w1,w172,w2,w5],[w81,w1,w8,w2,w5],[w81,w0,w6,w2,w82],[w173,w0,w1,w2,w5],[w89,w81,w1,w2,w5],[w0,w174,w1,w2,w5],[w0,w175,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 31 [2518546949217498112,2243057537420348171,21675777649024800]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_21 : List (List Nat) := [[w49,w81,w0,w1,w2],[w176,w0,w1,w2],[w177,w0,w1,w2,w5],[w0,w1,w2,w178,w5],[w0,w1,w2,w179,w5],[w50,w1,w2,w5,w59],[w0,w1,w180,w2,w5],[w83,w0,w1,w2],[w0,w6,w1,w181,w5],[w7,w0,w1,w181,w5],[w0,w182,w1,w181,w5],[w183,w0,w1,w181,w5],[w0,w6,w1,w28,w5],[w0,w1,w28,w18,w5],[w19,w0,w1,w28,w5],[w7,w0,w1,w28,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 29 [17370702737562222351,5526114667397406484,531155650705667083]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_22 : List (List Nat) := [[w126,w0,w1,w28,w2],[w97,w0,w1,w28,w2],[w97,w0,w1,w28],[w0,w184,w1,w28,w5],[w0,w1,w28,w185,w5],[w186,w0,w1,w28,w5],[w187,w0,w1,w28,w5],[w126,w0,w1,w28],[w0,w188,w1,w2,w5],[w0,w1,w2,w189,w5],[w190,w0,w1,w2,w5],[w191,w0,w1,w2,w5],[w88,w50,w1,w2,w5],[w88,w0,w1,w2,w86],[w88,w0,w87,w2],[w0,w6,w1,w62,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_22 : LevelN true s7_T 4 s7_d_4_22 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 62 [840559205906636303,13018292487092107103,17344497688658005168,12948046081718696821,15328213538036784643,17460207726510727423,1213085248080706]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_23 : List (List Nat) := [[w40,w0,w6,w1,w5],[w19,w40,w0,w1,w5],[w0,w1,w192,w2,w5],[w102,w1,w8,w2,w5],[w193,w0,w1,w2,w5],[w89,w102,w1,w2,w5],[w194,w0,w1,w2,w5],[w195,w0,w1,w2,w5],[w0,w8,w2,w18,w5],[w0,w8,w2,w5,w82],[w89,w0,w6,w2,w5],[w92,w0,w2,w5],[w0,w6,w9,w18,w5],[w80,w0,w6,w2,w5],[w0,w6,w9,w2,w82],[w0,w6,w1,w9,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_23 : LevelN true s7_T 4 s7_d_4_23 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 30 [5742355697696461553,12854107105664577301,17735727489586975996,556120570201537313]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_24 : List (List Nat) := [[w196,w0,w1,w2,w5],[w0,w1,w197,w2,w5],[w89,w0,w1,w2,w198],[w89,w0,w199,w1,w2],[w200,w0,w1,w2,w5],[w0,w1,w2,w201,w5],[w7,w0,w93,w2,w5],[w7,w0,w2,w36],[w19,w0,w50,w2,w5],[w19,w7,w0,w9,w5],[w109,w0,w50,w2,w5],[w7,w0,w94,w2,w5],[w0,w1,w202,w2,w5],[w203,w0,w1,w2,w5],[w0,w37,w1,w2,w5],[w204,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_24 : LevelN true s7_T 4 s7_d_4_24 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 31 [3396361955986158610,17706695944391561719,9582202189731929970,3946055759]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_25 : List (List Nat) := [[w80,w0,w1,w9,w2],[w0,w1,w2,w25,w5],[w0,w205,w1,w2,w5],[w206,w0,w1,w2,w5],[w207,w0,w1,w2,w5],[w0,w1,w2,w208,w5],[w0,w209,w1,w2,w5],[w64,w0,w125,w1,w2],[w52,w0,w1,w2,w5],[w0,w1,w210,w2,w5],[w58,w0,w1,w9,w2],[w47,w0,w1,w2],[w64,w0,w118,w1,w2],[w64,w0,w87,w2],[w0,w118,w211,w2,w5],[w212,w0,w118,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_25 : LevelN true s7_T 4 s7_d_4_25 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 43 [157978875147287339,1202694290181985090,13450580813741100827,13340670304196146869,12692]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_26 : List (List Nat) := [[w27,w0,w2,w5],[w0,w213,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_26 : LevelN true s7_T 4 s7_d_4_26 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 15 [7724556260711685905,148527858931]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := ((((s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2)) ++ (s7_d_4_3 ++ (s7_d_4_4 ++ s7_d_4_5))) ++ ((s7_d_4_6 ++ (s7_d_4_7 ++ s7_d_4_8)) ++ ((s7_d_4_9 ++ s7_d_4_10) ++ (s7_d_4_11 ++ s7_d_4_12)))) ++ (((s7_d_4_13 ++ (s7_d_4_14 ++ s7_d_4_15)) ++ ((s7_d_4_16 ++ s7_d_4_17) ++ (s7_d_4_18 ++ s7_d_4_19))) ++ ((s7_d_4_20 ++ (s7_d_4_21 ++ s7_d_4_22)) ++ ((s7_d_4_23 ++ s7_d_4_24) ++ (s7_d_4_25 ++ s7_d_4_26)))))
set_option maxRecDepth 16384 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 (LevelN_append s7_l_4_1 s7_l_4_2)) (LevelN_append s7_l_4_3 (LevelN_append s7_l_4_4 s7_l_4_5))) (LevelN_append (LevelN_append s7_l_4_6 (LevelN_append s7_l_4_7 s7_l_4_8)) (LevelN_append (LevelN_append s7_l_4_9 s7_l_4_10) (LevelN_append s7_l_4_11 s7_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s7_l_4_13 (LevelN_append s7_l_4_14 s7_l_4_15)) (LevelN_append (LevelN_append s7_l_4_16 s7_l_4_17) (LevelN_append s7_l_4_18 s7_l_4_19))) (LevelN_append (LevelN_append s7_l_4_20 (LevelN_append s7_l_4_21 s7_l_4_22)) (LevelN_append (LevelN_append s7_l_4_23 s7_l_4_24) (LevelN_append s7_l_4_25 s7_l_4_26)))))
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 418 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w12,w0,w2,w5],[w0,w1,w2,w95,w5],[w96,w0,w1,w2,w5],[w16,w0,w1,w9,w2,w5],[w16,w0,w1,w2,w5,w103],[w64,w16,w0,w1,w2,w5],[w97,w16,w0,w1,w2,w5],[w12,w0,w4,w2,w5],[w12,w4,w2,w5],[w0,w1,w4,w2,w11,w5],[w13,w0,w1,w4,w2,w5],[w0,w1,w4,w2,w5,w59],[w102,w0,w1,w4,w2,w5],[w0,w6,w4,w2,w5],[w19,w0,w4,w2,w5],[w0,w214,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 219 [6774333262685675536,235373394757030434,2441008460404429342,8200407320907469250,13549854205212363187,4423415559199474692,7895414706962968002,17401270189810257584,6780136253678498048,17375205033148963916,17442760288748250640,1345436035151859041,2383003514328728850,2382722107932963771,1234038802986965288,17376892399746253345,284309595549794689,1091649778]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w109,w0,w4,w2,w5],[w0,w1,w29,w2,w5],[w21,w0,w1,w2,w5],[w0,w1,w4,w9,w2,w5],[w0,w1,w4,w2,w5,w103],[w64,w0,w1,w4,w2,w5],[w97,w0,w1,w4,w2,w5],[w0,w4,w2,w11,w5],[w13,w0,w4,w2,w5],[w0,w4,w2,w5,w59],[w102,w0,w4,w2,w5],[w0,w29,w4,w2,w5],[w21,w0,w4,w2,w5],[w0,w111,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 299 [1517468154469556432,2314987721264787745,1189496763218718991,3765872821471289105,1585268237636542237,17726433473800200977,1302186959599376114,1322993624760269179,10804489024624270610,6595181213990916384,1239071701114026271,851709104592766015,81519844232655037,1300372098167828720,4577415912798293953,9507111802367381399,9223560096553958239,17924873120167575424,941569531396982993,11672116376276415481,707115298654783488,9876709371932383186,17307317910914535832,15274258435243229379,1157411880348214264,15058927820226650077,1121829050691751856,40619361648652190]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w114,w0,w4,w2,w5],[w0,w4,w9,w2,w5],[w0,w4,w2,w5,w103],[w64,w0,w4,w2,w5],[w97,w0,w4,w2,w5],[w0,w4,w2,w5],[w0,w1,w2,w14,w5],[w0,w1,w119,w2,w5],[w17,w0,w1,w9,w2,w5],[w17,w0,w1,w2,w5,w103],[w64,w17,w0,w1,w2,w5],[w97,w17,w0,w1,w2,w5],[w0,w1,w2,w30,w5],[w0,w24,w1,w2,w5],[w0,w1,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 270 [1382480907385970896,9300357581847363905,17802606271624130591,9906543000108670864,9259882164827769240,2663884660219772880,3422885841084137857,10972159677571806452,13317421446411502728,1842136414269143173,8951353437000497425,3425271163396356895,686963738351304837,235372531199238494,3396263068202951006,3972721462576738455,15415902128279847944,7575339793659221120,16289537555889506095,235368219589746785,16568924391055737089,3341428224337904145,6857612403436304882,8011383960871826111,31213432353]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_3 : List (List Nat) := [[w0,w31,w1,w2],[w12,w0,w1,w2,w11,w5],[w12,w13,w0,w1,w2,w5],[w12,w0,w1,w2,w5,w59],[w12,w102,w0,w1,w2,w5],[w12,w0,w2,w18,w5],[w7,w12,w0,w2,w5],[w12,w0,w2,w5,w82],[w126,w12,w0,w2,w5],[w12,w0,w1,w9,w2,w5],[w12,w0,w1,w2,w5,w103],[w64,w12,w0,w1,w2,w5],[w97,w12,w0,w1,w2,w5],[w12,w0,w2,w30,w5],[w12,w0,w24,w2,w5],[w12,w0,w2,w5,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 291 [8015037511965555539,6004180271098164146,8067619432121197026,5699851928006110898,8018362342002591482,1302291336368751557,2382609953592906258,3540707821234499167,1446236108944970049,2383003916362211603,73230851648922527,2710904510031001647,11463524793008980497,8012945122564051479,9940785176966651687,16079017541039628576,11466482588907327376,2841567702924993098,15863863107117005727,17901565127071822306,13993883756292739222,18045679796472131374,15491378933864080054,3594619013091836706,17298580105495522095,17603619899996860290,8921]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_4 : List (List Nat) := [[w12,w0,w2,w26],[w12,w0,w31,w2,w5],[w12,w0,w31,w2],[w12,w0,w2,w11,w5],[w12,w13,w0,w2,w5],[w12,w0,w2,w5,w59],[w12,w102,w0,w2,w5],[w12,w0,w9,w2,w5],[w12,w0,w2,w5,w103],[w64,w12,w0,w2,w5],[w97,w12,w0,w2,w5],[w0,w65,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 283 [13488037578152238370,1005502003292084210,10541534695549624107,1194280883028435506,2355171083129923571,17448864855266393906,9167978304684286642,16950127513360135093,1726038784529630960,8643849166662927743,2243712053104078848,18347619773728407843,6553945765268758375,17429020651220593396,2485776625820192679,5706115568033672993,9435605028091690829,4431313557831858962,17509998694831753391,285682986742533351,5730816245072084863,14065837794412188923,296018157992670341,4892300692983579652,4796054656552026931,16714063232637354800,3741081369388732227,17977300175478779938,17650515395302912775,861470903540760067,447]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_5 : List (List Nat) := [[w66,w0,w2,w5],[w13,w0,w1,w2,w5],[w70,w1,w2,w11,w5],[w70,w0,w6,w1,w2,w5],[w70,w0,w1,w2,w18,w5],[w19,w70,w0,w1,w2,w5],[w7,w70,w0,w1,w2,w5],[w70,w0,w214,w1,w2,w5],[w70,w0,w1,w2,w5,w82],[w109,w70,w0,w1,w2,w5],[w126,w70,w0,w1,w2,w5],[w70,w0,w1,w9,w2,w5],[w70,w0,w1,w2,w5,w103],[w64,w70,w0,w1,w2,w5],[w97,w70,w0,w1,w2,w5],[w13,w0,w1,w2,w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 147 [17694409795995313120,6858984505066622824,12683825423020148544,1582602909311303856,1323787325810937856,13788883785937730546,1581344736928727574,300370226305764848,17356600005861891841,10083582590448701475,8082821752745499071,6409905445975558960,13766306711243125787,18284557297744374000,15632943228904771355,335805]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_6 : List (List Nat) := [[w13,w1,w2,w11,w5],[w0,w1,w2,w11,w5,w59],[w102,w0,w1,w2,w11,w5],[w0,w6,w1,w2,w11,w5],[w7,w0,w1,w2,w11,w5],[w0,w215,w1,w2,w11,w5],[w216,w0,w1,w2,w11,w5],[w0,w214,w1,w2,w11,w5],[w0,w1,w2,w11,w5,w82],[w109,w0,w1,w2,w11,w5],[w126,w0,w1,w2,w11,w5],[w0,w1,w9,w2,w11,w5],[w0,w1,w9,w11,w5],[w64,w0,w1,w2,w11,w5],[w97,w0,w1,w11,w5],[w0,w1,w2,w217,w11,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 132 [17745853856352891616,4923655057284448119,10061594846105296739,6872525956939112307,134868458799501841,16088380700624679207,2158925174041287169,134847198909326016,6877994919335649550,9797316244976770548,13816916027329415936,10044230473130834104,8360475749551051231,12277016542309824000,3729651353158]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_7 : List (List Nat) := [[w218,w0,w1,w2,w11,w5],[w0,w146,w2,w5],[w0,w147,w2,w5],[w0,w1,w2,w11,w5],[w0,w1,w2,w148],[w0,w1,w2,w149],[w150,w13,w1,w2,w5],[w150,w0,w6,w1,w2,w5],[w150,w7,w0,w1,w2,w5],[w150,w0,w214,w1,w2,w5],[w150,w0,w1,w2,w5,w82],[w109,w150,w0,w1,w2,w5],[w150,w126,w0,w1,w2,w5],[w150,w0,w1,w9,w2,w5],[w64,w150,w0,w1,w2,w5],[w157,w13,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 153 [2158879802659322032,17717932818100516401,445300427340534045,16155611880193335590,4933713042978446843,17755742659085288567,2157282853003698461,1287781029570449329,16076995665469709820,17947371666974840321,17875313730181264908,3972491539781820701,2157244141301421089,17317502764483281442,369822072292000285,5845095149484514806,16069157876973834719,14920935001768719377,16109971768615085298,54639109924137505]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_8 : List (List Nat) := [[w13,w0,w1,w10,w2,w5],[w160,w13,w0,w1,w2,w5],[w13,w20,w0,w1,w2,w5],[w161,w13,w0,w1,w2,w5],[w13,w0,w1,w2,w5,w22],[w13,w0,w1,w2,w22],[w0,w1,w2,w22],[w162,w13,w0,w1,w2,w5],[w13,w0,w32,w1,w2,w5],[w13,w0,w32,w1,w2],[w0,w32,w1,w2],[w13,w0,w1,w2,w5,w59],[w13,w102,w0,w1,w2,w5],[w13,w0,w6,w1,w2,w5],[w13,w0,w1,w2,w18,w5],[w19,w13,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 188 [2440900549115781599,2157279055910784814,2158123480877232403,16092238819580911939,2160653997521716785,2158079592485483411,16084041534542368691,2158123483813247777,6049752653168843603,18163544083127186607,13132322729217741597,6853130570225895153,17518437615696888240,8607582939539063263,17583733890176218948,16088016688174613533,17938084364015236417,18168048046586592655,12277689943788085789,15068475875511695167,11903218891741413855,18049008316550450595,6004236415741917912,18104997872976609759,14960096306915492893,4746573230693948920,17442459089559837951,932294571929363229,18032940618240802578,16073933238368853819,28791664705]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_9 : List (List Nat) := [[w7,w13,w0,w1,w2,w5],[w13,w0,w214,w1,w2,w5],[w13,w0,w1,w2,w5,w82],[w109,w13,w0,w1,w2,w5],[w126,w13,w0,w1,w2,w5],[w13,w0,w1,w9,w2,w5],[w13,w0,w1,w9,w5],[w13,w0,w1,w2,w5,w103],[w64,w13,w0,w1,w2,w5],[w97,w13,w0,w1,w2,w5],[w97,w13,w0,w1,w5],[w0,w219,w2,w5],[w220,w0,w2,w5],[w0,w1,w2,w221,w5],[w171,w0,w1,w2,w5],[w81,w0,w6,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 186 [17384421369517645825,3975217379431072797,17317780863514006546,5899580400720635165,14203787866006478633,2184772576632197599,5544898987220500175,8109652454323209712,17946575429785481280,14919190745385578676,863836571516854460,17424237889672130564,13130005148667600824,7358330936705806512,12305235024403711695,9089355006290566112,5086744571819488,3459346300967076659,2158315294941274591,7052359202439640406,2158192299051454982,134]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_10 : List (List Nat) := [[w81,w0,w1,w2,w18,w5],[w19,w81,w0,w1,w2,w5],[w7,w81,w0,w1,w2,w5],[w81,w0,w1,w2,w82],[w81,w0,w1,w2,w103],[w0,w6,w1,w2,w5,w59],[w0,w1,w2,w18,w5,w59],[w19,w0,w1,w2,w5,w59],[w7,w0,w1,w2,w5,w59],[w0,w1,w9,w2,w59],[w0,w1,w112,w2,w5],[w113,w0,w1,w2,w5],[w0,w222,w2,w5],[w0,w223,w2,w5],[w0,w1,w2,w181,w5],[w0,w1,w181,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 206 [11969987912158679073,17303171728119033911,12845476842219619869,13198737819565171378,2159250954403049954,8193281232736044246,4770241581829480927,1184973664990666226,8205302463478256660,18167275942445138178,8897762238182392020,15129355265115125060,2940621986885602175,2320765868792103201,3891117999077593366,5092133146041252415,3161689981246496839,7374395865298125694,3982431120655806943,2159026810153468740,499415009159]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_11 : List (List Nat) := [[w0,w1,w28,w2,w5],[w0,w1,w28,w5],[w88,w0,w6,w1,w2,w5],[w88,w0,w1,w2,w18,w5],[w88,w19,w0,w1,w2,w5],[w88,w7,w0,w1,w2,w5],[w88,w126,w0,w1,w2],[w88,w97,w0,w1,w2],[w0,w1,w2,w62,w5],[w40,w0,w1,w2,w5],[w102,w0,w6,w1,w2,w5],[w102,w0,w1,w2,w18,w5],[w19,w102,w0,w1,w2,w5],[w7,w102,w0,w1,w2,w5],[w64,w102,w0,w1,w2],[w0,w1,w8,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_11 : LevelN true s7_T 5 s7_d_5_11 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 257 [8205443200947661280,8205413874618801658,8592430342856978445,16210458334315017332,2890732075936652797,8395236871658242527,396843499613287540,13063097398218060306,9358199695070945820,17735492507832175430,2382553865046505245,685074664631202271,2572877220510649172,13006923313835991986,4272591856920183987,8205328324586757978,13267029138397928958,17786961501838656843,9358228355360551965,4613152995428930156,4900815868646588486,17712446356941943024,9358237302073055261,18267127614180299327,16069285332686735645,7166110541497709201,8219936361627419103,6582930266181213685,11021120402846854486,14997147148089160399,7574476612875330057,14028963858]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_12 : List (List Nat) := [[w0,w6,w2,w18,w5],[w0,w6,w2,w5,w82],[w0,w6,w1,w9,w2,w5],[w0,w6,w1,w2,w5,w103],[w64,w0,w6,w1,w2,w5],[w97,w0,w6,w1,w2,w5],[w89,w0,w1,w2,w5],[w0,w1,w9,w2,w18,w5],[w64,w0,w1,w2,w18,w5],[w0,w93,w1,w2,w5],[w0,w1,w2,w36],[w0,w1,w2,w104],[w19,w7,w0,w2,w5],[w19,w0,w1,w9,w2,w5],[w64,w19,w0,w1,w2,w5],[w0,w50,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_12 : LevelN true s7_T 5 s7_d_5_12 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 223 [8727397057719275999,11033239818675884561,13286145732468787990,17375769312900538140,3968254091826280733,10511323593698303777,1237524385151655420,1594812058068926994,17510593490122191345,16236332205372406045,2962799428146442737,1881934624219173343,18168125302496949115,1225577237200658978,3526920636324856880,4931531611907551778,8378698774429511207,2159026042468507426,17375825477242278677,18073527099328530717,16078155929666865693,7646535416012564129,10322799970014076406,1195738628196613370,1388289561255485201,8391813865951]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_13 : List (List Nat) := [[w109,w7,w0,w2,w5],[w7,w0,w1,w9,w2,w5],[w7,w0,w1,w2,w5,w103],[w64,w7,w0,w1,w2,w5],[w97,w7,w0,w1,w2,w5],[w0,w1,w105,w2,w5],[w0,w1,w2,w106,w5],[w107,w0,w1,w2,w5],[w80,w0,w1,w2,w5],[w0,w1,w9,w2,w82],[w0,w1,w124,w2,w5],[w49,w0,w1,w2,w5],[w0,w94,w1,w2,w5],[w0,w1,w2,w38,w5],[w0,w1,w108,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_13 : LevelN true s7_T 5 s7_d_5_13 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 285 [11664060415501000466,16078192760119697687,1306362652028024481,12853868798823584801,2882902973916327471,4544133866396951007,1302141356305571872,14968309228488438562,2598317779994087946,1225123070565557534,2481705624718266113,2159405115472151218,3578424326735801189,3110693181756939761,2534860146506268607,13237561667635191283,13614639087847338343,2465124332904972767,1598232989406266435,16097447348705325841,8386231817230743889,16118415992149582372,2157822356056458017,11664076817531102731,435813283813128488,6998912843020087775,2157264968688550946,15356707389384224811,1199641070801426]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_14 : List (List Nat) := [[w0,w125,w1,w2,w5],[w0,w1,w2,w86,w5],[w0,w3,w1,w2,w5],[w64,w126,w0,w1,w2],[w0,w1,w2,w57,w5],[w0,w1,w9,w2,w103],[w58,w0,w1,w2,w5],[w0,w46,w1,w2,w5],[w64,w97,w0,w1,w2],[w0,w118,w1,w2,w5],[w0,w87,w2,w5],[w0,w138,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_14 : LevelN true s7_T 5 s7_d_5_14 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 278 [5917164769434072033,17296407594225873723,265750168616712989,10085423326775170066,1910053276131198470,17304065766855095646,17996236715965049629,3823857642483311133,12817019286635371379,17993973274348111284,14964318686154817300,3459613367165132340,16104818811000999820,6073024618218518449,5773916281397517815,12681481249067659267,17589725021202258427,17969154655170034461,4935096090136239924,6302510877258359058,6168557045112418783,17667414998192873307,4195779230892504052,2507130538783612402,12817054367021860672,16097778208553774617,6778964302932291937,12817000700007372115,5991509298503426606,14314496565]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := (((s7_d_5_0 ++ (s7_d_5_1 ++ s7_d_5_2)) ++ ((s7_d_5_3 ++ s7_d_5_4) ++ (s7_d_5_5 ++ s7_d_5_6))) ++ (((s7_d_5_7 ++ s7_d_5_8) ++ (s7_d_5_9 ++ s7_d_5_10)) ++ ((s7_d_5_11 ++ s7_d_5_12) ++ (s7_d_5_13 ++ s7_d_5_14))))
set_option maxRecDepth 16384 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 (LevelN_append s7_l_5_1 s7_l_5_2)) (LevelN_append (LevelN_append s7_l_5_3 s7_l_5_4) (LevelN_append s7_l_5_5 s7_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_7 s7_l_5_8) (LevelN_append s7_l_5_9 s7_l_5_10)) (LevelN_append (LevelN_append s7_l_5_11 s7_l_5_12) (LevelN_append s7_l_5_13 s7_l_5_14))))
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 228 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := [[w16,w0,w1,w2,w5],[w0,w1,w4,w2,w5],[w0,w4,w2,w5],[w17,w0,w1,w2,w5],[w12,w0,w1,w2,w5],[w12,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 234 [4395515160473314016,1341510839856820224,48585886267478546,990811832740220929,1291143312186921196,1232773612458546113,8147382334362030461,14761599446216887313,17442169572918563056,8210397411547927026,292473254151436319,31525283022507264,17658436111989727312,2458965469980204384,9653217463023837759,919222576023032290,2237110630138376208,1085980836404990506,8355935788560486951,17475077340060698639,13977272368403378869,12749888391209865712,1039362350623]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w70,w0,w1,w2,w5],[w0,w1,w2,w11,w5],[w150,w0,w1,w2,w5],[w13,w0,w1,w2,w5],[w81,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 222 [55153831124604128,4566092569875844415,15058928794417978894,17523489590032399887,17298605173126549249,18269978767320227749,17595284807751647116,17465348938345178676,152860661945397588,10733912955943333632,16165238208369941855,5692596048858554132,261017329783479818,1654615943467196318,7142523141870776943,17474804725614142495,3386709505106112870,10439193266543304537,13878394176748953469,15618494774559924734,3439044403156873231,14338176601604196090,17329841463801085295,1053583790535712713,4255321106447987230,404766515327266816,5996526067470466846,23452236526081151]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_2 : List (List Nat) := [[w0,w1,w2,w5,w59],[w88,w0,w1,w2,w5],[w102,w0,w1,w2,w5],[w0,w6,w1,w2,w5],[w0,w1,w2,w18,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_2 : LevelN true s7_T 6 s7_d_6_2 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 227 [166364079618315728,9176069831157353119,4702449897250433782,5151965640971473266,16183669309589911367,16171007544498892577,5718973873647483633,17674171919169996027,5924298220850595271,9175302141537046833,12752539388562185742,17654204000900236016,3698931178129031066,2318138985784472917,8013294821737148706,11167606940144476912,1248097920328208930,17375673449339560335,14784788367346192168,17366180336374279999,1294780835869728762,7246119791606239631,292622673]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_3 : List (List Nat) := [[w19,w0,w1,w2,w5],[w7,w0,w1,w2,w5],[w0,w214,w1,w2,w5],[w0,w1,w2,w5,w82],[w109,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_3 : LevelN true s7_T 6 s7_d_6_3 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 226 [1230083040782053890,1309409626445279714,790785696694673724,10312700127786365615,1159246953812402469,1662129726523773023,8017811481203447057,16499921550972004081,9867882602669077473,2575812843884048735,7133155498952565280,5472966690850927215,5841486617585119778,3418499166250406178,4920171352762049778,14623588147897893207,1545942551559754721,1302086608628019423,1005395640630112770,12763501850178757183,15489127141270823451,16222743148640752709,5522769]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_4 : List (List Nat) := [[w126,w0,w1,w2,w5],[w0,w1,w9,w2,w5],[w0,w1,w2,w5,w103],[w64,w0,w1,w2,w5],[w97,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_4 : LevelN true s7_T 6 s7_d_6_4 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 259 [11237572889925120257,18095232482938712337,17678100986820960240,14103291979429188551,4476388866620781762,17811511079933296464,5905696236214886260,10315760144907121973,6139999438158915827,11192383354975900533,140410106100064092,4644746416165519206,5863518442258133063,6669639124321989956,8420595526852076916,8594369090235606023,1512883190928993436,12633850795838797903,8383889930988804858,239640033611190100,16785290895088146677,12417892389932389651,6913579648747061116,6148284294359502700,3842456647426325887,1398742611]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := ((s7_d_6_0 ++ s7_d_6_1) ++ (s7_d_6_2 ++ (s7_d_6_3 ++ s7_d_6_4)))
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append (LevelN_append s7_l_6_0 s7_l_6_1) (LevelN_append s7_l_6_2 (LevelN_append s7_l_6_3 s7_l_6_4)))
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 26 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 26) (nx := s7_x_6) (decHints s7_P 26 [13595413565400751323,12338995934048083148,17854175221583412667,148250384]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 17367288658759319812
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,8,[2,1,3,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,8,[2,1,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,8,16,24,28,29,30],[0,3,6,9,10,12,13,14,17,20,21,25,26])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,256,65536,16777216,268435456,536870912,1073741824]
def s8_QM : List Nat := [1,8,64,512,1024,4096,8192,16384,131072,1048576,2097152,33554432,67108864]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0]]
def s8_d_8 : List (List Nat) := [[w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 22 [72075193975111681,2919301377]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 15625477333024561368
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [2,4,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 6944656592455360608
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [32,64]
def s10_QM : List Nat := [2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2]]
def s10_d_1 : List (List Nat) := [[w70,w6],[w7,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w70,w1,w2],[w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8946537173095054376
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[1,2,0],false),(17361641481138401520,3,[1,0,3],false),(14757395258967641292,3,[2,0,3],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1]],[3,5,10,12,14],[1,2,4,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,1024,4096,16384]
def s11_QM : List Nat := [2,4,16,64,128,256,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 7 7 127 5 7 128 270549121 34359738367 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,6,4,2,8,0,3,5,7,10,11,9]]
def s11_d_3 : List (List Nat) := [[w20,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [5]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w16,w0,w1,w2,w5],[w12,w0,w1,w2,w5],[w0,w6,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 7 [24389168]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 23 [2381052768370114840,8623554817]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 8507429509175211536
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(17361641481138401520,4,[3,0,1],true),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,9,10,12,13,14],[0,1,5,6,8,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,512,1024,4096,8192,16384]
def s12_QM : List Nat := [1,2,32,64,256,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 63 6 6 64 1090785345 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,3,4,2,5]]
def s12_d_3 : List (List Nat) := [[w0,w1,w111,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w1,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 5 [152577]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 26 [225498015375372625,2062173814832]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9182401349523763552
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18374966859414961920,6,[4,2,0,1],true) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(361700864190383365,3,[1,4,3],false),(47851476196393130,3,[1,2,4],false),(217020518514230019,3,[0,4,3],false),(17361376567555522560,4,[0,1,3],false),(18374966859414961920,6,[4,2,0,1],true),(71777214294589695,6,[2,0,1,4],false),(264913582878960,4,[0,1,3],false),(281470681808895,6,[0,1,3,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1)]),(5,[(1,0,3)]),(5,[]),(4,[]),(6,[]),(4,[(1,2,3)]),(7,[(1,0,1)]),(4,[(2,2,3)]),(5,[(2,1,2)]),(7,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[5,6,8,12,13,14,17,18,19,24,25,26,27,29,30],[0,2,3,4,7,9,10,15,16,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,256,4096,8192,16384,131072,262144,524288,16777216,33554432,67108864,134217728,536870912,1073741824]
def s13_QM : List Nat := [1,4,8,16,128,512,1024,32768,65536,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 14 14 1023 15 10 1024 (ofL [1127000493261825,1127000493261825,1049601]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,0,2,6,1,7,8,5,14,4,16,17,15,9,10,11],[12,21,22,24,23,18,19,13]]
def s13_d_4 : List (List Nat) := [[w0,w1,w225,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w16,w4,w2,w5,w224],[w0,w1,w29,w5,w224],[w0,w1,w4,w2,w5,w226],[w70,w0,w1,w5,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 34 [3319753126352970049,76878952667873554,2232594]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 4 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w16,w0,w1,w2,w5,w224],[w0,w1,w4,w2,w5,w224],[w17,w0,w1,w2,w5,w224],[w70,w0,w1,w2,w5,w224],[w7,w0,w1,w2,w5,w224],[w0,w1,w2,w5,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 4) (nx := s13_x_5) (decHints s13_P 184 [3680941810806497553,2382723190504906758,12773381851318510104,7220190860104696833,5648275963118598,1231171974161846577,2387189352029167122,6945360085364577025,49541932867649554,7124753241115467280,2423218220531114336,12889433084690038960,3624502121602566]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 6 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 6) (nx := s13_x_6) (decHints s13_P 46 [3833560540131336632,3833595726917535283,52635833586419251,3146699]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 10416984888683040912
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [16,128]
def s14_QM : List Nat := [1,8,32,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 2 4 16 17 255 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,2,1]]
def s14_d_1 : List (List Nat) := [[w7,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w70,w1,w2],[w7,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 2 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18343441180979691152
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false),(17361641481138401520,4,[3,0,1],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,7,9,10,11,12,13,14],[0,3,5,6,8])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,128,512,1024,2048,4096,8192,16384]
def s15_QM : List Nat := [1,8,32,64,256]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 31 8 5 32 35468117025 1099511627775 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,0,1,2,4]]
def s15_d_3 : List (List Nat) := [[w114,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 3 [1057]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 22 [217053632678408513,31466275]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 6161018299921487232
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[7,8,10,14],[0,2,3,4,5,6,9,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,256,1024,16384]
def s16_QM : List Nat := [1,4,8,16,32,64,512,2048,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 4 9 512 134480385 68719476735 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 8629028554568398784
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,1024,4096,16384]
def s17_QM : List Nat := [2,4,8,16,2048,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 6 6 64 1090785345 68719476735 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 8608279945513713920
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (280375465148160,4,[1,2,0],true) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (13889313184910721216,3,[0,4,3],false) := mkSlice (w := 6) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (14699973487531969536,3,[0,4,2],false) := mkSlice (w := 10) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (18374966859414961920,8,[4,2,1,0],true) := mkSlice (w := 8) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_14 : SliceProp true s18_R s18_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_15 : SliceProp true s18_R s18_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_16 : SliceProp true s18_R s18_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_17 : SliceProp true s18_R s18_T (1080880403494997760,4,[4,0,1],true) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_18 : SliceProp true s18_R s18_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_19 : SliceProp true s18_R s18_T (6124988953138320640,4,[4,1,2],true) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(1229782938247303441,3,[2,4,3],false),(11574427654092267680,4,[1,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(361700864190383365,3,[1,4,3],false),(93823560602965,4,[1,2,3],false),(280375465148160,4,[1,2,0],true),(217020518514230019,3,[0,4,3],false),(12297829382473034410,5,[1,2,3,4],false),(13889313184910721216,3,[0,4,3],false),(1085102592571150095,6,[0,1,3,4],false),(14699973487531969536,3,[0,4,2],false),(71776119077928960,4,[0,1,2],false),(18374966859414961920,8,[4,2,1,0],true),(1085086035472220160,4,[0,1,3],false),(4222189076152335,4,[0,1,4],false),(12249977906276641280,4,[1,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(1080880403494997760,4,[4,0,1],true),(17294086455919964160,4,[0,1,4],false),(6124988953138320640,4,[4,1,2],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_19
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(1,0,2)]),(6,[]),(7,[]),(5,[(1,1,2)]),(8,[]),(9,[]),(7,[(0,0,1)]),(10,[]),(11,[(1,0,2)]),(9,[(1,0,1),(0,4,3)]),(12,[]),(5,[]),(13,[]),(1,[(0,0,1)]),(7,[(2,0,1)]),(5,[(3,0,2),(1,3,1)]),(14,[(3,0,2)]),(2,[(1,0,1),(2,4,3)]),(2,[(3,0,3)]),(15,[]),(11,[(1,1,2)]),(13,[(1,1,2)]),(16,[(2,2,3)]),(14,[]),(17,[]),(18,[]),(2,[(0,0,1)]),(18,[(0,0,1)]),(16,[]),(19,[(1,0,1)]),(19,[(1,0,2)]),(15,[(0,0,1)]),(2,[(1,0,1)]),(11,[]),(9,[(1,0,1)]),(15,[(2,1,2)]),(19,[]),(12,[(3,2,3),(3,0,1)]),(12,[(1,1,2),(3,0,1)]),(12,[(3,1,2)]),(19,[(3,0,2)]),(12,[(1,1,3),(0,4,2)]),(12,[(1,1,3),(3,1,2)]),(13,[(3,1,2)]),(14,[(0,1,2)]),(14,[(3,1,2)]),(14,[(0,0,2)]),(18,[(3,0,1)]),(13,[(1,0,2)]),(12,[(2,0,3),(3,4,2)]),(12,[(0,2,3),(1,2,3)]),(12,[(0,2,3),(1,1,3)]),(12,[(0,1,2)]),(12,[(0,2,3),(0,1,2)]),(12,[(0,2,3),(1,1,2)]),(12,[(0,2,3),(3,1,2)]),(12,[(0,2,3),(2,1,2)]),(12,[(2,2,3),(1,0,2)]),(12,[(0,2,3),(1,0,2)]),(12,[(0,2,3),(3,0,2)]),(12,[(0,2,3),(1,0,1)]),(12,[(0,2,3),(3,0,1)]),(12,[(0,0,3),(1,2,3)]),(12,[(3,0,2),(1,4,3)]),(12,[(1,2,3),(0,0,2)]),(12,[(1,2,3),(3,0,2)]),(12,[(1,1,3),(2,4,2)]),(12,[(2,0,3),(1,4,2)]),(12,[(1,2,3),(0,0,1)]),(12,[(1,2,3),(3,0,1)]),(12,[(3,2,3),(1,4,1)]),(12,[(3,2,3),(2,2,3)]),(12,[(3,2,3),(2,0,3)]),(12,[(0,1,2),(1,1,2)]),(12,[(3,2,3),(3,1,2)]),(12,[(1,0,2)]),(12,[(3,2,3),(3,0,2)]),(12,[(2,0,2),(3,0,2)]),(12,[(1,0,1),(0,4,2)]),(12,[(3,2,3),(1,0,1)]),(12,[(3,0,1)]),(12,[(3,1,3),(2,2,3)]),(12,[(2,2,3),(0,1,2)]),(12,[(2,2,3),(2,1,2)]),(12,[(2,2,3),(0,0,2)]),(12,[(2,2,3),(3,0,2)]),(12,[(2,2,3),(2,0,2)]),(12,[(2,2,3),(0,0,1)]),(12,[(2,2,3),(3,0,1)]),(12,[(0,0,3),(1,1,3)]),(12,[(1,1,3),(0,1,2)]),(12,[(0,0,2),(1,1,3)]),(12,[(2,0,2),(1,1,3)]),(12,[(1,1,3),(3,0,1)]),(12,[(3,1,3),(1,4,2)]),(12,[(3,1,3),(3,4,2)]),(12,[(3,1,3),(2,0,3)]),(12,[(2,1,3),(1,4,2)]),(12,[(2,1,3),(0,0,2)]),(12,[(2,0,2),(2,1,3)]),(12,[(0,0,3),(1,4,2)]),(12,[(0,0,3),(3,4,2)]),(12,[(0,0,3),(1,4,1)]),(12,[(0,0,3),(1,1,2)]),(12,[(2,1,2),(0,0,3)]),(12,[(0,1,2),(1,4,3)]),(12,[(0,0,2),(1,1,2)]),(12,[(0,0,2),(1,4,1)]),(12,[(1,0,1),(2,4,2)]),(12,[(3,1,2),(1,4,0)]),(12,[(2,1,2),(3,1,2)]),(12,[(3,1,2),(0,0,2)]),(12,[(3,1,2),(2,0,2)]),(12,[(2,1,2),(1,4,3)]),(12,[(2,1,2),(0,0,2)]),(12,[(0,0,2),(1,0,2)]),(12,[(0,0,2),(3,4,1)]),(12,[(0,0,1),(1,4,2)]),(12,[(3,0,1),(3,4,3)]),(12,[(3,0,1),(3,4,2)]),(12,[(2,0,1),(1,4,2)]),(12,[(2,2,3)]),(12,[(0,2,3)]),(12,[(1,2,3)]),(12,[(3,2,3)]),(12,[(0,1,3)]),(12,[(1,1,3)]),(12,[(3,1,3)]),(12,[(2,1,3)]),(12,[(0,0,3)]),(12,[(2,0,3)]),(12,[(1,0,3)]),(12,[(3,0,3)]),(12,[(1,1,2)]),(12,[(2,1,2)]),(12,[(0,0,2)]),(12,[(3,0,2)]),(12,[(2,0,2)]),(12,[(0,0,1)]),(12,[(2,0,1)]),(12,[(1,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[8,14,15,17,18,20,21,22,24,25,26,28,29,30],[0,1,2,3,4,5,6,7,9,10,11,12,13,16,19,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [256,16384,32768,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s18_QM : List Nat := [1,2,4,8,16,32,64,128,512,1024,2048,4096,8192,65536,524288,8388608,134217728,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 146 146 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[17,0,10,9,2,7,16,4,3,1,38,6,33,13,15,28],[31,12,24,30,44,25,36,46,23,57,19,37,41,18,83,29],[39,47,82,78,80,146,149,11,140,152,166,42,112,138,142,147],[148,150,153,154,159,168,62,71,131,151,162,167,172,182,229,85],[126,128,135,8,21,158,160,161,175,195,202,203,216,217,232,49],[263,267,58,144,5,155,156,157,165,177,184,185,188,190,191,201],[210,214,215,225,227,235,248,250,251,283,54,351,110,163,169,170],[171,179,180,181,183,189,193,194,196,197,199,200,204,205,206,207],[208,209,211,212,228,233,241,249,252,255,257,264,266,274,275,278],[284,286,72,294,303,306,352,127,129,134,22,164,174,176,178,186],[187,40,192,198,43,218,219,220,221,223,224,231,236,237,240,242],[243,244,245,246,50,254,256,258,259,260,261,262,265,268,269,273],[276,277,279,280,281,282,285,287,68,295,296,298,299,95,331,332],[342,353,363,382,113,120,173,35,213,45,226,230,234,238,239,247],[253,271,289,292,297,94,300,301,310,313,316,317,318,319,96,327],[329,343,344,347,358,364,365,369,376,380,388,390,398,471,494,124],[132,136,141,145,14,27,34,222,51,270,272]]
def s18_d_4_0 : List (List Nat) := [[w227,w6,w228,w5,w224],[w227,w229,w4,w2,w224],[w227,w4,w2,w5,w230],[w227,w1,w104,w11,w224],[w227,w1,w11,w5,w231],[w232,w1,w14,w5,w224],[w216,w233,w1,w5,w224],[w216,w234,w235,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [1]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w0,w236,w237,w1,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 s18_l_4_1)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 9 = s18_d_4.length := rfl
def s18_d_5_0 : List (List Nat) := [[w227,w6,w4,w2,w5,w224],[w7,w227,w4,w2,w5,w224],[w238,w227,w4,w2,w5],[w227,w1,w2,w228,w5,w224],[w21,w227,w1,w2,w5,w224],[w227,w6,w1,w11,w5,w224],[w19,w227,w1,w11,w5,w224],[w216,w227,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 33 [9300339525112076993,6055946958651757041,2323366245870609]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w239,w227,w1,w11,w5],[w227,w1,w8,w2,w5,w224],[w227,w0,w6,w18,w5,w224],[w227,w93,w1,w2,w5,w224],[w227,w0,w1,w2,w104,w224],[w227,w0,w1,w2,w5,w231],[w227,w50,w1,w2,w5,w224],[w227,w0,w1,w229,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 20 [1929805088881643896,5326353841173]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w227,w0,w1,w2,w5,w230],[w240,w241,w1,w2,w5,w224],[w240,w1,w2,w5,w224,w242],[w243,w240,w1,w2,w5,w224],[w16,w6,w228,w5,w224],[w16,w229,w4,w2,w224],[w16,w4,w2,w5,w224,w230],[w16,w4,w2,w244,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 22 [9453393249973645661,160500196527491]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w245,w1,w2,w5,w224],[w16,w1,w104,w11,w224],[w16,w1,w11,w5,w224,w231],[w16,w1,w11,w246,w5,w224],[w247,w0,w1,w2,w5,w224],[w16,w0,w18,w5,w224,w248],[w249,w16,w0,w18,w5,w224],[w16,w93,w2,w5,w224,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 21 [1373897723126942481,56628949619132]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w251,w0,w1,w2,w5,w224],[w252,w1,w4,w2,w5,w224],[w253,w1,w229,w4,w2,w224],[w254,w1,w4,w2,w5,w224],[w239,w253,w1,w228,w5,w224],[w255,w4,w2,w5,w224,w250],[w256,w0,w1,w5,w224],[w0,w257,w229,w4,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 13 [36904837491954817]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w0,w1,w229,w258,w2,w224],[w0,w1,w2,w259,w5,w224],[w260,w0,w1,w2,w228,w224],[w261,w0,w1,w2,w5,w224],[w0,w1,w2,w262,w5,w224],[w0,w1,w229,w14,w224],[w0,w1,w14,w5,w224,w230],[w243,w12,w1,w14,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 27 [7289985967075830635,14425964963124224043,86182460226]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_6 : List (List Nat) := [[w255,w1,w14,w5,w224],[w234,w214,w1,w14,w5,w224],[w126,w234,w1,w14,w5,w224],[w0,w1,w263,w14,w224],[w0,w1,w14,w5,w224,w264],[w0,w1,w14,w244,w5,w224],[w238,w265,w0,w1,w14,w5],[w0,w6,w266,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_6 : LevelN true s18_T 5 s18_d_5_6 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 23 [8579710293267661841,4125213886968217305]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_7 : List (List Nat) := [[w0,w1,w267,w2,w5,w224],[w0,w1,w266,w2,w104,w224],[w0,w1,w266,w2,w5,w231],[w50,w1,w266,w2,w5,w224],[w0,w1,w2,w268,w5,w224],[w0,w1,w229,w266,w2,w224],[w240,w1,w2,w5,w224,w269],[w17,w270,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_7 : LevelN true s18_T 5 s18_d_5_7 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 4 [9500963]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_8 : List (List Nat) := [[w17,w234,w1,w229,w2,w224],[w271,w0,w1,w18,w5,w224],[w272,w0,w1,w2,w5,w224],[w0,w1,w273,w2,w5,w224],[w274,w6,w1,w11,w5,w224],[w216,w274,w1,w2,w5,w224],[w0,w275,w1,w2,w5,w224],[w0,w274,w1,w229,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_8 : LevelN true s18_T 5 s18_d_5_8 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 8 [61695104968764459]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_9 : List (List Nat) := [[w0,w274,w1,w2,w5,w230],[w276,w1,w11,w5,w224],[w277,w12,w0,w229,w2,w224],[w277,w12,w0,w2,w5,w230],[w97,w278,w1,w11,w5,w224],[w278,w1,w11,w5,w224,w226],[w279,w1,w11,w5,w224],[w253,w1,w104,w11,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_9 : LevelN true s18_T 5 s18_d_5_9 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 26 [1459765581850354244,18876803717137]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_10 : List (List Nat) := [[w97,w216,w253,w1,w5,w224],[w216,w253,w1,w5,w224,w226],[w233,w1,w11,w5,w224],[w216,w234,w6,w1,w5,w224],[w216,w280,w1,w2,w5,w224],[w216,w234,w1,w263,w2,w224],[w239,w216,w234,w1,w5,w224],[w234,w235,w1,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_10 : LevelN true s18_T 5 s18_d_5_10 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 26 [10754752904671915008,3130309461590944891,2000]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_11 : List (List Nat) := [[w0,w281,w1,w11,w224],[w216,w0,w1,w104,w224],[w216,w0,w1,w5,w224,w231],[w50,w1,w282,w2,w5,w224],[w0,w1,w263,w282,w2,w224],[w0,w1,w2,w283,w224,w264],[w216,w260,w0,w1,w2,w224],[w216,w0,w235,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_11 : LevelN true s18_T 5 s18_d_5_11 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 47 [3680304635810691123,9422147865780916961,1263286187115853368,71633]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_12 : List (List Nat) := [[w216,w0,w1,w246,w5,w224],[w97,w284,w0,w1,w5,w224],[w285,w0,w1,w11,w224],[w255,w146,w2,w5,w224],[w0,w1,w10,w104,w224],[w0,w286,w10,w5,w224],[w277,w13,w0,w1,w104,w224],[w97,w0,w1,w287,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_12 : LevelN true s18_T 5 s18_d_5_12 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 32 [16225080438705299810,76898826112554049,11674384]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_13 : List (List Nat) := [[w288,w1,w289,w2,w5,w224],[w290,w278,w0,w2,w5,w224],[w0,w1,w229,w291,w224],[w0,w1,w292,w291,w224],[w97,w0,w252,w1,w5,w224],[w0,w235,w293,w2,w5,w224],[w89,w0,w1,w5,w224,w248],[w277,w89,w0,w6,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_13 : LevelN true s18_T 5 s18_d_5_13 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 6 [19282725]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_14 : List (List Nat) := [[w0,w236,w1,w18,w224],[w92,w0,w1,w294,w224],[w92,w0,w236,w1,w224],[w92,w0,w237,w1,w5,w224],[w295,w0,w1,w2,w5,w224],[w296,w0,w1,w18,w5,w224],[w285,w0,w1,w18,w224],[w297,w0,w1,w18,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_14 : LevelN true s18_T 5 s18_d_5_14 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 35 [12336392072898229003,3657944403700562611,797439008189920947,14727887]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_15 : List (List Nat) := [[w7,w0,w1,w104,w298,w224],[w92,w0,w1,w104,w224],[w50,w1,w104,w224],[w92,w0,w1,w298,w5,w224],[w92,w0,w1,w36,w224],[w299,w50,w257,w1,w2,w5],[w97,w50,w257,w1,w5,w224],[w50,w286,w1,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_15 : LevelN true s18_T 5 s18_d_5_15 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 41 [1375261529870638617,12919792904774554387,221277883340993718,0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_16 : List (List Nat) := [[w0,w1,w229,w300,w224],[w301,w0,w1,w300,w5],[w302,w303,w1,w304,w5,w224],[w302,w301,w0,w1,w5],[w260,w301,w0,w1,w2],[w301,w305,w0,w1,w2,w5],[w301,w0,w1,w2,w306],[w301,w0,w307,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_16 : LevelN true s18_T 5 s18_d_5_16 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 5 [1809]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_17 : List (List Nat) := [[w308,w301,w0,w1,w2,w5],[w277,w301,w309,w1,w2,w5],[w301,w309,w1,w2,w5],[w310,w1,w311,w312,w5,w224],[w310,w1,w2,w313,w314,w224],[w301,w310,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_17 : LevelN true s18_T 5 s18_d_5_17 := levelStep_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 11 [299140490899456]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_d_5 : List (List Nat) := ((((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3)) ++ ((s18_d_5_4 ++ s18_d_5_5) ++ (s18_d_5_6 ++ (s18_d_5_7 ++ s18_d_5_8)))) ++ (((s18_d_5_9 ++ s18_d_5_10) ++ (s18_d_5_11 ++ s18_d_5_12)) ++ ((s18_d_5_13 ++ s18_d_5_14) ++ (s18_d_5_15 ++ (s18_d_5_16 ++ s18_d_5_17)))))
set_option maxRecDepth 16384 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3)) (LevelN_append (LevelN_append s18_l_5_4 s18_l_5_5) (LevelN_append s18_l_5_6 (LevelN_append s18_l_5_7 s18_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s18_l_5_9 s18_l_5_10) (LevelN_append s18_l_5_11 s18_l_5_12)) (LevelN_append (LevelN_append s18_l_5_13 s18_l_5_14) (LevelN_append s18_l_5_15 (LevelN_append s18_l_5_16 s18_l_5_17)))))
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 142 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w0,w6,w1,w95,w5,w224],[w239,w0,w1,w95,w5,w224],[w227,w1,w4,w2,w5,w224],[w227,w1,w2,w11,w5,w224],[w227,w0,w6,w1,w2,w5,w224],[w227,w0,w1,w2,w18,w5,w224],[w19,w227,w0,w1,w2,w5,w224],[w7,w227,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 142 [9521193664212181572,7053256640799249480,13971311002782151526,14255888542135874778,8238651583579100891,13221931806808639527,9860498927596401728,15763902657315999608,13884604398773072158,73477478831300427,2444353564021509151,2553501472414299689,2125]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w238,w227,w0,w1,w2,w5],[w239,w227,w0,w1,w2,w5],[w240,w1,w4,w2,w5,w224],[w240,w1,w2,w5,w224],[w16,w6,w4,w2,w5,w224],[w7,w16,w4,w2,w5,w224],[w16,w4,w2,w5,w224,w250],[w238,w16,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 197 [6923747938762036321,9322744869952016656,807889146873153606,1433383284448483464,1519143612922926151,7714860986205017365,3544668743234823153,808168203681345841,16551025891667307379,2288691946695236288,7724576821340227633,9444915762414931983,3765311875226761267,17402438191684859571,293970963935539]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w16,w1,w2,w228,w5,w224],[w21,w16,w1,w2,w5,w224],[w315,w1,w2,w11,w5,w224],[w16,w6,w1,w11,w5,w224],[w19,w16,w1,w11,w5,w224],[w216,w16,w1,w2,w5,w224],[w16,w1,w11,w5,w224,w226],[w239,w16,w1,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 193 [18172512727987456853,3678122629221012273,5842665445174367499,2455360308662571285,4054457045066458178,6572354236223608963,1295964751275299309,17370740078719091236,13921155386129187341,4851825204241043742,4049071955160281412,1239391722400069507,5225363247017706547,16720602333645930772,134974834]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_3 : List (List Nat) := [[w16,w1,w8,w2,w5,w224],[w16,w0,w1,w2,w5,w224,w248],[w16,w0,w6,w18,w5,w224],[w316,w0,w1,w2,w5,w224],[w16,w0,w2,w18,w5,w224,w250],[w16,w93,w1,w2,w5,w224],[w16,w0,w1,w2,w104,w224],[w16,w0,w1,w2,w5,w224,w231]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_3 : LevelN true s18_T 6 s18_d_6_3 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 121 [2182591445692953947,3322828812172133411,12759256506997797131,2356881384702897936,12948889832622662210,835711374003142754,4925846251206154371,12920297501530526037,3103738304117387537,1954022649506144497,298203639749888]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_4 : List (List Nat) := [[w19,w16,w0,w2,w5,w224,w250],[w16,w50,w1,w2,w5,w224],[w16,w0,w1,w229,w2,w224],[w16,w0,w1,w2,w5,w224,w230],[w7,w16,w0,w1,w5,w224,w226],[w317,w0,w1,w2,w5,w224,w250],[w317,w0,w1,w2,w5,w224],[w16,w309,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_4 : LevelN true s18_T 6 s18_d_6_4 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 118 [2536183356137136624,6004900223146231480,9275220098631696708,10092285849164232811,4634151824985882867,18353064364317401,12948889832052228164,12706151057658740802,6072822702823641104,1]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_5 : List (List Nat) := [[w318,w0,w1,w2,w5,w224],[w290,w16,w0,w1,w2,w5,w224],[w319,w0,w1,w2,w5,w224],[w16,w288,w1,w2,w5,w224],[w274,w1,w4,w2,w5,w224],[w278,w1,w4,w2,w5,w224],[w320,w1,w4,w2,w5,w224],[w7,w253,w1,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_5 : LevelN true s18_T 6 s18_d_6_5 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 116 [4263540171234164740,9814314694140504891,4778923146334454681,9274037819145435172,9419484789949682974,5842817250746390272,4686964375509943641,5061853657180689694,6564051781]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_6 : List (List Nat) := [[w253,w1,w4,w2,w5,w224,w250],[w253,w1,w2,w228,w5,w224],[w21,w253,w1,w2,w5,w224],[w239,w253,w1,w4,w2,w5,w224],[w255,w1,w4,w2,w5,w224],[w255,w4,w2,w5,w224],[w234,w1,w4,w2,w5,w224,w250],[w238,w234,w1,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_6 : LevelN true s18_T 6 s18_d_6_6 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 123 [13891646668547392503,8885980371243268944,4688252732513062809,6142364577638192468,4932872400748501265,17400532032484847953,1202754762271191443,6421665884621222331,13508278352917105518,1694466165936748411,112]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_7 : List (List Nat) := [[w321,w0,w1,w2,w5,w224],[w0,w6,w1,w228,w5,w224],[w0,w1,w229,w4,w2,w224],[w0,w1,w4,w2,w5,w224,w230],[w7,w0,w257,w4,w2,w5,w224],[w21,w7,w0,w1,w5,w224],[w7,w0,w1,w258,w2,w5,w224],[w322,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_7 : LevelN true s18_T 6 s18_d_6_7 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 163 [1306418903320241490,3320841887623996337,1233072814491967001,4049634576781406707,17524288174265937935,5112204768327152386,3392617976792011520,7714967630258443136,1230381211156938827,3778345425793274649,1152944168959914547,3115148516073161732,74911399940]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_8 : List (List Nat) := [[w302,w0,w1,w4,w5,w224],[w260,w0,w1,w4,w2,w224],[w0,w257,w1,w2,w228,w5,w224],[w0,w1,w258,w2,w5,w250],[w238,w277,w0,w4,w2,w5],[w238,w0,w1,w2,w228,w5,w224],[w323,w277,w0,w1,w2,w5],[w239,w0,w1,w228,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_8 : LevelN true s18_T 6 s18_d_6_8 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 109 [1590077836240888156,16225168843060805963,7001708398390612341,6994924451047159051,1374498584259462480,2517812105256637214,10511495057493722635,3703918700619632988,1974415647548575243,400230]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_9 : List (List Nat) := [[w0,w1,w2,w324,w5],[w325,w0,w1,w2,w5],[w0,w1,w2,w41,w224],[w326,w0,w1,w4,w5,w224],[w327,w0,w1,w4,w2,w224],[w0,w1,w328,w5,w224],[w327,w0,w1,w2,w224],[w239,w0,w1,w258,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_9 : LevelN true s18_T 6 s18_d_6_9 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 202 [3906369333254569445,1144000494128477798,3652947193601465936,1809059136589127738,1275392399000021786,4193611097541121203,16224536043036289850,1259706080630477173,1491108264973046454,1591478971082563883,7139070806957692438,7354912767657534307,7021519606323963409,6426180788803645793,3935294465624651605,3040027]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_10 : List (List Nat) := [[w329,w0,w1,w2,w5,w224],[w330,w0,w1,w4,w2,w224],[w0,w1,w331,w2,w5,w224],[w0,w6,w1,w14,w5,w224],[w7,w0,w1,w14,w5,w224],[w238,w0,w1,w2,w14,w5,w224],[w239,w0,w1,w14,w5,w224],[w12,w1,w14,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_10 : LevelN true s18_T 6 s18_d_6_10 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 223 [12948171438392747346,3126262499914027699,6640706568734869382,1523660474921542236,2455958374314158366,12992891121277221649,3535771774754904901,10967409895530377521,4086650755072869427,10967236472300828339,9237587834368440354,9805234984134935558,13223167431424050872,1635247780496795265,1374463283996759833,17777740963372045075,1971]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_11 : List (List Nat) := [[w234,w1,w14,w5,w224],[w216,w0,w1,w14,w5,w224],[w0,w1,w14,w5,w224,w250],[w238,w0,w1,w14,w5,w224],[w265,w0,w1,w14,w5,w224],[w234,w1,w332,w2,w224],[w0,w1,w332,w2,w18,w224],[w19,w0,w1,w332,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_11 : LevelN true s18_T 6 s18_d_6_11 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 251 [9203101182652545019,1124206196228601851,16653908896941982158,1383804899803981713,4485421623010866011,9444920896158906479,10663190498970384435,1446054823950430577,1635230187455254929,5726064241993260863,9836199223363209280,10919118074904361067,8192954276776998939,3117689303173049118,13443511806111722410,13411204718264033970,1374372779049394866,12903212274905953075,12760300012294026106,1662586039194161366,823208977]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_12 : List (List Nat) := [[w0,w6,w1,w266,w2,w5,w224],[w0,w1,w266,w2,w18,w5,w224],[w19,w0,w1,w266,w2,w5,w224],[w7,w0,w1,w266,w2,w5,w224],[w0,w1,w266,w2,w5,w250],[w12,w240,w1,w2,w5,w224],[w17,w12,w1,w2,w5,w224,w269],[w17,w255,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_12 : LevelN true s18_T 6 s18_d_6_12 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 84 [158803788041499186,1508740398368882771,4969267218392174390,6003830540782814243,16462157426235716875,1537140747916341553,12757365501825138443,28951]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_13 : List (List Nat) := [[w17,w234,w6,w1,w2,w5,w224],[w17,w7,w234,w1,w2,w5,w224],[w17,w0,w6,w18,w5,w224],[w17,w89,w1,w2,w5,w224],[w238,w17,w0,w2,w18,w5,w224],[w239,w17,w0,w1,w18,w5,w224],[w333,w17,w0,w1,w2,w5,w224],[w17,w0,w1,w2,w104,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_13 : LevelN true s18_T 6 s18_d_6_13 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 105 [6219349010710859673,1230082009923399547,3545198330085708847,6071383478636987381,17300871757379449111,17441222646717682292,17308099384449515652,12760020530299658741,16213505300935413993,4500]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_14 : List (List Nat) := [[w17,w0,w1,w2,w5,w224,w231],[w17,w50,w1,w2,w5,w224],[w17,w0,w1,w229,w2,w224],[w17,w0,w1,w2,w5,w224,w230],[w17,w305,w1,w2,w5,w224],[w17,w309,w1,w2,w5,w224],[w0,w1,w334,w2,w5,w224],[w17,w335,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_14 : LevelN true s18_T 6 s18_d_6_14 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 188 [1098950116682280987,2464475265490965663,17294749917830146867,16394091345391141924,3671333795609949873,17886102291279454771,17583226451240366930,3111487285197231321,1268062728700706826,7365703484772608,8318460436240749847,3612787746121384964,17528612504156156467,12890176465753290697,1142227106]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_15 : List (List Nat) := [[w271,w0,w1,w2,w5,w224],[w17,w288,w1,w2,w5,w224],[w0,w6,w1,w30,w5,w224],[w239,w0,w1,w30,w5,w224],[w0,w1,w2,w336,w224],[w0,w1,w337,w5,w224],[w0,w338,w1,w2,w224],[w0,w257,w1,w2,w5,w269]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_15 : LevelN true s18_T 6 s18_d_6_15 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 177 [4920220341982339716,829788517825755176,6375002088364013704,8915869569211990613,1536929337935801224,5815011417236116302,3714074528474794837,3544858825051999003,12944369159897166129,1374463330397072178,2189703122352542483,797332152963702245,76843769582739809,16]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_16 : List (List Nat) := [[w274,w1,w2,w11,w5,w224],[w0,w274,w6,w1,w2,w5,w224],[w7,w0,w274,w1,w2,w5,w224],[w238,w0,w274,w1,w2,w5],[w12,w6,w1,w11,w5,w224],[w216,w12,w1,w2,w5,w224],[w239,w12,w1,w11,w5,w224],[w12,w1,w146,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_16 : LevelN true s18_T 6 s18_d_6_16 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 144 [6440980141075558980,13076086850413360943,2386676583532487421,1537154873755311974,6567446724660552033,1373903752748143195,3842766008594063667,3544740779202384964,844126828048200459,2919236834027835659,16465354543985724171,93669265010978]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_17 : List (List Nat) := [[w12,w0,w1,w2,w5,w224,w248],[w277,w12,w0,w6,w2,w5,w224],[w12,w0,w1,w229,w2,w224],[w12,w0,w1,w2,w5,w224,w230],[w7,w277,w12,w0,w2,w5,w224],[w302,w12,w0,w1,w5,w224],[w260,w12,w0,w1,w2,w224],[w238,w277,w12,w0,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_17 : LevelN true s18_T 6 s18_d_6_17 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 85 [3136807929486771491,2233797660969208683,12029333341807543170,14338820874441977861,12782307605071211887,810105556639809556,8147207307469197489,5118194145]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_18 : List (List Nat) := [[w12,w317,w0,w1,w2,w5,w224],[w0,w1,w2,w339,w5,w224],[w330,w12,w0,w1,w2,w224],[w276,w0,w1,w2,w5,w224],[w278,w1,w2,w11,w5,w224],[w253,w6,w1,w11,w5,w224],[w19,w253,w1,w11,w5,w224],[w216,w253,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_18 : LevelN true s18_T 6 s18_d_6_18 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 196 [5918895746262242352,7112225816711859026,12864656263298069248,8122101982359330992,6135066259797397682,12733083876662162098,2455658824626801552,828967239766028321,13722411923809990667,1034420632594438944,17794250993555734784,3398829122470019089,9300490756198305800,13296900184338857992,9319388542113677474,589215430785]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_19 : List (List Nat) := [[w253,w1,w11,w5,w224,w226],[w239,w253,w1,w11,w5,w224],[w255,w1,w2,w11,w5,w224],[w234,w6,w1,w11,w5,w224],[w216,w234,w1,w2,w5,w224],[w239,w234,w1,w11,w5,w224],[w139,w0,w1,w11,w5,w224],[w0,w1,w11,w5,w224,w248]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_19 : LevelN true s18_T 6 s18_d_6_19 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 197 [10732201550022764279,9358527596867982073,9223574347716231433,13065525351837397128,801175687778092112,6128159991858138043,1130409769087143106,17351297326462972108,8875241316344325386,17894297432756498559,5724130074450041136,2357353114753453833,4908396408125493378,2464313536842773282,4612287657505004744,193707766963187776,34]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_20 : List (List Nat) := [[w216,w0,w6,w1,w5,w224],[w0,w1,w104,w11,w224],[w0,w1,w11,w5,w224,w231],[w19,w216,w0,w1,w5,w224],[w0,w1,w263,w2,w11,w224],[w216,w50,w1,w2,w5,w224],[w216,w0,w1,w263,w2,w224],[w0,w1,w263,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_20 : LevelN true s18_T 6 s18_d_6_20 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 247 [3320051451240194595,1230959416259449615,13271846113606572313,3400529091734116626,12818002872657711898,5262770663847045937,9440143028440990784,7723144629813510832,3680305258553670191,4049642282454061793,9454044320265810632,2464475265490958392,17294749917830146867,4049723303375754023,3691662187290643331,9453811200071820275,14067137713139646339,12117964503907011202,3711858046767084218,15091229368]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_21 : List (List Nat) := [[w216,w0,w1,w2,w5,w224,w264],[w216,w0,w1,w282,w2,w5,w224],[w216,w0,w257,w1,w2,w5,w224],[w238,w216,w0,w1,w2,w5,w224],[w216,w0,w1,w5,w224,w226],[w239,w216,w0,w1,w5,w224],[w284,w0,w1,w2,w5,w224],[w260,w0,w1,w2,w11,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_21 : LevelN true s18_T 6 s18_d_6_21 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 178 [1393969855550424816,591523179783455359,9181576679366464047,228382863443771155,4482826787757433379,9476570946914037561,9190526431250645368,9684570678164095796,2461290998940600422,4288061547605217352,1693653318938864443,13118470544887742337,1689051118523430754,7111941458865762065,404267]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_22 : List (List Nat) := [[w340,w0,w257,w1,w2,w11,w5],[w340,w0,w257,w1,w2,w5],[w0,w1,w2,w341,w5,w224],[w0,w1,w2,w342,w5,w224],[w238,w0,w1,w2,w343,w11,w5],[w238,w0,w1,w2,w343,w5],[w0,w344,w1,w2,w5,w224],[w0,w286,w1,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_22 : LevelN true s18_T 6 s18_d_6_22 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 164 [8071946087105385302,12844902422613590448,13258650364112221493,2595199334695842739,164454303418933284,11725137278706658052,432351405388550624,9386141977300644608,3725523782636406199,1155505443170365441,1959384907555123209,855650577]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_23 : List (List Nat) := [[w0,w235,w1,w11,w5,w224],[w345,w0,w1,w2,w11,w5,w224],[w346,w0,w1,w2,w11,w224],[w0,w1,w2,w347,w5,w224],[w345,w0,w1,w2,w5,w224],[w346,w0,w1,w2,w224],[w0,w348,w1,w2,w5,w224],[w349,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_23 : LevelN true s18_T 6 s18_d_6_23 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 189 [1308945580987335700,1225093390695233553,5769749939640553345,7113016390490527749,8897858112733480888,4990980708022532232,7364336619223397173,6130613161276160827,6213625059704116289,2199875990808761600,6076585599262491110,16155453861635686485,3602914904878613267,3106926642143640379,3]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_24 : List (List Nat) := [[w0,w350,w1,w2,w11,w5,w224],[w0,w1,w351,w2,w5,w224],[w0,w350,w1,w2,w5,w224],[w0,w1,w352,w2,w5,w224],[w0,w353,w1,w2,w5,w224],[w234,w1,w146,w2,w5,w224],[w234,w1,w2,w149,w224],[w0,w1,w2,w354,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_24 : LevelN true s18_T 6 s18_d_6_24 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 187 [5192733707845313364,9007419023557957,6076549980702880434,1217011015724569088,4631195764314212907,4279038823086896464,5782699108061963067,3459102835661156894,6613663124362003,194417121236739073,2203461072020266608,12262073298957609515,289389448820603435,302783195071526451,64]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_25 : List (List Nat) := [[w355,w0,w1,w2,w5,w224],[w0,w1,w2,w356,w5,w250],[w150,w255,w1,w2,w5,w224],[w0,w1,w2,w357,w5,w224],[w358,w0,w1,w2,w5,w224],[w19,w0,w1,w10,w5,w224],[w0,w1,w10,w5,w224,w226],[w359,w20,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_25 : LevelN true s18_T 6 s18_d_6_25 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 165 [4256485630609981460,4927238451344000571,17370401423690302225,811811581591884151,3761633796432140209,18923948750275072,12763203629983391780,89510228009333683,2166240764115358690,3797134490975875362,8083968134436815104,1236986252032]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_26 : List (List Nat) := [[w277,w20,w0,w1,w2,w5,w224],[w0,w360,w1,w2,w5,w224],[w361,w0,w1,w2,w5,w224],[w13,w0,w1,w104,w224],[w19,w277,w13,w0,w1,w5,w224],[w0,w1,w287,w2,w5,w224],[w362,w0,w1,w2,w5,w224],[w13,w0,w286,w1,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_26 : LevelN true s18_T 6 s18_d_6_26 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 174 [1297142323113907200,4612443591068564283,3115148653193331797,1639787108865081888,13333910214072106763,1808504321304234896,13488017211085074763,144402458224820708,27146943196082434,5692587323996484274,12826289122756083724,10948250840211895218,12614583041612843391,17375532844458459140,65]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_27 : List (List Nat) := [[w239,w0,w1,w289,w2,w5,w224],[w278,w0,w1,w2,w5,w224,w250],[w278,w0,w1,w2,w5,w224,w226],[w0,w6,w1,w291,w5,w224],[w7,w0,w1,w291,w5,w224],[w0,w363,w1,w2,w5,w224],[w364,w0,w1,w2,w5,w224],[w239,w0,w1,w291,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_27 : LevelN true s18_T 6 s18_d_6_27 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 171 [27614312681131055,2192991266061616661,3472293050990677295,306255221113348144,959032526364498691,2187381781630030110,3725516073202987537,3612507099179856417,1025469558129107764,4049071980339765939,6922085695894324355,6946832524920250464,12294]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_28 : List (List Nat) := [[w0,w363,w1,w291,w5,w224],[w364,w0,w1,w291,w5,w224],[w0,w1,w291,w5,w224,w250],[w238,w0,w1,w291,w5,w224],[w365,w0,w1,w2,w18,w224],[w19,w365,w0,w1,w2,w224],[w366,w1,w2,w5,w224],[w0,w1,w367,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_28 : LevelN true s18_T 6 s18_d_6_28 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 189 [1374461079843784116,685463112565063699,3112944138200495171,3711831512589546927,7133754792472952904,73253901616285184,12323538658807646211,9330129893103905707,7111947609997150337,6562889567233467921,137222218167555249,16149452929005381150,2311494889918054989,2450867747111060571,0]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_29 : List (List Nat) := [[w253,w1,w8,w2,w5,w224],[w368,w0,w1,w2,w5,w224],[w239,w253,w0,w1,w18,w5,w224],[w333,w253,w0,w1,w2,w5],[w0,w279,w1,w2,w5,w224],[w253,w93,w1,w2,w5,w224],[w253,w0,w1,w2,w104,w224],[w0,w252,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_29 : LevelN true s18_T 6 s18_d_6_29 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 207 [64653621704261979,4903106126129992164,4263537838295564836,797451642957278011,1129162092104453017,1948144517845651554,3110581024085466880,2612683854192923732,3103230492911145746,1275381901654556762,3882384702019228958,12761154127590527259,3103288210811363746,7201823290210259633,5198336220095021064,2351644326708650052,2817527810]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_30 : List (List Nat) := [[w253,w50,w1,w2,w5,w224],[w253,w0,w1,w229,w2,w224],[w254,w0,w1,w2,w5,w224],[w0,w369,w1,w2,w5,w224],[w253,w309,w1,w2,w5,w224],[w233,w0,w1,w2,w5,w224],[w290,w253,w0,w1,w2,w5,w224],[w253,w288,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_30 : LevelN true s18_T 6 s18_d_6_30 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 253 [9376504354698377216,5210757904034412216,12914104955505214852,5694848095268677760,16153154520032092173,2306482187389502594,33846541389378486,4785349486305382,12948165598042718305,10380830211804496995,4637066120419938784,16149909384737394692,13123595013322904097,670763086883611571,3539618202500728416,9226088587516130388,9809403559023447087,6360354833005316026,479232]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_31 : List (List Nat) := [[w253,w0,w1,w370,w2,w5,w224],[w234,w1,w371,w2,w5,w224],[w0,w1,w2,w372,w5,w224],[w373,w0,w1,w2,w5,w224],[w255,w0,w1,w293,w2,w5,w224],[w238,w0,w1,w293,w2,w5,w224],[w239,w0,w1,w293,w2,w5,w224],[w255,w309,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_31 : LevelN true s18_T 6 s18_d_6_31 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 127 [313680922312655027,12817292003182002663,4773833219835429554,4268052353732583458,9645072048054315,5764629376553138962,5708119238717543749,384232802080465710,6156421975275274507,1989819973588245]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_32 : List (List Nat) := [[w255,w0,w1,w2,w5,w224,w250],[w7,w0,w1,w374,w5,w224],[w0,w375,w1,w2,w5,w224],[w376,w0,w1,w2,w5,w224],[w0,w1,w377,w2,w5,w224],[w270,w0,w1,w2,w5,w224],[w234,w0,w1,w229,w2,w224],[w234,w0,w1,w370,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_32 : LevelN true s18_T 6 s18_d_6_32 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 161 [216178624906392576,5918350795432027651,12948167053983998290,2545996213769085235,2534184340759585586,239061328587797266,2468882146041790976,12826292641102684196,454744962256581554,3101628891753189616,13055702258178730922,13057354995425346226,1104]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_33 : List (List Nat) := [[w234,w0,w235,w1,w2,w5,w224],[w0,w1,w18,w5,w224,w248],[w0,w257,w1,w2,w5,w248],[w89,w0,w6,w1,w5,w224],[w92,w0,w1,w18,w5,w224],[w92,w0,w1,w5,w224],[w0,w6,w257,w18,w5,w224],[w277,w0,w6,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_33 : LevelN true s18_T 6 s18_d_6_33 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 167 [742888460017594613,5114374910963878,2452966668066992144,4522369172504577,18138213561153950001,18064838872487891383,802215860177141959,1409960937905664179,4503400879896605154,10376734905959677696,16243076803969757489,4470579141409878273,17650452610187067665,50343984]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_34 : List (List Nat) := [[w0,w6,w1,w300,w5,w224],[w0,w1,w2,w378,w5,w224],[w89,w0,w1,w2,w5,w224,w250],[w277,w89,w0,w1,w2,w5,w224],[w239,w89,w0,w1,w5,w224],[w0,w1,w104,w18,w224],[w0,w1,w18,w5,w224,w231],[w260,w0,w1,w2,w18,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_34 : LevelN true s18_T 6 s18_d_6_34 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 149 [16154464846364082448,1161964117028778529,153179234220646432,13042581895726440528,8001507983701110961,16216067108400914870,12328915217736708498,12903676825144734097,12905963797376774961,12835288770865565841,17393665009538236426,12758944795340091666,26494069434]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_35 : List (List Nat) := [[w0,w257,w1,w18,w5,w224,w226],[w0,w1,w2,w379,w5,w250],[w310,w1,w2,w18,w5,w224],[w0,w1,w2,w380,w5,w224],[w239,w277,w0,w1,w18,w5,w224],[w333,w277,w0,w1,w2,w5],[w0,w286,w1,w18,w5,w224],[w0,w286,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_35 : LevelN true s18_T 6 s18_d_6_35 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 152 [216180553085008048,882718748585242627,12687167984616128692,4746841337418133514,6967107115072685381,1025425619479625730,9097291059833611,16221419809353499398,85903744540159491,12795168206187847984,3459100075320999962,12685148113480037147,10]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_36 : List (List Nat) := [[w0,w235,w1,w18,w5,w224],[w0,w1,w381,w18,w5,w224],[w382,w0,w1,w2,w18,w224],[w382,w0,w1,w2,w224],[w383,w1,w2,w18,w5,w224],[w384,w1,w2,w5,w224],[w0,w93,w1,w2,w5,w224,w250],[w277,w0,w93,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_36 : LevelN true s18_T 6 s18_d_6_36 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 112 [2305948197544190481,13453345049211349778,7787841278619824,13235225408270216107,9144043558896580320,10667160966878324318,12687167984616128692,2184773769733779466,13448511412303188448,1536854494332050946,1284]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_37 : List (List Nat) := [[w0,w1,w2,w104,w298,w224],[w19,w7,w0,w1,w104,w224],[w7,w0,w1,w104,w224],[w0,w257,w1,w2,w104,w224],[w277,w0,w1,w2,w104,w224],[w0,w1,w2,w385,w224],[w0,w257,w1,w2,w5,w231],[w386,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_37 : LevelN true s18_T 6 s18_d_6_37 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 209 [1581240354879379739,12912712084997878043,17514807607489116594,6850028767947317601,17963611187246633265,13020780751320355624,10583823289015814964,5418165914058199441,1246101889997070622,1202761480365217978,11190936245231595819,3652951130495855515,7016919463611248945,3544668469065769313,4804755053753910,5836682782541197328,221544858996826142,222]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_38 : List (List Nat) := [[w0,w1,w2,w387,w224],[w19,w7,w0,w1,w298,w5,w224],[w238,w0,w1,w2,w298,w5],[w19,w92,w0,w1,w5,w224],[w19,w50,w1,w5,w224],[w19,w260,w0,w1,w2,w224],[w19,w310,w1,w2,w5,w224],[w0,w50,w257,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_38 : LevelN true s18_T 6 s18_d_6_38 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 167 [194113280354025953,10366726772661164862,281513909378819,14946058626590187523,1241005586069631262,13335759456975401442,1809885375665639830,2283335986529931571,6995972605396128531,7001708414743261462,17370401372423369441,1225293602642533609,2956147324697968656,19387]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_39 : List (List Nat) := [[w277,w0,w50,w1,w2,w5,w224],[w299,w50,w1,w2,w5,w224],[w50,w257,w1,w2,w5,w224],[w277,w50,w1,w2,w5,w224],[w50,w1,w5,w224,w226],[w0,w257,w1,w229,w2,w224],[w277,w0,w1,w229,w2,w224],[w277,w0,w1,w2,w5,w230]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_39 : LevelN true s18_T 6 s18_d_6_39 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 206 [12914072109815399763,9779206509904332832,1548148079375544,17691687487344933125,802204302287306858,237365916176444171,1139132529352051472,3611896810178106672,2162632388498600811,17531209341065203715,5435286813281567501,12695378530912051680,3038709619681832960,3110583412195717131,3114854904049644256,3459657072231260162,32363387167456]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_40 : List (List Nat) := [[w7,w0,w1,w300,w5,w224],[w7,w0,w1,w388,w5,w224],[w7,w0,w286,w1,w5,w224],[w309,w257,w1,w2,w5,w224],[w238,w0,w1,w300,w5,w224],[w302,w0,w1,w300,w5,w224],[w260,w0,w1,w2,w300,w224],[w260,w0,w1,w300,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_40 : LevelN true s18_T 6 s18_d_6_40 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 227 [7349892392108988672,2161924762608052992,2691751310525195,2465353704600371971,7617833169358608,5859464801212760081,8908421194102865937,1152968852328033041,49592443074547968,10880697928105592326,16168028284367433984,7133708827765446417,1663823970157338654,6994284882389175063,3320813284048134494,1589965329635088151,742]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_41 : List (List Nat) := [[w0,w257,w1,w300,w5,w250],[w239,w0,w1,w300,w5,w224],[w0,w286,w1,w300,w5,w224],[w0,w1,w300,w5,w224,w250],[w303,w257,w1,w2,w5,w224],[w302,w303,w257,w1,w5,w224],[w302,w260,w0,w1,w224],[w302,w0,w257,w1,w5,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_41 : LevelN true s18_T 6 s18_d_6_41 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 213 [10880750807508128224,27127563468960000,1166439325796165403,12903657439270920286,1154891912927449089,432454416687181824,650523857446602112,8409548129085911584,9291049177673937152,9225640333796184064,5512678004317717903,1160032134318967,795755147978415719,1289742949531328097,76842694782359086,6055530768]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_42 : List (List Nat) := [[w260,w0,w257,w1,w2,w250],[w301,w0,w1,w2,w5,w224],[w305,w0,w257,w1,w2,w5,w250],[w301,w0,w257,w1,w2,w5,w250],[w301,w0,w257,w1,w2,w5],[w301,w0,w1,w2,w5,w250],[w301,w0,w1,w2,w5],[w301,w0,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_42 : LevelN true s18_T 6 s18_d_6_42 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 143 [16160415614651489814,1360146715493138469,80609459650502256,2127967420285742,810760446569219,10331563823618809649,17294105272513421592,10347285538673656696,16259800066591752218,1373618820388754177,16149452929008599811,232791653]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_43 : List (List Nat) := [[w296,w0,w1,w2,w5,w224],[w290,w0,w257,w1,w2,w5,w224],[w288,w257,w1,w2,w5,w224],[w0,w1,w389,w2,w5,w224],[w310,w309,w1,w2,w5,w224],[w238,w277,w309,w1,w2,w5],[w277,w309,w1,w2,w5,w224],[w238,w0,w1,w311,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_43 : LevelN true s18_T 6 s18_d_6_43 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 215 [7063335402576430420,6940592865152482107,750697066254065670,2450117016590702680,12875925662614660907,3603442880645365762,12949572988744762208,1158921737178587187,732698587058790544,300362464226459934,73570397215326272,4467945837100138497,3098478154263276075,4900075841115783467,1225026389195894800,7345120]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_44 : List (List Nat) := [[w238,w310,w1,w311,w5,w224],[w238,w310,w1,w2,w314,w224],[w238,w277,w310,w1,w2,w5],[w238,w277,w301,w0,w1,w2,w5],[w238,w301,w0,w1,w2,w5],[w277,w301,w0,w1,w2,w5],[w277,w288,w1,w2,w5,w224],[w277,w0,w235,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_44 : LevelN true s18_T 6 s18_d_6_44 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 137 [12694248820410747152,504717623154511874,17402281754480442129,1230240337505939945,76842737643091722,6849978460723359505,722315372280090629,229683664496103710,37533423216124771,3110587851749400578,27672071]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_45 : List (List Nat) := [[w0,w1,w390,w5,w224,w226],[w391,w0,w1,w5,w224],[w0,w1,w392,w2,w5,w224],[w393,w0,w1,w2,w5,w224],[w290,w394,w0,w1,w2,w5,w224],[w395,w0,w1,w2,w5,w224],[w396,w0,w1,w2,w5,w224],[w395,w288,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_45 : LevelN true s18_T 6 s18_d_6_45 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 176 [440796624812405559,16149452959068577826,3841641148684705377,18923948752450338,12763538160688825668,5860613940618376115,4779798194433527860,6148539677750309156,2689830000468170065,11723729902399341635,6149721745656070148,6156429673736185986,142693765]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_46 : List (List Nat) := [[w396,w288,w1,w2,w5,w224],[w285,w0,w235,w1,w2,w224],[w285,w0,w1,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_46 : LevelN true s18_T 6 s18_d_6_46 := levelStep_fast (nl := 142) (nx := s18_x_5) (decHints s18_P 94 [13513088651994748248,9607733816452679803,17345580064971008133,1232318000716779781,12766474670514973451,9172475720423320482,6848596325933189910,3110766964890077968,10]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_d_6 : List (List Nat) := (((((s18_d_6_0 ++ s18_d_6_1) ++ (s18_d_6_2 ++ (s18_d_6_3 ++ s18_d_6_4))) ++ ((s18_d_6_5 ++ (s18_d_6_6 ++ s18_d_6_7)) ++ (s18_d_6_8 ++ (s18_d_6_9 ++ s18_d_6_10)))) ++ (((s18_d_6_11 ++ (s18_d_6_12 ++ s18_d_6_13)) ++ (s18_d_6_14 ++ (s18_d_6_15 ++ s18_d_6_16))) ++ ((s18_d_6_17 ++ (s18_d_6_18 ++ s18_d_6_19)) ++ (s18_d_6_20 ++ (s18_d_6_21 ++ s18_d_6_22))))) ++ ((((s18_d_6_23 ++ (s18_d_6_24 ++ s18_d_6_25)) ++ (s18_d_6_26 ++ (s18_d_6_27 ++ s18_d_6_28))) ++ ((s18_d_6_29 ++ (s18_d_6_30 ++ s18_d_6_31)) ++ (s18_d_6_32 ++ (s18_d_6_33 ++ s18_d_6_34)))) ++ (((s18_d_6_35 ++ (s18_d_6_36 ++ s18_d_6_37)) ++ (s18_d_6_38 ++ (s18_d_6_39 ++ s18_d_6_40))) ++ ((s18_d_6_41 ++ (s18_d_6_42 ++ s18_d_6_43)) ++ (s18_d_6_44 ++ (s18_d_6_45 ++ s18_d_6_46))))))
set_option maxRecDepth 16384 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_6_0 s18_l_6_1) (LevelN_append s18_l_6_2 (LevelN_append s18_l_6_3 s18_l_6_4))) (LevelN_append (LevelN_append s18_l_6_5 (LevelN_append s18_l_6_6 s18_l_6_7)) (LevelN_append s18_l_6_8 (LevelN_append s18_l_6_9 s18_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append s18_l_6_11 (LevelN_append s18_l_6_12 s18_l_6_13)) (LevelN_append s18_l_6_14 (LevelN_append s18_l_6_15 s18_l_6_16))) (LevelN_append (LevelN_append s18_l_6_17 (LevelN_append s18_l_6_18 s18_l_6_19)) (LevelN_append s18_l_6_20 (LevelN_append s18_l_6_21 s18_l_6_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_6_23 (LevelN_append s18_l_6_24 s18_l_6_25)) (LevelN_append s18_l_6_26 (LevelN_append s18_l_6_27 s18_l_6_28))) (LevelN_append (LevelN_append s18_l_6_29 (LevelN_append s18_l_6_30 s18_l_6_31)) (LevelN_append s18_l_6_32 (LevelN_append s18_l_6_33 s18_l_6_34)))) (LevelN_append (LevelN_append (LevelN_append s18_l_6_35 (LevelN_append s18_l_6_36 s18_l_6_37)) (LevelN_append s18_l_6_38 (LevelN_append s18_l_6_39 s18_l_6_40))) (LevelN_append (LevelN_append s18_l_6_41 (LevelN_append s18_l_6_42 s18_l_6_43)) (LevelN_append s18_l_6_44 (LevelN_append s18_l_6_45 s18_l_6_46))))))
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 371 = s18_d_6.length := by decide +kernel
def s18_d_7_0 : List (List Nat) := [[w0,w1,w2,w95,w5,w224],[w0,w1,w2,w5,w224,w397],[w227,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 148 [3723410245905820388,12901444397522694939,4051190468141856560,9490113784717195291,13310216109784867643,3146374697530156152,11505714345468016,1038638529904672,8011734826319668283,4279464620779248482,15772938701884286054,17791062814582820566,321185]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w16,w1,w4,w2,w5,w224],[w16,w1,w2,w11,w5,w224],[w16,w0,w6,w1,w2,w5,w224],[w16,w0,w1,w2,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 243 [6750416590488225092,1004757026633356356,1949831533899748211,1519159971551460367,3509275026550756629,4775034170769274551,2250611121473208862,12686418037465662269,16106073143343516464,10003488940804814896,17849832784568791871,12779846050390704909,3869178884745616204,5470724949022563244,6576450718321672283,2247548801337636276,8210478938969191869,12912120364941792241,844971046803284144,12914613990906858347,1117266769127752496,12785634739582699537,8722224192035008784,28857]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_2 : List (List Nat) := [[w19,w16,w0,w1,w2,w5,w224],[w7,w16,w0,w1,w2,w5,w224],[w16,w0,w1,w2,w5,w224,w250],[w238,w16,w0,w1,w2,w5,w224],[w16,w0,w1,w2,w5,w224,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_2 : LevelN true s18_T 7 s18_d_7_2 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 301 [17659779781520073793,8867881329065465296,2238974848299767583,1306344827714934558,14064212496328924059,9310906566466612767,1204788240019981464,15208084775932495963,3606120201172518719,15242380197904168995,18244327866090338361,7361981523738966048,17545777393629660715,3959067955415970736,9910130785338063823,1711140119839444473,4918217830837601281,9298544634329313105,12690606158551914417,15424828797481259024,16073541731185914136,1961081737565835328,8385709289631326835,8302182475288019060,10457632475343727927,16102471452866467569,36636823872]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_3 : List (List Nat) := [[w239,w16,w0,w1,w2,w5,w224],[w12,w1,w4,w2,w5,w224],[w253,w1,w4,w2,w5,w224],[w234,w1,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_3 : LevelN true s18_T 7 s18_d_7_3 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 209 [9530886206598447682,9836284560001049589,2357784454510803067,604245858393279880,3743027901581191168,16461193354566699912,3544689432775775155,13179100298128470321,13166188896283986736,16462614057290974903,17400531543093691483,2166039494849016845,5769200892135955775,8639022810386350303,6863352743515987835,10656746374191534165,3388104930492119838,382892118216140148,33701918921924245]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_4 : List (List Nat) := [[w0,w6,w1,w4,w2,w5,w224],[w7,w0,w1,w4,w2,w5,w224],[w0,w257,w1,w4,w2,w5,w224],[w0,w1,w4,w2,w5,w224,w250],[w238,w0,w1,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_4 : LevelN true s18_T 7 s18_d_7_4 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 279 [10655898940137493588,3544668469078323681,140476015329762139,3760507057853243921,5932703344039834965,7724653486219019314,12914585984079704399,3697227906483437360,3941611902570934817,6058568774631556431,1253392546946699604,1708747813180674451,5697355994436472305,1751619978722860819,3724744579968800272,3838548200898425789,3652475386632540981,6067527379056550198,12913704571445183488,1665791183010480406,1375358063110872083,3419042744786600177,6917857876377022214]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_5 : List (List Nat) := [[w277,w0,w1,w4,w2,w5,w224],[w0,w1,w2,w228,w5,w224],[w21,w0,w1,w2,w5,w224],[w0,w1,w258,w4,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_5 : LevelN true s18_T 7 s18_d_7_5 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 266 [361487757563221300,1255157063097791827,1399245332737635291,7004850055792490259,1143456724655472902,14795199106732203614,6013136204838155957,3580840108216136987,4274960192419863323,6588490622539096549,2386435110077904821,12806571945755754785,14337802167456609201,1523326500849326945,15272077221151723925,1374810858583069973,1959544242262184723,4703254823061403827,1518861041420920133,1285488597537981713,1519222495500139371,2662283023291669]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_6 : List (List Nat) := [[w0,w1,w258,w2,w5,w224],[w0,w1,w2,w5,w224,w398],[w323,w0,w1,w4,w2,w5,w224],[w323,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_6 : LevelN true s18_T 7 s18_d_7_6 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 225 [5859558329277305169,90460485581885777,11484567595436314945,7358441004638234141,7366503278074794534,3343974805796157174,3316142470674121189,701519255282475,1037939967151618,3559270064601505364,1289460325193003409,1519138131705926117,15633401958936956933,16150014092818530784,1153097679932227618,16164510127420736789,855703664041073170]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_7 : List (List Nat) := [[w399,w0,w1,w2,w5,w224],[w0,w1,w4,w400,w2,w5,w224],[w239,w0,w1,w4,w2,w5,w224],[w0,w1,w2,w14,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_7 : LevelN true s18_T 7 s18_d_7_7 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 255 [5932737922589913829,4460082427426323285,3906369333256140318,4990189647272470070,1546179512391731061,7395503341446756855,13166125583363499642,10791532008620029815,3680643509315188595,10732460701610746145,9455941695941860471,10991567026591414283,3108206887051170396,17969372443968088934,4911426713196640102,1959544335709430820,4088374710417689331,4087091716525618059,2270293015605590043,7539935637989235507,132734746036227]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_8 : List (List Nat) := [[w0,w1,w14,w5,w224],[w0,w1,w119,w5,w224],[w0,w1,w332,w2,w224],[w0,w1,w2,w5,w224,w401],[w0,w1,w266,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_8 : LevelN true s18_T 7 s18_d_7_8 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 151 [12902561122319921892,17922280604425187761,1984805950975357965,17921823113402063755,16311547339808945165,6784391864855413937,11588265670934294535,13437236381813538635,143631035503627172,3315417483646631488,144117859665970695,864202601698888270,6337830583069439590,2442789329508497023,7184995566439784886,166085702]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_9 : List (List Nat) := [[w17,w12,w1,w2,w5,w224],[w17,w234,w1,w2,w5,w224],[w17,w0,w6,w1,w2,w5,w224],[w17,w0,w1,w2,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_9 : LevelN true s18_T 7 s18_d_7_9 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 232 [17961557375474511684,8887489974910248100,3544668470242914165,8289780221407342897,4923638652090769259,4630891164646616980,8463800563536459076,1008014229048149109,16077425437340040148,10452392246496697664,2475672685969613147,6578434535169153883,6562278694843612928,1374463283890499342,3684842465775645459,3761723201019851547,3710802487119917858,3838548214914842368,12912696782572537263,13713235925317186358,4088598326070]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_10 : List (List Nat) := [[w19,w17,w0,w1,w2,w5,w224],[w17,w7,w0,w1,w2,w5,w224],[w17,w0,w1,w2,w5,w224,w250],[w238,w17,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_10 : LevelN true s18_T 7 s18_d_7_10 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 250 [1238871515392315153,17434840711543459179,2454773169729401287,17294303007114959633,2599475496741036391,2537833525647561522,3802923963281092403,9174755476673705651,966923011258336093,9455095758429580083,3978986908836245379,11268903482884567811,5224002944478358323,8302209111806707011,3688605553774511987,16243133017008206187,1244142838809388273,1373968280413372721,1224997961881030686,8278003150224431046,2003384557050495]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_11 : List (List Nat) := [[w17,w0,w1,w2,w5,w224,w226],[w239,w17,w0,w1,w2,w5,w224],[w0,w1,w2,w30,w5,w224],[w402,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_11 : LevelN true s18_T 7 s18_d_7_11 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 275 [7147814254957179763,235108572343251772,8589335565918486592,1374496802421949255,3769758208977837875,2891697474075068083,3680646330198803528,2992786198200289409,7210096436678172552,9836064482043273912,3822275395271058679,5923731162222907829,12912540541930280341,3509160780729893681,1961513030096302859,1960067609419428275,12697366587302951738,12890845347421315841,6031792401030427996,16021081030377000869,12905963244508754225,13509597645017127729]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_12 : List (List Nat) := [[w403,w0,w1,w2,w5,w224],[w12,w0,w1,w2,w5,w224,w269],[w0,w1,w2,w5,w224,w269],[w404,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_12 : LevelN true s18_T 7 s18_d_7_12 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 186 [6246241260709016293,6141594548098638366,6282054318037531894,7016996763845308782,3123163902107801006,6570564211182666213,825492718943028569,6293142194420945081,4635013645056729175,196648418600304640,7928028592148972687,12682201466119782402,3315219975919447555,16501200045643333634,194113684084432385,222]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_13 : List (List Nat) := [[w12,w0,w274,w1,w2,w5,w224],[w0,w274,w1,w2,w5,w224],[w12,w1,w2,w11,w5,w224],[w150,w12,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_13 : LevelN true s18_T 7 s18_d_7_13 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 222 [6438280174396125013,16520687041421605718,826820081791366513,5068033995937905591,17715850157887970133,6153419394687425317,7377377940115686982,6869491792882656866,5397116608790985107,5918544807980246340,4491095106563235694,3509160838441949071,10595724224707474500,13239377521448357643,12557494029463622731,8473339464084312869,3509169507297071895,7281748538696102667,7]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_14 : List (List Nat) := [[w12,w0,w6,w1,w2,w5,w224],[w7,w12,w0,w1,w2,w5,w224],[w12,w0,w257,w1,w2,w5,w224],[w12,w0,w1,w2,w5,w224,w250],[w238,w12,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_14 : LevelN true s18_T 7 s18_d_7_14 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 292 [6566887164251088145,13740801395180900955,4703188764959184062,12889660518781621685,8190061407420660496,13398403222307147953,1228087710264414388,5827388586789112587,2919237506953598456,17294021240174981683,795748112415602776,1464040486146717279,6989880195915448404,5860421235245060513,1804586724930704404,16073764588449493169,16073542169010239824,12696499965813791056,3707340410417493602,833367653179802947,4685152205976353753,1459541561788417028,11893427976696564497,3104686656978820049,1202990416405725201,8058654]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_15 : List (List Nat) := [[w277,w12,w0,w1,w2,w5,w224],[w12,w0,w1,w400,w2,w5,w224],[w239,w12,w0,w1,w2,w5,w224],[w0,w1,w65,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_15 : LevelN true s18_T 7 s18_d_7_15 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 219 [13651630168779922935,1275941427082213271,479186972298697523,7349363539040263008,12642010651443286239,2440793433494286519,7395503341446846291,8383262105939607658,13218266602477652820,13220509967023830971,16071951949405555600,6128067930854466849,12733770763657822389,9840568646274773179,3108058904386449586,13333892651133840230,795853699536357616,1375535630668447303,4256943578445709331,8072524375223460259]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_16 : List (List Nat) := [[w66,w0,w1,w2,w5,w224],[w0,w1,w2,w5,w224,w405],[w406,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_16 : LevelN true s18_T 7 s18_d_7_16 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 118 [12194362104036074980,3324820075771453537,8070814546853242340,2460128809886709218,16153191590660149220,733523857531658354,434003774389878843,4252436401110386176,16320556738086576640,528307315547745]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_17 : List (List Nat) := [[w253,w1,w2,w11,w5,w224],[w234,w1,w2,w11,w5,w224],[w0,w6,w1,w11,w5,w224],[w19,w0,w1,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_17 : LevelN true s18_T 7 s18_d_7_17 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 279 [306846087875261156,6345448291189151204,17849940911488261647,10419833120737986474,6521240779182049967,17502518703586052696,6124930836599218362,11068914417027404325,13527607932977360464,689217526303228023,5764676080654217360,2259437308718614352,13602474109814528797,3220016562873679045,3022726802934212290,1161701251540442914,3647687004871828979,3021918232694502047,3752099105091989825,7786977473469296923,3593620796919999515,2461517499416124180,11507255569529181889,1275980904100737457,3581325111146517267,31900443]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_18 : List (List Nat) := [[w0,w215,w1,w2,w11,w5,w224],[w0,w215,w1,w2,w5,w224],[w216,w0,w1,w2,w11,w5,w224],[w216,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_18 : LevelN true s18_T 7 s18_d_7_18 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 289 [12923956898124014644,4925603328392975701,1374442869300712754,4376572729898193331,2685752337876343992,6175936701323695195,16526897494975952219,4255562050265428497,7133987003297381323,3544648239778175793,2473635953503641291,5990407921863050290,277803376921228235,12818185851694371696,9621245933806413105,9390611268174624133,3767875930938490895,4268230934046334772,7199842395355526067,17900455977812636127,6364527974939841792,17573641636298815576,7724154061719712677,4384307835210512051,14786091090590616888,7064939]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_19 : List (List Nat) := [[w0,w257,w1,w2,w11,w5,w224],[w0,w1,w2,w11,w5,w224,w250],[w238,w0,w1,w2,w11,w5,w224],[w277,w0,w1,w2,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_19 : LevelN true s18_T 7 s18_d_7_19 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 267 [4521979257574516,9305126340827023216,8576012543377626486,1239356441349263051,233047811614147825,11991528057203527984,7152242884029122151,5788255837076258867,2306690733484031536,2162681282855706656,339183110853877507,505599449737727152,2163225219101098018,792716052287200760,13769526136809783307,7361978200567590912,3759947957391187755,2536005092520506709,4746568973331686194,3520464104006077240,230071567910400000,3907562282613158659,12294]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_20 : List (List Nat) := [[w0,w1,w11,w5,w224,w226],[w239,w0,w1,w11,w5,w224],[w0,w1,w2,w343,w11,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_20 : LevelN true s18_T 7 s18_d_7_20 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 216 [3132582441539287767,4612165523994577399,3652910998994754331,3580368022512104331,12683855204221412139,195400809544169009,9089022367605371568,3325664938108838468,10994200941613441247,116955844672891023,13799506579915628400,8264774777710703282,12683969120981190400,9513015664126733153,9347254389915526180,2756730154851187187,12804608425806275716,17633860608292029313,384218863691650377]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_21 : List (List Nat) := [[w0,w1,w2,w343,w5,w224],[w0,w1,w2,w5,w224,w407],[w340,w0,w1,w2,w11,w5,w224],[w340,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_21 : LevelN true s18_T 7 s18_d_7_21 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 242 [2323898390440597592,122072544118724182,16637455869371348582,7062880487798992901,434064102613475398,2159025476632556262,5899748866578011636,16157282356994301982,16146844967984504306,2323857661126488237,2450611165513138210,21124575001723908,6348673619513901144,12682893358310481797,289643377535057921,3827479142199329312,2323927915065896960,9619689492248244224,12889394356554309125,71498225533762210]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_22 : List (List Nat) := [[w408,w0,w1,w2,w5,w224],[w0,w1,w146,w2,w5,w224],[w0,w147,w1,w2,w5,w224],[w0,w1,w2,w149,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_22 : LevelN true s18_T 7 s18_d_7_22 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 221 [11481176635178569728,6220514776767903061,360338892748088677,3473967462765256755,10330771562665369606,16472184202557801033,1376713571928665082,1951521088726307603,243655328983654691,8312579720296030977,16439339463154392939,12943665635295105151,3558689244587440915,8292095795011891483,16108094984228483851,1966801933534786656,13437236781308857115,33679970116785]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_23 : List (List Nat) := [[w0,w1,w2,w5,w224,w409],[w0,w1,w2,w356,w5,w224],[w150,w234,w1,w2,w5,w224],[w150,w0,w1,w2,w5,w224,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_23 : LevelN true s18_T 7 s18_d_7_23 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 220 [4910124415754190820,506424072358507232,742533187628828462,4775014752427442235,10745015203951390878,7352336419452689910,12683832020724463136,4919729277275889665,5973017702594535430,8598572373731419364,6292097616781107061,13237593190779864135,16181592271976009207,11268903667543507057,4632162237128780595,233432773967233024,440165495741955,135241188639235]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_24 : List (List Nat) := [[w238,w150,w0,w1,w2,w5,w224],[w0,w1,w10,w2,w5,w224],[w20,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_24 : LevelN true s18_T 7 s18_d_7_24 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 179 [4918459542719759424,8863647158423783760,1713075412325500080,89510146700518065,6143848053071893771,16307535098617836002,5418027486617404406,12835826238261157899,16168127393430746016,13110583662731994673,4692280318185746978,1894673024112269538,16308965064950357510,13020256326340908307,2477506589994208023,2063616862]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_25 : List (List Nat) := [[w0,w1,w2,w5,w224,w410],[w0,w411,w1,w2,w5,w224],[w19,w13,w0,w1,w5,w224],[w13,w0,w257,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_25 : LevelN true s18_T 7 s18_d_7_25 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 227 [5971872417111496535,13448507022848819264,7052406133547281922,1038638519483940,8463675472826475067,27112721238867493,4253092266842914912,16293462590537860016,1338165032718049890,13371637617261809940,2792839927771307508,2283882661458084850,11236482492337879808,2159196755848790091,282232518476406,281837165218310,8609681232994799730,1160032280857419,123789063]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_26 : List (List Nat) := [[w277,w13,w0,w1,w2,w5,w224],[w13,w0,w1,w5,w224,w226],[w0,w1,w289,w2,w5,w224],[w278,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_26 : LevelN true s18_T 7 s18_d_7_26 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 215 [2451650921712611872,13196110478536885588,2746615437520751483,11236496136508301312,603727670137059711,16312850071368610336,3317316163170476549,3315978329096470532,2459493486094279135,3896479075250782180,4184461640515851825,17667639162728329531,7180459587070563853,12732265365404664862,17559881748849564433,5071071296408430093,12794243165309841220,11484643103585930000,13792943321381561879,3039418]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_27 : List (List Nat) := [[w0,w1,w2,w291,w5,w224],[w0,w1,w291,w5,w224],[w412,w0,w1,w5,w224],[w365,w0,w1,w2,w224],[w253,w1,w2,w5,w224,w413]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_27 : LevelN true s18_T 7 s18_d_7_27 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 158 [4305166246208613604,7052424131559666459,4084890065450507071,6945547900775564854,12132921628242084275,5989823129600091059,1953197873162379270,6980410879551697375,7545314011872616299,1144528299903115702,459374082900336192,4820723685837104224,5437848019382782878,4899933868295350950,16174361532843482096,293162999839]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_28 : List (List Nat) := [[w253,w0,w6,w1,w2,w5,w224],[w253,w0,w1,w2,w18,w5,w224],[w19,w253,w0,w1,w2,w5,w224],[w7,w253,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_28 : LevelN true s18_T 7 s18_d_7_28 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 291 [4632358894414472192,13542424278323278368,5429950179738067456,335269615422692171,17703666142632325380,722264794629931228,12939416993247658270,3754657664406260785,7713623511632228548,11067158338160323468,888498720475486476,1004601784336449689,10405173754895243718,1774155762345909744,1582766732488217009,2160058101356625988,1959384563140526344,2158544797706560017,1806259627026911607,9358339443344343296,180670995906961441,2160039409868145728,2157367206130999352,5442684174406385894,62197176096196683,235355349516416]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_29 : List (List Nat) := [[w253,w0,w1,w2,w5,w224,w250],[w238,w253,w0,w1,w2,w5,w224],[w253,w0,w1,w2,w5,w224,w226],[w239,w253,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_29 : LevelN true s18_T 7 s18_d_7_29 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 235 [5124516248171001344,434217373728661984,5044038592171868095,7124800163972923392,17655333324819793408,16168031376745168908,1288125279521218065,6989605320457813089,12390306571039543296,7366875662101098594,17327484675379562150,288235186521767945,5622330846980671828,9358286826772652038,293027885367305,2357254102588458502,7210094100073987846,7301345148168806,3316344836014997606]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_30 : List (List Nat) := [[w234,w1,w2,w5,w224,w413],[w0,w414,w1,w2,w5,w224],[w415,w0,w1,w2,w5,w224],[w416,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_30 : LevelN true s18_T 7 s18_d_7_30 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 230 [16157576540859531749,16167957711187615329,1536102687001625665,16163420511395729493,1420781366723852065,1202574626163632699,650521663675808272,5598507890408824330,13232455431314678240,15809675662201600819,15806989966829245269,11775570110415589383,11532062794119847431,1945556894992039968,4620693471147107296,6485188962369871936,16187872440471773271,7]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_31 : List (List Nat) := [[w0,w1,w371,w2,w5,w224],[w0,w417,w1,w2,w5,w224],[w0,w1,w2,w418,w5,w224],[w419,w234,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_31 : LevelN true s18_T 7 s18_d_7_31 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 184 [3459965971294363620,2319881686172176385,4256943577405002163,2162575571209445795,1274714410835025930,1919572733631471643,14560138742051839494,16185967877663336977,7944987745817591969,11529690151559213792,16186746594490595507,16150717644435817398,16480955771475944513,2163511573743002626,15997320367991711077]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_32 : List (List Nat) := [[w419,w0,w1,w2,w18,w5,w224],[w419,w19,w0,w1,w2,w5,w224],[w234,w0,w1,w293,w2,w5,w224],[w0,w1,w293,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_32 : LevelN true s18_T 7 s18_d_7_32 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 245 [3476851480645873808,7713683056741319707,1153079856917906608,10571745683531895264,5584990273806721136,12682717161804468288,6142915048294719489,732698177963036676,17718568377695338782,6222096028466476316,6085494512687601238,10384853880878814837,8454194882213438985,7306374842940665940,7365271687022110069,12908270874279503414,3726230863787268913,8499472238967272554,8553140109665123]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_33 : List (List Nat) := [[w234,w255,w0,w1,w2,w5,w224],[w255,w0,w1,w2,w5,w224],[w0,w1,w2,w374,w5,w224],[w234,w0,w6,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_33 : LevelN true s18_T 7 s18_d_7_33 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 284 [2184755092192697589,8094468356140501849,6052910355444684100,2191447750736172885,17367526085224166721,12804044950208861380,4733053664169992480,9724768331482960351,17418503980900622143,798567689220375837,17734945952979007769,835020123044653341,145526226653901542,12899717143166538288,12918889936561500209,7161721047320042289,27080997972824832,318123581453769568,658088521325883906,2392275757059969503,378402750337880576,913963320490344517,432355588777283824,597514]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_34 : List (List Nat) := [[w7,w234,w0,w1,w2,w5,w224],[w234,w0,w1,w2,w5,w224,w250],[w238,w234,w0,w1,w2,w5,w224],[w239,w234,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_34 : LevelN true s18_T 7 s18_d_7_34 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 210 [6125461162394452482,459895547189286148,807001119289106336,13166592369947963538,9912686719265703094,2158128149068550880,6349495345547960361,1125927387951183,434120201765016580,4613181696754319456,2157538707709494788,8371911462307763960,2158919694982145536,11033238836981597304,7052742981906406896,2739879759954612703,7376906493384786662,3162807242752]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_35 : List (List Nat) := [[w0,w1,w8,w2,w5,w224],[w0,w1,w2,w5,w224,w248],[w420,w0,w1,w2,w5,w224],[w0,w6,w1,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_35 : LevelN true s18_T 7 s18_d_7_35 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 223 [6176372795217559387,13066350611647542619,2167341799829754972,13059120876956561409,1438304511218570579,17449917156814831360,3315417483634152221,2502063993821331460,14042444768562786994,12727981791770979843,360292377400377347,12709261640072168964,2172761910519282435,433299261214294502,1229220886159548958,2157418843441583345,1955283524551881177,14043060495314968354,1374464175767417384,3508763564653453791,30118424608813835]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_36 : List (List Nat) := [[w0,w6,w257,w1,w2,w5,w224],[w277,w0,w6,w1,w2,w5,w224],[w89,w0,w1,w2,w5,w224],[w19,w0,w1,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_36 : LevelN true s18_T 7 s18_d_7_36 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 244 [2314883286987112720,6917547036472654864,27022461554917536,16938357057619095570,729002666561417486,6573385255405875456,16947608485248491267,280053321866234859,2157279060461355056,4748201387391647770,5932737922586715429,5787219367610891093,13178969770389610070,12731879672658861552,16072021187654824123,833641683377763745,13509421649810733339,16262844867454024571,1952206944971987728,1959876294394552799,2461526266880299441,1959544242253672753,118246548910515]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_37 : List (List Nat) := [[w0,w257,w1,w2,w18,w5,w224],[w0,w1,w2,w18,w5,w224,w250],[w238,w0,w1,w2,w18,w5,w224],[w277,w0,w1,w2,w18,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_37 : LevelN true s18_T 7 s18_d_7_37 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 238 [3122952605321483,792635873884319922,11664124070723349259,792634677380780857,1004497412070269151,29949188043300854,55347075448248054,3459608951635771536,3652894295444291632,144728765524542262,16171019348179288576,49761825843054993,15716982913862991906,3394164954403374768,12686643646422846231,14092640655971102730,153159990225608704,12928487298298163968,11664045245497294256,7724521098207821873,3487531464669650739,66723312]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_38 : List (List Nat) := [[w0,w1,w18,w5,w224,w226],[w239,w0,w1,w18,w5,w224],[w0,w1,w2,w379,w18,w5,w224],[w0,w1,w2,w379,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_38 : LevelN true s18_T 7 s18_d_7_38 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 273 [11148972252804649785,2459440392966281913,17523517840449647531,3580363567223474973,439975307800419099,1945587041281913264,1945707989973379939,12817000633101705755,5733277704400088611,16071969527804506302,66422293875308193,52548656157106729,1972776866752896496,840766491513062923,52231963556645785,1959684863491616795,3580557080532136475,7713270881481071387,12913141604172893068,2195050727291860576,16597530813076189616,172931305234132995,459571799738180096,459479733115427682,12948664792190222438,136897022927453027,96]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_39 : List (List Nat) := [[w0,w1,w2,w5,w224,w421],[w333,w0,w1,w2,w18,w5,w224],[w333,w0,w1,w2,w5,w224],[w422,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_39 : LevelN true s18_T 7 s18_d_7_39 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 216 [3315417483629859641,262100611250782212,12682201468804636462,2335993787015835139,7039163257380274354,800263092851902128,1946030242260516873,16153016699807865600,554469763900878897,16150013954842706974,12682312726000697378,3146374697533013904,196648435789012464,6005061636730249006,12915028720111059014,208857939345616483,6931046656427372640,27028220704482051]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_40 : List (List Nat) := [[w0,w93,w1,w2,w5,w224],[w19,w0,w1,w2,w104,w224],[w0,w1,w2,w104,w224],[w423,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_40 : LevelN true s18_T 7 s18_d_7_40 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 238 [16086384760700596709,5931896380333121393,6141594556474661717,13481826412843566437,11074878255837157297,13526475414420175131,1952611367783177143,1052569206948737867,12816993445536182587,1808504329417731610,13524836560521599257,12902420618041793297,2808193073064123185,10498789990641300729,11565771233826267615,17634327721806613402,12311466926898072349,1993488939553305055,7133706298349326826,7183588006939401499,1369623591774183270,1373618802840180240,6919250875785609235]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_41 : List (List Nat) := [[w19,w0,w1,w2,w5,w224,w231],[w0,w1,w2,w5,w224,w231],[w424,w0,w1,w2,w5,w224],[w19,w0,w1,w2,w298,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_41 : LevelN true s18_T 7 s18_d_7_41 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 224 [9952374750322997531,12804211413447547691,123287903279972770,2314867807911674256,17296549378074353667,18891740233071073,1135993125774000,11722870423253157124,613530740916922,742533187628828162,16091365995552178235,13033483293450699201,12417858558165939,3105812485664415248,13681989754474836960,1945556901698149265,7037751796667147803,691611613397713158,3607719760734838555,4868206301492018]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_42 : List (List Nat) := [[w0,w1,w2,w298,w5,w224],[w19,w7,w0,w1,w5,w224],[w19,w0,w257,w1,w2,w5,w224],[w19,w0,w1,w2,w5,w224,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_42 : LevelN true s18_T 7 s18_d_7_42 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 229 [7234298740374962663,7629538572906085,7260329266974449666,12683832025019430432,17561082883104769,2170613933013065510,5409791682282197538,2162232625634980319,16315448505913295327,7061831960895923,1634811831582397209,12754229466526459454,80415942400958736,1297104958520345055,5409080099194606003,8133237117306782175,3460797175262412820,224628212080862000,648536158492664287,337805294669139971,2480]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_43 : List (List Nat) := [[w238,w19,w0,w1,w2,w5,w224],[w19,w277,w0,w1,w2,w5,w224],[w0,w50,w1,w2,w5,w224],[w50,w1,w2,w5,w224],[w425,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_43 : LevelN true s18_T 7 s18_d_7_43 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 247 [653028612328530400,7599966252031760,1153450370958733346,85016623059853584,80502943137448415,2175253685072687902,10475377041618908006,1493428930490794003,1393597934994046769,15561437975251394576,6149583194138468949,15372269134977073631,6141594556478399580,13495925917797703781,12402332873546222523,13474852695183626978,6102907834190485055,16077328404845557115,13969967562848151233,7425858416773296140,8863166676850564898,2038756404405084644,504532773668080412]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_44 : List (List Nat) := [[w0,w1,w229,w2,w224],[w0,w1,w2,w5,w224,w230],[w0,w1,w426,w2,w5,w224],[w7,w0,w257,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_44 : LevelN true s18_T 7 s18_d_7_44 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 192 [14180240928271562559,10511120296326587044,1135433901725732008,2173550465441930736,12818010896939153471,2667256897261976226,2098100046043687710,3314666791664541792,137115850330094346,3315183817865822212,2751138510229876230,16611079690788898,16086296989224035810,17343486413242235329,18014510788528626205,12920558541166672925,2450007803894112256,5425442319252523787,216177313488896003,487647]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_45 : List (List Nat) := [[w7,w277,w0,w1,w2,w5,w224],[w7,w0,w1,w5,w224,w226],[w0,w1,w427,w2,w5,w224],[w238,w0,w257,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_45 : LevelN true s18_T 7 s18_d_7_45 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 222 [27868232890384898,566047123560907231,3692134282960387,37035262477147632,3941531483300032562,3705058418687673195,3369219814978499040,2451895796122131262,6776100585234178288,16162607566683681611,6259536542362895542,1592331518289925934,5931721561527644539,6076576721706236762,16073350258954430101,17295518213719721425,2163647426723176873,2163909365505443345,412585320801]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_46 : List (List Nat) := [[w238,w0,w257,w2,w5,w224],[w0,w257,w1,w2,w300,w5,w224],[w0,w257,w1,w300,w5,w224],[w0,w1,w2,w300,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_46 : LevelN true s18_T 7 s18_d_7_46 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 237 [2166231862613861856,6989593485138858464,1663648413274629654,17322587305382713111,2159025347828514860,6917723688723886989,1591460267274993718,1591484906646935319,2508336136308790806,7625120965686271585,17754903187008041318,8073603368520953117,12985342393579155891,3034846019135629137,3729874522998518195,7147219438451949570,1947245758812200198,13131153027790347760,432457929195940403]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_47 : List (List Nat) := [[w0,w1,w300,w5,w224],[w302,w0,w257,w1,w2,w5,w224],[w302,w0,w257,w1,w5,w224],[w302,w0,w1,w5,w224],[w260,w0,w257,w1,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_47 : LevelN true s18_T 7 s18_d_7_47 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 253 [8545131218431612823,3251020251710742375,15123049194486326813,13627313811939007846,508923052452479718,16168028215645503926,17321444363163043681,13143358648676122924,6944551063509467236,17757992199770005600,16168028284280493612,1591510190733596177,1833210369909196288,7018321696882815462,6919330027718958854,7384935222450589666,6919300780224677451,16578795202859327494,3320867163154540049,16097661284045428503,16090066663145076945,2158925237694390497,82187822]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_48 : List (List Nat) := [[w260,w0,w1,w2,w224],[w277,w0,w257,w1,w2,w5],[w0,w257,w1,w2,w5,w224,w250],[w0,w257,w1,w2,w5,w250],[w0,w257,w2,w5,w224,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_48 : LevelN true s18_T 7 s18_d_7_48 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 226 [17811290581581326954,13192202155204671348,13970054022576908900,7004811191544079543,1600517546893851494,7140393532381401966,3896479089449899617,80632098479892017,15933155351821549920,433372948798530016,216174869971460575,1154610792560517222,2157226014139297886,2157253710205542478,16081824262232432926,2159442896088856033,217970694900756622,2189277383663164931,432451385242445792,85791670395359]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_49 : List (List Nat) := [[w0,w257,w1,w2,w5,w224,w226],[w239,w0,w257,w1,w2,w5,w224],[w428,w0,w1,w2,w5,w224,w250],[w305,w0,w1,w2,w5,w224,w250],[w305,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_49 : LevelN true s18_T 7 s18_d_7_49 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 262 [12709721579446560630,263010037849530369,459554207731670790,7268928416429118208,8142734754381170176,6917546667304673120,7061650844604039264,4681041158925524464,7349881601440261734,13142262241425585376,194411261751401986,11736621421998375982,3106928711729809920,3098532895512341350,1374248841445419,6869206456358022663,6133996268307109207,6075883962029003701,16547642667867082526,8843868591708511746,45047120407365376]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_50 : List (List Nat) := [[w238,w0,w1,w2,w5,w250],[w277,w0,w1,w2,w5,w224,w250],[w277,w0,w2,w5,w224,w250],[w429,w0,w1,w2,w5,w224],[w238,w0,w309,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_50 : LevelN true s18_T 7 s18_d_7_50 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 183 [16149366998561322464,8936007070309358097,244147785429367520,7052760220672686751,13836747338403558243,27130875120858679,6953522770779060998,6917564488233272800,2305907896248033312,11529244735352414944,4085785209272666777,1171221566204192480,1288062555559863008,1590298563192040218,1302571]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_51 : List (List Nat) := [[w238,w309,w1,w2,w5,w224],[w0,w309,w1,w2,w5,w224],[w309,w1,w2,w5,w224],[w238,w310,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_51 : LevelN true s18_T 7 s18_d_7_51 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 205 [10233816483981676288,11609718955287642122,16081794281326379697,5905719957569540065,13066531315809321045,17506992713823638871,5909203563306108229,4980423002441464666,650488783312060816,2256745277938081290,3647609860870229,6709794428113950981,729031223467433728,2162799914835579040,72586588148346369,12760885845997777375,3105814547300212898,5088]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_52 : List (List Nat) := [[w238,w310,w1,w2,w5,w224],[w310,w1,w2,w5,w224],[w0,w1,w2,w430,w5,w224],[w238,w277,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_52 : LevelN true s18_T 7 s18_d_7_52 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 162 [760553087293443840,3395133584967731712,16186694895366967296,16163170516636211733,13970106799056158282,126223967647287816,16144053414262349322,13105661394542415938,16154609371844845057,16150084439076429993,16100372936499847202,6945360280388894961,16645619112048226560,16167942342303940625,393316]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_53 : List (List Nat) := [[w238,w277,w0,w1,w2,w5],[w238,w277,w0,w2,w5,w224],[w0,w431,w1,w2,w5,w224],[w277,w0,w1,w2,w388,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_53 : LevelN true s18_T 7 s18_d_7_53 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 202 [17866306865092489695,2157523159271640605,87567331601310031,1252828724063122206,1158280619039590319,712095819561632531,136829832183940814,16545668875675905542,3338950056986469748,2673824615865208916,4991507178752030117,10842248661039180117,3460795530411993446,3906369315167155040,231428506812366263,3460512970149409539]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_54 : List (List Nat) := [[w0,w1,w2,w388,w5,w224],[w277,w0,w432,w1,w2,w5,w224],[w277,w0,w1,w2,w5,w224,w226],[w239,w277,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_54 : LevelN true s18_T 7 s18_d_7_54 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 240 [5999279601626420023,12899998635339881283,17519847113865687089,3487531038205512601,4267753696024081926,28765431903433654,3468334670280144694,3459612443500831584,3702013732649435184,2449966130899464192,2157277230906105904,14461013166064606,1689283118432304,40283868375162358,432356498660853723,6944588008941641734,6983427114597887586,12354322534]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_55 : List (List Nat) := [[w0,w1,w2,w433,w5,w224],[w0,w1,w2,w390,w5,w224],[w434,w0,w1,w2,w5,w224],[w330,w0,w1,w2,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_55 : LevelN true s18_T 7 s18_d_7_55 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 210 [6125004230758622581,7257098587473400290,6508302285224683008,7301465321122280763,3779050101146088960,2738299308021429301,12548770215709838190,12836014431111114975,3593985353903748000,10242334632822833254,2163445581414119073,5410531665079529830,27385630935900161,12008468688331465318,10013633887647178278,16312044576892281314,1]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_56 : List (List Nat) := [[w0,w1,w400,w5,w224,w226],[w335,w0,w1,w2,w5,w224],[w0,w286,w1,w2,w5,w224,w226],[w0,w286,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_56 : LevelN true s18_T 7 s18_d_7_56 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 253 [2729214781020053991,2729214781024050674,17428651420451849762,6124897838779739659,2368644868564000245,6031792513566986677,5876949386243736666,5899766477281252688,8072609679852810672,10608123412608582064,121652167936377747,11458004214332174880,231337464185335865,5855050330183567950,2157248132408219921,3611333847239868822,15122812747336438239,2333325556083564836,2157699974487368480,3547170548129837339,45563968822042650,10]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_57 : List (List Nat) := [[w290,w0,w1,w2,w5,w224,w226],[w290,w0,w1,w2,w5,w224],[w435,w0,w1,w5,w224,w226],[w0,w288,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_57 : LevelN true s18_T 7 s18_d_7_57 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 227 [7144401166531589011,10392394515668402867,216228513637742848,6431985380182852414,3581243375970541395,7181617649090703878,4122323543069237280,9358381854434209945,12946161947596853256,3472330154034723382,445300139242856928,2190776315771225646,16293467846323955168,6783923106279472979,685074175973741989,3311647655208506654,6031792535106639104,13527583898931692629,175966389731450]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_58 : List (List Nat) := [[w288,w1,w2,w5,w224],[w436,w1,w2,w5,w224],[w0,w1,w370,w2,w5,w224],[w0,w235,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_58 : LevelN true s18_T 7 s18_d_7_58 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 181 [11664976157133046495,11664973986606831541,17428649968213326715,2468572811573747240,1007523047443430978,837680930188458679,16307732391307971379,16069028317166791585,52407893884807569,3724674476074214174,11532133313974132922,2157824423078482241,16068872147133670052,11623265835639777937,16114918759617852623,16077294402776572674,1288639850997770737,11465586171176897786,167814626]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_59 : List (List Nat) := [[w239,w435,w0,w1,w5,w224],[w0,w437,w1,w2,w5,w224],[w0,w1,w438,w2,w5,w224],[w0,w439,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_59 : LevelN true s18_T 7 s18_d_7_59 := levelStep_fast (nl := 371) (nx := s18_x_6) (decHints s18_P 176 [16150590934828838946,16654909981012975714,5789060792127069793,8070579038178238494,4252436674994249728,7471999685905883136,4653123854467467190,3317295239815774208,3315298052157951494,3315212291539667458,361570058475875842,4470128371172249604,265777249237467654,16154747480748982794,15]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_d_7 : List (List Nat) := (((((s18_d_7_0 ++ (s18_d_7_1 ++ s18_d_7_2)) ++ ((s18_d_7_3 ++ s18_d_7_4) ++ (s18_d_7_5 ++ s18_d_7_6))) ++ (((s18_d_7_7 ++ s18_d_7_8) ++ (s18_d_7_9 ++ s18_d_7_10)) ++ ((s18_d_7_11 ++ s18_d_7_12) ++ (s18_d_7_13 ++ s18_d_7_14)))) ++ (((s18_d_7_15 ++ (s18_d_7_16 ++ s18_d_7_17)) ++ ((s18_d_7_18 ++ s18_d_7_19) ++ (s18_d_7_20 ++ s18_d_7_21))) ++ (((s18_d_7_22 ++ s18_d_7_23) ++ (s18_d_7_24 ++ s18_d_7_25)) ++ ((s18_d_7_26 ++ s18_d_7_27) ++ (s18_d_7_28 ++ s18_d_7_29))))) ++ ((((s18_d_7_30 ++ (s18_d_7_31 ++ s18_d_7_32)) ++ ((s18_d_7_33 ++ s18_d_7_34) ++ (s18_d_7_35 ++ s18_d_7_36))) ++ (((s18_d_7_37 ++ s18_d_7_38) ++ (s18_d_7_39 ++ s18_d_7_40)) ++ ((s18_d_7_41 ++ s18_d_7_42) ++ (s18_d_7_43 ++ s18_d_7_44)))) ++ (((s18_d_7_45 ++ (s18_d_7_46 ++ s18_d_7_47)) ++ ((s18_d_7_48 ++ s18_d_7_49) ++ (s18_d_7_50 ++ s18_d_7_51))) ++ (((s18_d_7_52 ++ s18_d_7_53) ++ (s18_d_7_54 ++ s18_d_7_55)) ++ ((s18_d_7_56 ++ s18_d_7_57) ++ (s18_d_7_58 ++ s18_d_7_59))))))
set_option maxRecDepth 16384 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_7_0 (LevelN_append s18_l_7_1 s18_l_7_2)) (LevelN_append (LevelN_append s18_l_7_3 s18_l_7_4) (LevelN_append s18_l_7_5 s18_l_7_6))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_7 s18_l_7_8) (LevelN_append s18_l_7_9 s18_l_7_10)) (LevelN_append (LevelN_append s18_l_7_11 s18_l_7_12) (LevelN_append s18_l_7_13 s18_l_7_14)))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_15 (LevelN_append s18_l_7_16 s18_l_7_17)) (LevelN_append (LevelN_append s18_l_7_18 s18_l_7_19) (LevelN_append s18_l_7_20 s18_l_7_21))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_22 s18_l_7_23) (LevelN_append s18_l_7_24 s18_l_7_25)) (LevelN_append (LevelN_append s18_l_7_26 s18_l_7_27) (LevelN_append s18_l_7_28 s18_l_7_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_l_7_30 (LevelN_append s18_l_7_31 s18_l_7_32)) (LevelN_append (LevelN_append s18_l_7_33 s18_l_7_34) (LevelN_append s18_l_7_35 s18_l_7_36))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_37 s18_l_7_38) (LevelN_append s18_l_7_39 s18_l_7_40)) (LevelN_append (LevelN_append s18_l_7_41 s18_l_7_42) (LevelN_append s18_l_7_43 s18_l_7_44)))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_45 (LevelN_append s18_l_7_46 s18_l_7_47)) (LevelN_append (LevelN_append s18_l_7_48 s18_l_7_49) (LevelN_append s18_l_7_50 s18_l_7_51))) (LevelN_append (LevelN_append (LevelN_append s18_l_7_52 s18_l_7_53) (LevelN_append s18_l_7_54 s18_l_7_55)) (LevelN_append (LevelN_append s18_l_7_56 s18_l_7_57) (LevelN_append s18_l_7_58 s18_l_7_59))))))
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_7 : 246 = s18_d_7.length := by decide +kernel
def s18_d_8_0 : List (List Nat) := [[w16,w0,w1,w2,w5,w224],[w0,w1,w4,w2,w5,w224],[w17,w0,w1,w2,w5,w224],[w12,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_0 : LevelN true s18_T 8 s18_d_8_0 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 270 [4775023711202898660,5567659011378264900,16459880708245410884,17807169124210495192,14265066032547520369,11600181359237265183,6074164334982274935,6076574519622956445,11516905742632595700,8025686904379745273,17991126865111994864,4286084711186113843,11461930792586797301,17977127332253865723,13118839895992957222,4555096638612254279,4878438416128286278,2374598237213377595,18078840833986262084,6891617040431607554,8299891086108709085,4573114969881632095,5048426707882661755,17665898359496975684,17676900888640977744,17316327328120192979,1104773840125641794,5716286548208525135,5834333830552811921,10740914641061606223,8885876345596475771,505103]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_1 : List (List Nat) := [[w70,w0,w1,w2,w5,w224],[w0,w1,w2,w11,w5,w224],[w150,w0,w1,w2,w5,w224],[w13,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_1 : LevelN true s18_T 8 s18_d_8_1 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 266 [3287383809525425186,2459670042362657598,16303626892116895279,8408715029819579970,6077278324808099584,4991469301583326991,12806670682726617375,17702908444923836145,15982091856577875936,2613375310372208495,2976627762320821213,4308602742746755855,11885878272150142421,3223975616234607023,4911162491967652898,14935127426231035101,4031922586400336629,7944985553030738660,10055232787941370703,12833894821839992271,2483118967379598113,16318778004387013341,17447604723308503987,4819507272251220615,3111739012877206850,14046740772476910411,2462676395794232034,8061003]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_2 : List (List Nat) := [[w253,w0,w1,w2,w5,w224],[w0,w1,w2,w5,w224,w413],[w419,w0,w1,w2,w5,w224],[w234,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_2 : LevelN true s18_T 8 s18_d_8_2 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 257 [4910149498914010084,2182978227941997183,5715039289427114811,4692520236656914676,15560469734990176094,6874434702597947007,6874434726052306798,4991469317988126574,17673470689656782917,8908288314515191137,76282533888686715,157074070835265343,14963773462689219359,12641115672046222086,4919214207965021254,5296478643667289154,3886648191409745140,13866591643996128655,14943495106305329665,18234886185006481238,11110197278916775800,5120420931380383570,2446937851544270110,5120404034238657780,17985845455032295252,10328432285474820066,3343464873742241643]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_3 : List (List Nat) := [[w0,w6,w1,w2,w5,w224],[w0,w1,w2,w18,w5,w224],[w19,w0,w1,w2,w5,w224],[w7,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_3 : LevelN true s18_T 8 s18_d_8_3 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 269 [8069866838722933282,2227912006313317620,12962093250691206527,2315377021350460195,16946519976714940194,13106190629050900254,2427918029021954542,15357802031522585417,17479419713105217730,14038532053380768285,11500785591997618376,1955040330516115888,10023810944623292973,12622775273159072557,224609743323405820,3282048419194024415,16208933560668920716,2205406495836873289,12984405058498804539,8295065017205857785,18028436983511527903,8006037924053103389,18012131220861690299,12896887140028393816,4746560849564135913,16839436311448427296,16295182273762762273,4273391382351175489,4746714902308303419,4746550075686068772,12817848146669598934,3327878688115311812,13784194975060176686,13262523532369063940,21392420925456162]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_4 : List (List Nat) := [[w0,w257,w1,w2,w5,w224],[w0,w1,w2,w5,w224,w250],[w238,w0,w1,w2,w5,w224],[w277,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_4 : LevelN true s18_T 8 s18_d_8_4 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 297 [17857887735010686790,7477373921423324934,9003996626317438406,4746763349725929254,17388925767777590783,15883569392243582237,18285830406923500347,17519529480043255069,15881623974693617640,4177460149662171100,16099742417688683679,18239475080495888977,11286099797456736034,14203778588172483228,5899668361503117060,18058480817327279886,6846580381776854891,702678037948230139,7052357780757425674,13446626644498972834,17537543889994895107,17577720823838361117,10817070736879346143,11969987408546100127,4252447518935280368,18431860654885338362,8980274412372971314,17991611745177041532,333048645441855531,558653039422599231,16581681285752823306,2782215198164373750,13809714342829973983,17743447741241218604,10590044060820954201,10013322092187468535,15265023363074879647,11508374487738603107,4424291561513122294,13057189655027190]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8_5 : List (List Nat) := [[w0,w1,w400,w2,w5,w224],[w0,w1,w2,w5,w224,w226],[w239,w0,w1,w2,w5,w224],[w435,w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8_5 : LevelN true s18_T 8 s18_d_8_5 := levelStep_fast (nl := 246) (nx := s18_x_7) (decHints s18_P 280 [5124518180252231415,2476986715964957250,12962036055843216882,4268090996986000996,2842299096326349746,13772843349245592050,10912112080710934061,14108320719978164658,4625742491025510307,17445566107423809017,17296727339836885595,17345365451330234141,14039723343329554581,17303634551448019907,14963773436122493065,16090837802776804104,9358270989753778033,9358236082302296609,17448087502328643107,2482885546380758924,6891650101532566287,18024016689886523393,3971594366776250176,7638298204741832482,12638237652991205124,540958665904017165,4279458143165806751,1953200464977887728,17445567431579362930,7502757287411279489,13772722274916495794,393327]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
def s18_d_8 : List (List Nat) := ((s18_d_8_0 ++ (s18_d_8_1 ++ s18_d_8_2)) ++ (s18_d_8_3 ++ (s18_d_8_4 ++ s18_d_8_5)))
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := (LevelN_append (LevelN_append s18_l_8_0 (LevelN_append s18_l_8_1 s18_l_8_2)) (LevelN_append s18_l_8_3 (LevelN_append s18_l_8_4 s18_l_8_5)))
def s18_x_8 := toC16 s18_d_8
theorem s18_n_8 : 24 = s18_d_8.length := rfl
def s18_d_9 : List (List Nat) := [[w0,w1,w2,w5,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_9 : LevelN true s18_T 9 s18_d_9 := levelStep_fast (nl := 24) (nx := s18_x_8) (decHints s18_P 32 [9073888404812156332,18167435109665152571,18239081240928951712,18429261551585653311,2077476498688]) s18_cfg s18_l_8 s18_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 10 := lowSearch s18_B s18_l_9 (by decide +kernel)

def stop_T : Nat := 1083397120934342372
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[3,0,2,4,5],true) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,5,2,1,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,10,[5,4,0,1,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[3,0,2,4,5],true),(6148914691236517205,8,[4,5,2,1,3],false),(71777214294589695,10,[5,4,0,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[2,7,11,13,14,19,21,22,25,26,29,37,38,42,45,51,57],[0,3,12,17,18,34,49,50,53,54,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,128,2048,8192,16384,524288,2097152,4194304,33554432,67108864,536870912,137438953472,274877906944,4398046511104,35184372088832,2251799813685248,144115188075855872]
def stop_QM : List Nat := [1,8,4096,131072,262144,17179869184,562949953421312,1125899906842624,9007199254740992,18014398509481984,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 3 3 2047 17 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1]]
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w5,w224,w440]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 22 [2314885530818453985,617952972832]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17363346952775209243
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 1]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [8, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127489__k13

theorem PEqualNP.Outside.V_meta_127489__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363346952775209243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363346952775209243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127489__k13.upper, PEqualNP.Outside.V_meta_127489__k13.lower⟩
