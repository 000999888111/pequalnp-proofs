import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127858__k13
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


def w0 : Nat := 0x2a2a2a2a

def w1 : Nat := 0x88888888

def w2 : Nat := 0xa0a0a0a0

def w3 : Nat := 0xaaaa8888

def w4 : Nat := 0xaaaaaaaa

def w5 : Nat := 0xc0c0c0c0

def w6 : Nat := 0xcccccccc

def w7 : Nat := 0xf0f0f0f0

def w8 : Nat := 0xffff0000

def w9 : Nat := 0xffffcccc

def w10 : Nat := 0x2222aaaaaaaa

def w11 : Nat := 0x888800008888

def w12 : Nat := 0x8888cccccccc

def w13 : Nat := 0xa0a0aaaaaaaa

def w14 : Nat := 0xaaaa00000000

def w15 : Nat := 0xaaaa0000aaaa

def w16 : Nat := 0xaaaaaaaaaaaa

def w17 : Nat := 0xaaaacccceeee

def w18 : Nat := 0xc0c0cccccccc

def w19 : Nat := 0xcccc00000000

def w20 : Nat := 0xcccc0000cccc

def w21 : Nat := 0xf0f00000f0f0

def w22 : Nat := 0xf0f0f0f0f0f0

def w23 : Nat := 0xff000000ff00

def w24 : Nat := 0xffff00000000

def w25 : Nat := 0xffffffff0000

def w26 : Nat := 0xcc00cc00cc00cc

def w27 : Nat := 0xa0a0a0a0a0a0a0a

def w28 : Nat := 0xa0a0a0aaaaaaaaa

def w29 : Nat := 0xaaa0aaa0aaa0aaa

def w30 : Nat := 0xc0c0c0c0c0c0c0c

def w31 : Nat := 0xc0c0c0ccccccccc

def w32 : Nat := 0xccc0ccc0ccc0ccc

def w33 : Nat := 0xeee0eee0eee0eee

def w34 : Nat := 0xf000f000f000f00

def w35 : Nat := 0x20202020aaaaaaaa

def w36 : Nat := 0x2222222200000000

def w37 : Nat := 0x2222222222222222

def w38 : Nat := 0x22222222aaaaaaaa

def w39 : Nat := 0x2222aaaa2222aaaa

def w40 : Nat := 0x22aa22aa22aa22aa

def w41 : Nat := 0x2a2a2a2a00000000

def w42 : Nat := 0x2a2a2a2a0a0a0a0a

def w43 : Nat := 0x2a2a2a2a2a2a2a2a

def w44 : Nat := 0x2a2a2a2aaaaaaaaa

def w45 : Nat := 0x2f2f2f2f00000000

def w46 : Nat := 0x3000300030003000

def w47 : Nat := 0x3030303030303030

def w48 : Nat := 0x30303030babababa

def w49 : Nat := 0x30303030f0f0f0f0

def w50 : Nat := 0x3030f0f03030f0f0

def w51 : Nat := 0x30f030f030f030f0

def w52 : Nat := 0x3232323232323232

def w53 : Nat := 0x3300330033003300

def w54 : Nat := 0x3333000033330000

def w55 : Nat := 0x3333333300000000

def w56 : Nat := 0x33333333cccccccc

def w57 : Nat := 0x3333ffff00000000

def w58 : Nat := 0x3f003f003f003f00

def w59 : Nat := 0x3f3f3f3f00000000

def w60 : Nat := 0x44444444cccccccc

def w61 : Nat := 0x4444c4c44444c4c4

def w62 : Nat := 0x4444cccc44444444

def w63 : Nat := 0x44cc44cc44cc44cc

def w64 : Nat := 0x4c4c4c4c4c4c4c4c

def w65 : Nat := 0x4c4c4c4ccccccccc

def w66 : Nat := 0x5000500050005000

def w67 : Nat := 0x5050505050505050

def w68 : Nat := 0x50505050f0f0f0f0

def w69 : Nat := 0x5050f0f05050f0f0

def w70 : Nat := 0x5050f0f0f0f0f0f0

def w71 : Nat := 0x50f050f050f050f0

def w72 : Nat := 0x5555550055555500

def w73 : Nat := 0x55555500ffffff00

def w74 : Nat := 0x5555555500000000

def w75 : Nat := 0x5555777700000000

def w76 : Nat := 0x5555f5f500000000

def w77 : Nat := 0x5555ffff00000000

def w78 : Nat := 0x7070707070707070

def w79 : Nat := 0x70707070f0f0f0f0

def w80 : Nat := 0x7575757500000000

def w81 : Nat := 0x7777555500000000

def w82 : Nat := 0x7777777700000000

def w83 : Nat := 0x7777777777770000

def w84 : Nat := 0x7777777788888888

def w85 : Nat := 0x7f7f7f7f00000000

def w86 : Nat := 0x8080808080808080

def w87 : Nat := 0x80808080aaaaaaaa

def w88 : Nat := 0x80808080f0f0f0f0

def w89 : Nat := 0x8888888800000000

def w90 : Nat := 0x8888888808080808

def w91 : Nat := 0x8888888822222222

def w92 : Nat := 0x8888888888880000

def w93 : Nat := 0x8888888888888888

def w94 : Nat := 0x88888888aaaaaaaa

def w95 : Nat := 0x88888888f8f8f8f8

def w96 : Nat := 0x8888aaaa00000000

def w97 : Nat := 0x8888aaaa8888aaaa

def w98 : Nat := 0x8a8a8a8a00000000

def w99 : Nat := 0x8a8a8a8a0a0a0a0a

def w100 : Nat := 0x8a8a8a8a8a8a8a8a

def w101 : Nat := 0x8f8f8f8f00000000

def w102 : Nat := 0xa000a000a000a000

def w103 : Nat := 0xa0a0a0a000000000

def w104 : Nat := 0xa0a0a0a0a0a0a0a0

def w105 : Nat := 0xa0aaa0aaa0aaa0aa

def w106 : Nat := 0xa0f0a0f0a0f0a0f0

def w107 : Nat := 0xa2a2a2a2a2a2a2a2

def w108 : Nat := 0xaa00aa00aa00aa00

def w109 : Nat := 0xaaaa000000000000

def w110 : Nat := 0xaaaa0000aaaa0000

def w111 : Nat := 0xaaaa0000aaaaaaaa

def w112 : Nat := 0xaaaa0a0aaaaa0a0a

def w113 : Nat := 0xaaaa0a0aeeeecece

def w114 : Nat := 0xaaaa2a2a22222222

def w115 : Nat := 0xaaaa888800000000

def w116 : Nat := 0xaaaa8888aaaa8888

def w117 : Nat := 0xaaaaaa00aaaaaa00

def w118 : Nat := 0xaaaaaaaa00000000

def w119 : Nat := 0xaaaaaaaa0000aaaa

def w120 : Nat := 0xaaaaaaaa0a0a0a0a

def w121 : Nat := 0xaaaaaaaa22222222

def w122 : Nat := 0xaaaaaaaa2a2a2a2a

def w123 : Nat := 0xaaaaaaaa80808080

def w124 : Nat := 0xaaaaaaaa88888888

def w125 : Nat := 0xaaaaaaaaaaaa0000

def w126 : Nat := 0xaaaaaaaaaaaaaaaa

def w127 : Nat := 0xaf00af00af00af00

def w128 : Nat := 0xc0c0c0c000000000

def w129 : Nat := 0xc0c0c0c0c0c0c0c0

def w130 : Nat := 0xc0c0c0c0e0e0e0e0

def w131 : Nat := 0xc0c0c0c0eaeaeaea

def w132 : Nat := 0xc0c0c0c0f0f0f0f0

def w133 : Nat := 0xc0c0f0f0c0c0f0f0

def w134 : Nat := 0xc0ccc0ccc0ccc0cc

def w135 : Nat := 0xc0f0c0f0c0f0c0f0

def w136 : Nat := 0xc444c444c444c444

def w137 : Nat := 0xc4c4c4c444444444

def w138 : Nat := 0xc4c4c4c4c4c4c4c4

def w139 : Nat := 0xcc00cc00cc00cc00

def w140 : Nat := 0xcc40cc40cc40cc40

def w141 : Nat := 0xcc44cc44cc44cc44

def w142 : Nat := 0xcccc0000cccc0000

def w143 : Nat := 0xcccc0000cccccccc

def w144 : Nat := 0xcccc0c0ccccc0c0c

def w145 : Nat := 0xcccc444400000000

def w146 : Nat := 0xcccc4444cccc4444

def w147 : Nat := 0xcccc4444cccccccc

def w148 : Nat := 0xcccccccc00000000

def w149 : Nat := 0xcccccccc00008888

def w150 : Nat := 0xcccccccc0000c0c0

def w151 : Nat := 0xcccccccc0c0c0c0c

def w152 : Nat := 0xcccccccc44444444

def w153 : Nat := 0xcccccccccccc0000

def w154 : Nat := 0xcccccccccccccccc

def w155 : Nat := 0xcccccccceeeeeeee

def w156 : Nat := 0xcccceeee0000aaaa

def w157 : Nat := 0xccccffff00000000

def w158 : Nat := 0xcf00cf00cf00cf00

def w159 : Nat := 0xcfcfcfcf00000000

def w160 : Nat := 0xd0d0d0d0d0d0d0d0

def w161 : Nat := 0xd0d0d0d0f0f0f0f0

def w162 : Nat := 0xd5d5d5d500000000

def w163 : Nat := 0xd5d5d5d52a2a2a2a

def w164 : Nat := 0xdcdcdcdcdcdcdcdc

def w165 : Nat := 0xdddd555500000000

def w166 : Nat := 0xdddddddd00000000

def w167 : Nat := 0xe0e0e0e0e0e0e0e0

def w168 : Nat := 0xeaeaeaeac0c0c0c0

def w169 : Nat := 0xeaeaeaeaeaeaeaea

def w170 : Nat := 0xeeaaeeaaeeaaeeaa

def w171 : Nat := 0xeeeeeeeeeeeeeeee

def w172 : Nat := 0xf000f000f000f000

def w173 : Nat := 0xf0f00000f0f00000

def w174 : Nat := 0xf0f0f0f000000000

def w175 : Nat := 0xf0f0f0f00000f0f0

def w176 : Nat := 0xf0f0f0f030303030

def w177 : Nat := 0xf0f0f0f050505050

def w178 : Nat := 0xf0f0f0f0c0c0c0c0

def w179 : Nat := 0xf0f0f0f0f0f0f0f0

def w180 : Nat := 0xf222f222f222f222

def w181 : Nat := 0xf2f2f2f2f2f2f2f2

def w182 : Nat := 0xfaaafaaafaaafaaa

def w183 : Nat := 0xfafafafafafafafa

def w184 : Nat := 0xfcccfcccfcccfccc

def w185 : Nat := 0xfcf0fcf0fcf0fcf0

def w186 : Nat := 0xff00ff00ff00ff00

def w187 : Nat := 0xff00ff00fff0fff0

def w188 : Nat := 0xff50ff50ff50ff50

def w189 : Nat := 0xffff000000000000

def w190 : Nat := 0xffff0000ffff0000

def w191 : Nat := 0xffff0f0f00000000

def w192 : Nat := 0xffff555500000000

def w193 : Nat := 0xffff777700000000

def w194 : Nat := 0xffff888800000000

def w195 : Nat := 0xffff8888ffff8888

def w196 : Nat := 0xffffcccc00000000

def w197 : Nat := 0xffffcccc55554444

def w198 : Nat := 0xffffccccffff0000

def w199 : Nat := 0xffffccccffffcccc

def w200 : Nat := 0xffffff000f0f0f00

def w201 : Nat := 0xffffff00ffffff00

def w202 : Nat := 0xffffffff00000000

def w203 : Nat := 0xffffffff0000aaaa

def w204 : Nat := 0xffffffff0000f0f0

def w205 : Nat := 0xffffffff22222222

def w206 : Nat := 0xffffffff2a2a2a2a

def w207 : Nat := 0xffffffff30303030

def w208 : Nat := 0xffffffff33330000

def w209 : Nat := 0xffffffff88888888

def w210 : Nat := 0xffffffffaaaa0000

def w211 : Nat := 0xffffffffc0c0c0c0

def w212 : Nat := 0xffffffffcccc0000

def w213 : Nat := 0xffffffffcccccccc

def w214 : Nat := 0xffffffffffff0000

def n14_T : Nat := 0x6a6a6a6a6a6a6a6a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,64]
def n14_QM : List Nat := [1,4,16,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w126,w129]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w126,w129,w154],[w126,w129],[w30,w126,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 64 [0]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 3 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 3) (nx := n14_x2) (hintWords 8 21 [0x5458]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0x6e6e6e6e6e6e6e6e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32,64]
def n15_QM : List Nat := [1,16,0x80]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d1_0 : List (List Nat) := [[w107,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1_0 : LevelN true n15_T 1 n15_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_d1 : List (List Nat) := n15_d1_0
theorem n15_l1 : LevelN true n15_T 1 n15_d1 := n15_l1_0
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2_0 : List (List Nat) := [[w104,w126,w154],[w27,w126,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 64 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 32 [0xe4]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0x3e3e3e3e3e3e3e3e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,16,32]
def n16_QM : List Nat := [1,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 7 5 3 8 0x1249 0x7fff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w154,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w154,w171,w179],[w27,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 64 [1]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 32 [0x6c]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x1e1e1e1e1e1e1e1e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16]
def n17_QM : List Nat := [1,32,64,0x80]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d1_0 : List (List Nat) := [[w171,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1_0 : LevelN true n17_T 1 n17_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_d1 : List (List Nat) := n17_d1_0
theorem n17_l1 : LevelN true n17_T 1 n17_d1 := n17_l1_0
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2_0 : List (List Nat) := [[w126,w171,w179],[w171,w179],[w37,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 64 [0]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 3 = n17_d2.length := by decide +kernel
def n17_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 3) (nx := n17_x2) (hintWords 8 21 [0x5458]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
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

def n18_T : Nat := 0x1efa1efa1efa1efa
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n18_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d5_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff40000ffaa010]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x9898989898989898
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,16,0x80]
def n19_QM : List Nat := [1,2,4,32,64]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 31 3 5 32 0x421 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w52,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w126,w154,w183],[w47,w126,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [0]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0x2e2e2e2e2e2e2e2e
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32]
def n21_QM : List Nat := [1,16,64,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 15 4 4 16 0x1111 0xffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d2_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 1) rfl rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 1 = n21_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 3 :=
  lowSearch n21_B n21_l2 (by decide +kernel)

def n22_T : Nat := 0xacacacacacacacac
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,32,0x80]
def n22_QM : List Nat := [1,2,16,64]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 15 4 4 16 0x1111 0xffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d2_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 1) rfl rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 1 = n22_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 3 :=
  lowSearch n22_B n22_l2 (by decide +kernel)

def n23_T : Nat := 0x2c2c2c2c2c2c2c2c
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,32]
def n23_QM : List Nat := [1,2,16,64,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 31 3 5 32 0x421 0x7fff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w154,w167],[w164,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 2 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w154,w171,w179],[w37,w154,w179],[w104,w154,w179],[w67,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 2) (nx := n23_x1) (hintWords 2 64 [2]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 4 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 4) (nx := n23_x2) (hintWords 4 32 [0xe4]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x2ce42ce42ce42ce4
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n24_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n24_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n24_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s4 : SliceProp true n24_R n24_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,4,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
  · exact n24_s4
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(4,[]),(1,[(3,0,2)]),(4,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(4,[(2,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(0,[(2,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,32,64,0x80,0x400,0x800,0x2000]
def n24_QM : List Nat := [1,2,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w64,w126,w139,w179],[w126,w138,w139,w179],[w40,w139,w141,w179],[w40,w51,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [12]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 4 = n24_d3.length := by decide +kernel
def n24_d4_0 : List (List Nat) := [[w86,w126,w154,w179,w186],[w78,w126,w154,w179,w186],[w93,w104,w154,w179,w186],[w64,w126,w154,w179,w186],[w104,w126,w129,w154,w186],[w30,w104,w126,w154,w186],[w104,w126,w139,w154,w179],[w26,w104,w126,w154,w179],[w104,w126,w154,w172,w186],[w34,w104,w126,w154,w186],[w126,w138,w154,w179,w186],[w27,w126,w129,w154,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 16 16 [0x2f52647e11e35]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_d4_1 : List (List Nat) := [[w27,w126,w139,w154,w179],[w26,w27,w126,w154,w179],[w27,w126,w154,w172,w186],[w63,w126,w154,w179,w186],[w71,w126,w154,w179,w186],[w129,w154,w169,w179,w186],[w43,w126,w154,w179,w186],[w43,w129,w154,w179,w186],[w43,w154,w179,w186],[w107,w126,w154,w179,w186],[w40,w126,w154,w179,w186],[w40,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_1 : LevelN true n24_T 4 n24_d4_1 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 16 16 [0xaa9a9045585015f1,0xa0900]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_d4_2 : List (List Nat) := [[w51,w126,w154,w179,w186],[w139,w154,w170,w179],[w40,w126,w139,w154,w179],[w40,w139,w154,w179],[w126,w139,w154,w179,w185],[w51,w126,w139,w154,w179],[w29,w126,w154,w179,w186],[w32,w126,w154,w179,w186],[w105,w126,w154,w179,w186],[w105,w154,w179,w186],[w126,w134,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_2 : LevelN true n24_T 4 n24_d4_2 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 32 12 [0x390273b16702c00,0x882204820901ce9,0x46330001]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_d4 : List (List Nat) := (n24_d4_0 ++ (n24_d4_1 ++ n24_d4_2))
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := (LevelN_append n24_l4_0 (LevelN_append n24_l4_1 n24_l4_2))
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 35 = n24_d4.length := by decide +kernel
def n24_d5_0 : List (List Nat) := [[w93,w126,w154,w179,w186],[w104,w126,w154,w179,w186],[w27,w126,w154,w179,w186],[w108,w126,w154,w179,w186],[w126,w129,w154,w179,w186],[w30,w126,w154,w179,w186],[w126,w139,w154,w179,w186],[w126,w139,w154,w179],[w26,w126,w154,w179],[w126,w154,w172,w179,w186],[w34,w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 :=
  levelStep_fast (nl := 35) (nx := n24_x4) (hintWords 64 10 [0x1003c30ce042041,0x41090081041004,0x10008244104e0c3,0x1860830c2090004,0x430835d65544d2,0x1450031030c3603,0xdc6da0d90c20c3,0x7830c0740040100,0x100100000004000,0x6520a286009f08e,0xc10041000410c3,0x438c3083041043,0xc30d30031030c3,0x240800800410c1,0x400041001c1025,0x10010009830c0,0xa271c0004100004,0x1d41c1041041029,0x6b02a0011011da,0x44044104101041,0x355041041104104,0x2c08004104135b,0x10002d040100716,0xc30c00030c3100,0xc03043bee0c3082,0xc31000d70030c3,3]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 11 = n24_d5.length := by decide +kernel
def n24_d6_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 :=
  levelStep_fast (nl := 11) (nx := n24_x5) (hintWords 32 12 [0x110911404f1042e,0x25c36206b40cc32,0x304]) n24_cfg n24_l5 n24_len5 rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
def n24_x6 := toC16 n24_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len6 : 1 = n24_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 :=
  lowSearch n24_B n24_l6 (by decide +kernel)

def n25_T : Nat := 0x2cec2cec2cec2cec
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n25_B n21_B n21_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n25_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)

def n27_T : Nat := 0x8898889888988898
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n27_B n19_B n19_L (by decide +kernel)
def n27_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,16,0x80,0x800,0x8000]
def n27_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n30_T : Nat := 0x2fe02fe02fe02fe
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n21_B n21_L (by decide +kernel)
def n30_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n30_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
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

def n31_T : Nat := 0xeefaeefaeefaeefa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n31_QM : List Nat := [1,4,0x100,0x1000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n32_T : Nat := 0x2fc02fc02fc02fc
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n17_B n17_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n32_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n33_T : Nat := 0x2fcfedc02fcfedc
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n33_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n33_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xffff0000,5,[0,1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(4,[]),(3,[]),(1,[]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,5,8,16,17,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,16,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000]
def n33_QM : List Nat := [1,2,32,0x100,0x10000,0x20000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d7_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7_0 : LevelN true n33_T 7 n33_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x460a44924360c249,0x2ac20c3112924903,50]) n33_cfg (LevelN_nil true n33_T 6) rfl rfl (by decide +kernel)
def n33_d7 : List (List Nat) := n33_d7_0
theorem n33_l7 : LevelN true n33_T 7 n33_d7 := n33_l7_0
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 1 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 :=
  lowSearch n33_B n33_l7 (by decide +kernel)

def n37_T : Nat := 0xeac8eac8eac8eac8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n37_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0xeac8fac8eac8fac8
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,6,7,9,11,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,4,5,8,10,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n38_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x2828282828282828
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,32]
def n39_QM : List Nat := [1,2,4,16,64,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 63 2 6 64 65 0xfff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w93,w104],[w27,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 2 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w93,w126,w179],[w27,w126,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 2) (nx := n39_x1) (hintWords 2 64 [2]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 32 [0x6c]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0xee00ee00ee00ee0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n40_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n43_T : Nat := 0x2eea2eea2eea2eea
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n43_B n21_B n21_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n43_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w126,w154,w172,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
def n43_d5_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 1) (nx := n43_x4) (hintWords 8 21 [0x200024069364b000,0x51802]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)

def n45_T : Nat := 0x28a828a828a828a8
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n15_B n15_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n45_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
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

def n46_T : Nat := 0xee0eee00ee0eee0
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,13,29)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n46_B n45_B n45_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[5,6,7,9,10,11,13,14,15,21,22,23,25,26,27],[0,1,2,3,4,8,12,16,17,18,19,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n46_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d5_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x6aea6aea6aea6aea
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n47_B n15_B n15_L (by decide +kernel)
def n47_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n47_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x7e7e7e7e7e7e7e7e
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64]
def n48_QM : List Nat := [1,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 3 6 2 4 0x555 0xfff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d2_0 : List (List Nat) := [[w93,w171,w179],[w126,w154,w181],[w100,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 1) rfl rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 3 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w93,w126,w154,w179],[w126,w154,w171,w179],[w27,w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 3) (nx := n48_x2) (hintWords 16 16 [0xb400]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 3 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w126,w154,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 3) (nx := n48_x3) (hintWords 32 12 [0x8a1497088359420]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n49_T : Nat := 0x6eea6eea6eea6eea
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n49_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n15_B n15_L (by decide +kernel)
def n49_Z : List SliceD := [(0xcccc,5,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,2)]),(0,[(3,0,2),(2,1,3)]),(1,[(2,0,2),(2,1,3)]),(0,[(0,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n49_QM : List Nat := [1,4,16,0x100,0x1000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w67,w126,w140,w179],[w126,w136,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x94]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 2 = n49_d3.length := by decide +kernel
def n49_d4_0 : List (List Nat) := [[w67,w104,w126,w154,w186],[w102,w126,w154,w179,w186],[w71,w126,w154,w179,w186],[w66,w126,w154,w179,w186],[w67,w126,w154,w179,w188],[w67,w126,w127,w154,w179],[w106,w126,w154,w179,w186],[w106,w126,w154,w186],[w67,w126,w154,w172,w186],[w126,w154,w179,w182,w186],[w29,w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 2) (nx := n49_x3) (hintWords 16 16 [0x2248887b54545540,0x702c1]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 11 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w104,w126,w154,w179,w186],[w67,w126,w154,w179,w186],[w126,w154,w172,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 11) (nx := n49_x4) (hintWords 32 12 [0xc084c02c6108c00,0x8018c0358000,0x808427b80b30426,0x4cc60180002fbc,0xa82af0a607568c,0x10000000021280a,0]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 3 = n49_d5.length := by decide +kernel
def n49_d6_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 3) (nx := n49_x5) (hintWords 16 16 [0x11f22ec00b1111,0x20d11221111]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6 : List (List Nat) := n49_d6_0
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := n49_l6_0
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)

def n50_T : Nat := 0x3efc3efc3efc3efc
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n50_B n16_B n16_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n50_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x58d0000001000040,0x2492496]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0x1efe1efe1efe1efe
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n15_B n15_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n51_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n54_T : Nat := 0x3dec3dec3dec3dec
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n54_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n54_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n54_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n54_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n54_B n19_B n19_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[1,2,0],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(2,0,1)]),(4,[(3,0,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n54_QM : List Nat := [1,2,16,0x200,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 13 13 63 10 6 64 0x41041041041041 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w33,w154,w179,w186],[w154,w179,w180,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 2 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w47,w154,w171,w179,w186],[w53,w154,w171,w179,w186],[w154,w171,w172,w179,w186],[w37,w47,w154,w179,w186],[w37,w53,w154,w179,w186],[w37,w154,w172,w179,w186],[w58,w126,w154,w179,w186],[w46,w126,w154,w179,w186],[w126,w154,w158,w179,w186],[w47,w126,w154,w172,w186],[w51,w126,w154,w179,w186],[w126,w135,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 2) (nx := n54_x3) (hintWords 16 16 [0x121ed2]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_1 : List (List Nat) := [[w53,w126,w154,w172,w179],[w154,w172,w179,w182,w186],[w29,w154,w172,w179,w186],[w126,w154,w179,w184,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_1 : LevelN true n54_T 4 n54_d4_1 :=
  levelStep_fast (nl := 2) (nx := n54_x3) (hintWords 4 32 [0x1a4]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := (n54_d4_0 ++ n54_d4_1)
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := (LevelN_append n54_l4_0 n54_l4_1)
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 16 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w154,w171,w179,w186],[w37,w154,w179,w186],[w126,w129,w154,w179,w186],[w47,w126,w154,w179,w186],[w126,w139,w154,w179,w186],[w53,w126,w154,w179,w186],[w126,w154,w172,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 16) (nx := n54_x4) (hintWords 32 12 [0x138060340500421,0x319e21084210842,0x84210842110425,0x44a204020038021,0x100440100e8,0x182602006000129,0x2500018c2210400,0x1007618060836a4,0x14a0000100440,0x1040020080b8060,0x8b800c0c7421022,0x1684193c9920080,0xa03806316b10761,0x1908420c84c92c3]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 7 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 7) (nx := n54_x5) (hintWords 32 12 [0x104411044e0b441,0x24e44246031bc41,0x64]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n55_T : Nat := 0xeacaeacaeacaeaca
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
def n55_Z : List SliceD := []
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by simp [n55_Z]
def n55_C : List (Nat × List (Nat × Nat × Nat)) := []
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n55_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d3_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 4 :=
  lowSearch n55_B n55_l3 (by decide +kernel)

def n56_T : Nat := 0xffafdf00ffafdf0
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n56_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n56_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0x33333333,7,[0,2,4,3],false) :=
  mkSlice (w := 0) n56_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n56_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xff00ff00,5,[2,4,0,1],true) :=
  mkSlice (w := 8) n56_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0x33330000,4,[0,2,3],false) :=
  mkSlice (w := 16) n56_B n16_B n16_L (by decide +kernel)
def n56_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,7,[0,2,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff00,5,[2,4,0,1],true),(0x33330000,4,[0,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(5,[]),(2,[(2,0,1)]),(3,[]),(2,[]),(2,[(0,1,3)]),(2,[(3,1,3)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(2,[(0,2,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[4,5,6,7,8,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26,27],[0,1,2,3,9,16,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [16,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n56_QM : List Nat := [1,2,4,8,0x200,0x10000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 12 12 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d7_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_0 : LevelN true n56_T 7 n56_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2001241221121121,0x5500615615512131,0xba3398007361531,3]) n56_cfg (LevelN_nil true n56_T 6) rfl rfl (by decide +kernel)
def n56_d7 : List (List Nat) := n56_d7_0
theorem n56_l7 : LevelN true n56_T 7 n56_d7 := n56_l7_0
def n56_x7 := toC16 n56_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len7 : 1 = n56_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 8 :=
  lowSearch n56_B n56_l7 (by decide +kernel)

def n57_T : Nat := 0xaac0aac0aac0aac0
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n57_B n22_B n22_L (by decide +kernel)
def n57_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n57_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d3_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 4 :=
  lowSearch n57_B n57_l3 (by decide +kernel)

def n59_T : Nat := 0xeacaeac0eacaeac0
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n59_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n60_T : Nat := 0x2fcfefc02fcfefc
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n60_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n60_B n30_B n30_L (by decide +kernel)
def n60_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n60_s0
  · exact n60_s1
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25],[0,1,8,16,17,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000]
def n60_QM : List Nat := [1,2,0x100,0x10000,0x20000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 5 5 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d5_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_0 : LevelN true n60_T 5 n60_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x131a489000]) n60_cfg (LevelN_nil true n60_T 4) rfl rfl (by decide +kernel)
def n60_d5 : List (List Nat) := n60_d5_0
theorem n60_l5 : LevelN true n60_T 5 n60_d5 := n60_l5_0
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 1 = n60_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 6 :=
  lowSearch n60_B n60_l5 (by decide +kernel)

def n77_T : Nat := 0x2ac02ac02ac02ac0
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n77_B n23_B n23_L (by decide +kernel)
def n77_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n77_s0
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n77_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d4_0 : List (List Nat) := [[w126,w154,w179,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n77_cfg (LevelN_nil true n77_T 3) rfl rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 1 = n77_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 5 :=
  lowSearch n77_B n77_l4 (by decide +kernel)

def n79_T : Nat := 0x2aafc0002aafc00
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n79_B n77_B n77_L (by decide +kernel)
def n79_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n79_s0
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[10,11,12,13,14,15,17,19,21,23,25],[0,1,2,3,4,5,6,7,8,9,16,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000]
def n79_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 5 5 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d5_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n79_cfg (LevelN_nil true n79_T 4) rfl rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len5 : 1 = n79_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 6 :=
  lowSearch n79_B n79_l5 (by decide +kernel)

def n80_T : Nat := 0x1efefef01efefef0
def n80_R : List Nat := [0,1,2,3,4]
def n80_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0x55555555,7,[2,1,3,4],false) :=
  mkSlice (w := 0) n80_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0x22222222,5,[2,3,4],false) :=
  mkSlice (w := 1) n80_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s2 : SliceProp true n80_R n80_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n80_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s3 : SliceProp true n80_R n80_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n80_B n51_B n51_L (by decide +kernel)
def n80_Z : List SliceD := [(0x55555555,7,[2,1,3,4],false),(0x22222222,5,[2,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n80_s0
  · exact n80_s1
  · exact n80_s2
  · exact n80_s3
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[],[4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28],[0,1,2,3,8,16,24,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def n80_QM : List Nat := [1,2,4,8,0x100,0x10000,0x1000000,0x20000000,0x40000000,0x80000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 9 9 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d7_0 : List (List Nat) := [[w126,w154,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_0 : LevelN true n80_T 7 n80_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1100000000030000,0x2200110000002200,0x1218722651140]) n80_cfg (LevelN_nil true n80_T 6) rfl rfl (by decide +kernel)
def n80_d7 : List (List Nat) := n80_d7_0
theorem n80_l7 : LevelN true n80_T 7 n80_d7 := n80_l7_0
def n80_x7 := toC16 n80_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len7 : 1 = n80_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 8 :=
  lowSearch n80_B n80_l7 (by decide +kernel)

def n103_T : Nat := 0x777777c0eaeacac0
def n103_R : List Nat := [0,1,2,3,4,5]
def n103_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,8,40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0xaaaaaaaaaaaaaaaa,8,[2,4,3,1,5],false) :=
  mkSlice (w := 1) n103_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0x3333333333333333,5,[4,5,3,0,2],false) :=
  mkSlice (w := 0) n103_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s2 : SliceProp true n103_R n103_T (0xf0f0f0f0f0f0f0f,6,[3,4,0,5,1],false) :=
  mkSlice (w := 0) n103_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s3 : SliceProp true n103_R n103_T (0xff00ff00ff00ff00,8,[2,4,5,0,1],false) :=
  mkSlice (w := 8) n103_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s4 : SliceProp true n103_R n103_T (0xffffffff,5,[0,1,2,4,3],false) :=
  mkSlice (w := 0) n103_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s5 : SliceProp true n103_R n103_T (0xffffffff00000000,6,[2,3,4,1,0],false) :=
  mkSlice (w := 32) n103_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s6 : SliceProp true n103_R n103_T (0x8888888888888888,4,[2,3,4,5],false) :=
  mkSlice (w := 3) n103_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s7 : SliceProp true n103_R n103_T (0xa0a0a0a0a0a0a0a0,6,[4,3,1,5],false) :=
  mkSlice (w := 5) n103_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s8 : SliceProp true n103_R n103_T (0xaa00aa00aa00aa,5,[2,4,1,5],false) :=
  mkSlice (w := 1) n103_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s9 : SliceProp true n103_R n103_T (0xaa00aa00aa00aa00,5,[1,5,2,4],true) :=
  mkSlice (w := 9) n103_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s10 : SliceProp true n103_R n103_T (0xaaaaaaaa55555555,6,[2,3,4,0,1],false) :=
  mkEqSlice (src := 0) (dst := 5) n103_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s11 : SliceProp true n103_R n103_T (0xaaaaaaaa,4,[4,1,3,2],false) :=
  mkSlice (w := 1) n103_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s12 : SliceProp true n103_R n103_T (0xaaaaaaaa00000000,5,[2,3,4,1],false) :=
  mkSlice (w := 33) n103_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s13 : SliceProp true n103_R n103_T (0xc3c3c3c3c3c3c3c3,8,[3,4,1,0,5],false) :=
  mkEqSlice (src := 1) (dst := 2) n103_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s14 : SliceProp true n103_R n103_T (0xc0c0c0c0c0c0c0c,5,[3,4,0,5],false) :=
  mkSlice (w := 2) n103_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s15 : SliceProp true n103_R n103_T (0x3030303030303030,4,[4,5,3,0],false) :=
  mkSlice (w := 4) n103_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s16 : SliceProp true n103_R n103_T (0xcc00cc00cc00cc,6,[2,4,0,5],false) :=
  mkSlice (w := 2) n103_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s17 : SliceProp true n103_R n103_T (0xcc000000cc00,4,[2,0,5],false) :=
  mkSlice (w := 10) n103_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s18 : SliceProp true n103_R n103_T (0xcccc0000cccc,6,[2,3,0,5],false) :=
  mkSlice (w := 2) n103_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s19 : SliceProp true n103_R n103_T (0xcc000000cc0000,4,[2,0,5],false) :=
  mkSlice (w := 18) n103_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s20 : SliceProp true n103_R n103_T (0xcccccccc00000000,4,[2,3,4,0],false) :=
  mkSlice (w := 34) n103_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s21 : SliceProp true n103_R n103_T (0xf000f000f000f,5,[4,0,5,1],false) :=
  mkSlice (w := 0) n103_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s22 : SliceProp true n103_R n103_T (0xf000f000f000f0,7,[1,4,0,5],false) :=
  mkSlice (w := 4) n103_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s23 : SliceProp true n103_R n103_T (0xf0000000f00,4,[0,5,1],false) :=
  mkSlice (w := 8) n103_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s24 : SliceProp true n103_R n103_T (0xf000f000f000f000,6,[4,1,5,0],false) :=
  mkSlice (w := 12) n103_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s25 : SliceProp true n103_R n103_T (0xf0f00000f0f,5,[3,0,5,1],false) :=
  mkSlice (w := 0) n103_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s26 : SliceProp true n103_R n103_T (0xf0f00000f0f0,5,[1,3,5,0],false) :=
  mkSlice (w := 4) n103_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s27 : SliceProp true n103_R n103_T (0xf0000000f0000,4,[0,5,1],false) :=
  mkSlice (w := 16) n103_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s28 : SliceProp true n103_R n103_T (0xf0000000f00000,5,[0,1,5],false) :=
  mkSlice (w := 20) n103_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s29 : SliceProp true n103_R n103_T (0xf0f0f0f000000000,5,[3,4,1,0],false) :=
  mkSlice (w := 36) n103_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s30 : SliceProp true n103_R n103_T (0xff000000ff000000,6,[2,0,5,1],false) :=
  mkSlice (w := 24) n103_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s31 : SliceProp true n103_R n103_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n103_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s32 : SliceProp true n103_R n103_T (0xff00ff00000000,5,[2,4,1,0],false) :=
  mkSlice (w := 32) n103_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s33 : SliceProp true n103_R n103_T (0xffff,4,[1,0,3,2],false) :=
  mkSlice (w := 0) n103_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s34 : SliceProp true n103_R n103_T (0xffff00000000,5,[2,3,1,0],false) :=
  mkSlice (w := 32) n103_B n25_B n25_L (by decide +kernel)
def n103_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[2,4,3,1,5],false),(0x3333333333333333,5,[4,5,3,0,2],false),(0xf0f0f0f0f0f0f0f,6,[3,4,0,5,1],false),(0xff00ff00ff00ff00,8,[2,4,5,0,1],false),(0xffffffff,5,[0,1,2,4,3],false),(0xffffffff00000000,6,[2,3,4,1,0],false),(0x8888888888888888,4,[2,3,4,5],false),(0xa0a0a0a0a0a0a0a0,6,[4,3,1,5],false),(0xaa00aa00aa00aa,5,[2,4,1,5],false),(0xaa00aa00aa00aa00,5,[1,5,2,4],true),(0xaaaaaaaa55555555,6,[2,3,4,0,1],false),(0xaaaaaaaa,4,[4,1,3,2],false),(0xaaaaaaaa00000000,5,[2,3,4,1],false),(0xc3c3c3c3c3c3c3c3,8,[3,4,1,0,5],false),(0xc0c0c0c0c0c0c0c,5,[3,4,0,5],false),(0x3030303030303030,4,[4,5,3,0],false),(0xcc00cc00cc00cc,6,[2,4,0,5],false),(0xcc000000cc00,4,[2,0,5],false),(0xcccc0000cccc,6,[2,3,0,5],false),(0xcc000000cc0000,4,[2,0,5],false),(0xcccccccc00000000,4,[2,3,4,0],false),(0xf000f000f000f,5,[4,0,5,1],false),(0xf000f000f000f0,7,[1,4,0,5],false),(0xf0000000f00,4,[0,5,1],false),(0xf000f000f000f000,6,[4,1,5,0],false),(0xf0f00000f0f,5,[3,0,5,1],false),(0xf0f00000f0f0,5,[1,3,5,0],false),(0xf0000000f0000,4,[0,5,1],false),(0xf0000000f00000,5,[0,1,5],false),(0xf0f0f0f000000000,5,[3,4,1,0],false),(0xff000000ff000000,6,[2,0,5,1],false),(0xff00ff00,4,[0,1,2,4],false),(0xff00ff00000000,5,[2,4,1,0],false),(0xffff,4,[1,0,3,2],false),(0xffff00000000,5,[2,3,1,0],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n103_s0
  · exact n103_s1
  · exact n103_s2
  · exact n103_s3
  · exact n103_s4
  · exact n103_s5
  · exact n103_s6
  · exact n103_s7
  · exact n103_s8
  · exact n103_s9
  · exact n103_s10
  · exact n103_s11
  · exact n103_s12
  · exact n103_s13
  · exact n103_s14
  · exact n103_s15
  · exact n103_s16
  · exact n103_s17
  · exact n103_s18
  · exact n103_s19
  · exact n103_s20
  · exact n103_s21
  · exact n103_s22
  · exact n103_s23
  · exact n103_s24
  · exact n103_s25
  · exact n103_s26
  · exact n103_s27
  · exact n103_s28
  · exact n103_s29
  · exact n103_s30
  · exact n103_s31
  · exact n103_s32
  · exact n103_s33
  · exact n103_s34
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(33,[]),(1,[]),(6,[]),(2,[]),(15,[]),(8,[]),(4,[]),(11,[]),(20,[]),(25,[]),(7,[]),(26,[]),(27,[]),(12,[]),(5,[]),(9,[]),(22,[(0,0,3)]),(17,[]),(21,[]),(28,[]),(32,[]),(34,[]),(0,[]),(16,[]),(24,[]),(18,[]),(22,[]),(13,[]),(0,[(0,3,4)]),(7,[(0,2,3)]),(31,[]),(19,[]),(13,[(0,2,4)]),(29,[]),(3,[]),(18,[(3,0,2)]),(22,[(3,0,2),(0,0,2)]),(23,[]),(7,[(3,2,3)]),(14,[]),(7,[(1,0,1)]),(2,[(1,0,1)]),(22,[(0,0,2)]),(25,[(0,1,3)]),(21,[(0,1,3)]),(6,[(1,1,2)]),(14,[(1,0,1)]),(3,[(0,3,4)]),(7,[(1,0,2)]),(28,[(2,0,2),(2,1,3)]),(27,[(0,0,2)]),(28,[(0,0,1)]),(7,[(1,0,2),(1,0,1)]),(9,[(1,0,3)]),(12,[(1,1,2)]),(0,[(0,1,3)]),(7,[(3,0,2)]),(0,[(3,1,3)]),(18,[(2,2,3)]),(16,[(2,2,3)]),(16,[(0,2,3)]),(22,[(0,0,2),(0,3,4)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(12,[(2,1,2)]),(0,[(3,3,4)]),(29,[(0,2,3)]),(20,[(1,1,2)]),(12,[(2,0,2)]),(12,[(2,0,2),(1,1,2)]),(12,[(0,0,3)]),(18,[(0,2,3)]),(0,[(0,3,4),(1,1,2)]),(22,[(0,0,3),(2,2,4)]),(2,[(2,0,1)]),(3,[(0,3,4),(1,2,5)]),(34,[(0,2,3)]),(32,[(0,2,3)]),(3,[(3,2,3),(0,4,5)]),(0,[(1,1,2),(0,3,4)]),(0,[(3,1,2),(0,3,4)]),(22,[(0,0,2),(2,3,4)]),(2,[(0,2,4)]),(2,[(2,3,4),(2,2,5)]),(2,[(2,3,4)]),(21,[(2,2,3),(2,1,4)]),(25,[(2,2,3),(2,1,4)]),(18,[(3,2,3)]),(16,[(3,2,3)]),(0,[(3,3,4),(1,1,2)]),(0,[(3,1,2),(3,3,4)]),(34,[(0,2,3),(0,0,2)]),(32,[(0,2,3),(0,0,2)]),(3,[(3,2,3),(0,3,4)]),(22,[(2,2,3),(0,0,2)]),(26,[(0,0,3)]),(3,[(0,3,4),(3,2,3)]),(13,[(0,2,3)]),(23,[(0,0,2)]),(2,[(1,0,1),(0,2,4)]),(2,[(0,2,4),(1,0,1)]),(8,[(0,0,2)]),(2,[(2,2,4)]),(8,[(2,0,1)]),(12,[(0,0,3),(1,1,2)]),(2,[(1,0,1),(2,2,4)]),(9,[(2,2,3)]),(25,[(2,1,3)]),(26,[(2,0,3)]),(29,[(1,0,1)]),(0,[(1,1,2)]),(7,[(3,0,1)]),(0,[(3,1,2)]),(0,[(3,1,4)]),(32,[(0,1,3)]),(2,[(2,2,4),(2,3,5)]),(22,[(3,0,2),(2,3,4)]),(21,[(2,1,3),(2,2,4)]),(27,[(2,0,2),(2,1,3)]),(21,[(2,1,3)]),(23,[(2,0,2)]),(27,[(2,0,2)]),(22,[(3,0,2)]),(2,[(0,3,4)]),(21,[(0,2,3)]),(25,[(0,2,3)]),(7,[(2,2,3)]),(22,[(2,0,3)]),(0,[(2,0,1)]),(3,[(0,1,3),(2,0,5)]),(0,[(2,0,1),(1,1,2)]),(3,[(0,1,3),(1,2,5)]),(9,[(1,1,3)]),(28,[(3,0,2)]),(3,[(0,1,3)]),(7,[(0,0,2)]),(9,[(3,1,3)]),(0,[(0,1,4)]),(7,[(0,0,3)]),(28,[(0,1,2)]),(27,[(0,1,2)]),(28,[(2,1,2)]),(30,[]),(10,[]),(22,[(0,2,3),(2,0,4)]),(3,[(0,2,3),(2,4,5)]),(22,[(0,2,3)]),(3,[(0,2,3)]),(28,[(0,0,2)]),(22,[(3,0,2),(0,2,3)]),(13,[(0,3,4)]),(0,[(1,1,3)]),(0,[(1,1,2),(1,1,3)]),(0,[(2,1,3)]),(26,[(0,2,3)]),(9,[(3,0,3),(2,2,4)]),(33,[(0,1,2)]),(0,[(1,1,2),(2,1,3)]),(3,[(0,2,3),(2,1,4)]),(9,[(3,0,3)]),(3,[(2,1,4),(0,2,3)]),(0,[(2,1,3),(1,1,2)]),(0,[(3,3,4),(2,0,5)]),(9,[(0,2,3)]),(26,[(2,2,3)]),(12,[(1,1,2),(2,0,2)]),(34,[(0,0,2)]),(32,[(0,0,2)]),(22,[(2,2,3),(2,0,4)]),(0,[(0,3,4),(1,1,3)]),(3,[(3,2,3),(2,4,5)]),(22,[(2,2,3),(1,0,4)]),(28,[(2,0,2)]),(22,[(2,2,3),(3,0,3)]),(5,[(2,0,2)]),(5,[(2,0,2),(1,1,2)]),(22,[(2,2,3)]),(3,[(3,2,3)]),(29,[(2,0,1)]),(22,[(3,0,3)]),(22,[(3,0,3),(2,2,4)]),(18,[(3,0,3)]),(22,[(2,0,3),(3,0,3)]),(23,[(0,1,2)]),(2,[(0,3,4),(1,0,1)]),(2,[(1,0,1),(0,3,4)]),(2,[(1,0,1),(2,3,4)]),(25,[(2,2,3)]),(23,[(2,1,2),(2,0,3)]),(27,[(2,1,2),(2,0,3)]),(21,[(2,2,3)]),(23,[(2,1,2)]),(27,[(2,1,2)]),(13,[(1,0,1)]),(12,[(3,0,3)]),(0,[(1,1,3),(0,3,4)]),(7,[(1,0,1),(1,0,2)]),(0,[(1,1,3),(1,1,2)]),(3,[(2,1,4),(2,3,5)]),(7,[(2,0,2)]),(7,[(2,0,2),(1,0,1)]),(0,[(2,1,3),(2,0,5)]),(3,[(2,1,4),(2,0,5)]),(3,[(2,1,4),(1,2,5)]),(0,[(2,1,3),(2,4,5)]),(3,[(2,1,4)]),(3,[(0,2,4),(2,3,5)]),(3,[(0,2,4)]),(13,[(2,2,4)]),(22,[(2,0,3),(2,2,4)]),(3,[(3,2,4),(2,3,5)]),(3,[(3,2,4)]),(19,[(2,0,2)]),(26,[(0,1,2)]),(3,[(2,1,2),(2,3,5)]),(3,[(2,1,2)]),(0,[(0,1,4),(2,0,5)]),(7,[(3,0,3)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[[]],[6,7,9,11,14,15,17,19,21,22,23,25,27,29,30,31,38,39,40,41,42,44,45,46,48,49,50,52,53,54,56,57,58,60,61,62],[0,1,2,3,4,5,8,10,12,13,16,18,20,24,26,28,32,33,34,35,36,37,43,47,51,55,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [64,0x80,0x200,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n103_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x80000000000,0x800000000000,0x8000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 218 218 268435455 36 28 268435456 0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d4_0 : List (List Nat) := [[w89,w112,w129,w201,w202],[w82,w112,w129,w201,w202],[w73,w117,w133,w154,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [67]) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len4 : 3 = n103_d4.length := by decide +kernel
def n103_d5_0 : List (List Nat) := [[w84,w91,w154,w179,w186,w190],[w84,w126,w154,w179,w190,w201],[w23,w84,w126,w154,w179,w190],[w89,w112,w129,w186,w190,w202],[w21,w89,w126,w129,w201,w202],[w89,w112,w154,w179,w201,w202],[w82,w112,w129,w186,w190,w202],[w21,w82,w126,w129,w201,w202],[w82,w112,w154,w179,w201,w202],[w4,w21,w93,w129,w201,w202],[w93,w112,w129,w201,w202],[w60,w112,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_0 : LevelN true n103_T 5 n103_d5_0 :=
  levelStep_fast (nl := 3) (nx := n103_x4) (hintWords 256 8 [0xdbda434345dada08,0x2d2d5543db55db0b,0x2d5fdbda6262635f,0x62624343655f6464,67]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5_1 : List (List Nat) := [[w112,w118,w129,w154,w201,w202],[w73,w126,w133,w154,w201,w202],[w117,w118,w133,w154,w201,w202],[w72,w118,w133,w154,w201,w202],[w21,w126,w129,w152,w201,w202],[w116,w126,w152,w179,w201,w202],[w21,w126,w131,w154,w201,w202],[w126,w154,w163,w179,w186,w190],[w21,w38,w126,w129,w201,w202],[w112,w126,w129,w148,w201,w202],[w112,w121,w154,w179,w201,w202],[w113,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l5_1 : LevelN true n103_T 5 n103_d5_1 :=
  levelStep_fast (nl := 3) (nx := n103_x4) (hintWords 256 8 [0x4300dc432dda4343,0x43da439cdc]) n103_cfg n103_l4 n103_len4 rfl (by decide +kernel)
def n103_d5 : List (List Nat) := (n103_d5_0 ++ n103_d5_1)
theorem n103_l5 : LevelN true n103_T 5 n103_d5 := (LevelN_append n103_l5_0 n103_l5_1)
def n103_x5 := toC16 n103_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len5 : 24 = n103_d5.length := by decide +kernel
def n103_d6_0 : List (List Nat) := [[w43,w82,w154,w179,w186,w190,w202],[w87,w93,w154,w179,w186,w190,w202],[w4,w85,w93,w154,w179,w186,w190],[w4,w82,w86,w154,w179,w186,w190],[w4,w78,w93,w129,w186,w190,w202],[w89,w126,w154,w179,w195,w201,w202],[w1,w126,w154,w179,w195,w201,w202],[w4,w93,w154,w179,w195,w201,w202],[w4,w93,w154,w179,w186,w190,w193],[w84,w126,w154,w179,w186,w190],[w89,w126,w154,w179,w190,w201,w209],[w23,w89,w126,w154,w179,w190,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_0 : LevelN true n103_T 6 n103_d6_0 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0x22d003115020206,0xdcdbdcdbda]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_1 : List (List Nat) := [[w21,w89,w126,w129,w186,w190,w202],[w89,w126,w129,w179,w190,w201,w202],[w89,w112,w154,w179,w186,w190,w202],[w21,w89,w126,w154,w179,w201,w202],[w1,w82,w126,w154,w179,w190,w201],[w1,w23,w82,w126,w154,w179,w190],[w4,w82,w93,w129,w179,w186,w190],[w4,w82,w93,w154,w179,w190,w201],[w4,w23,w82,w93,w154,w179,w190],[w82,w94,w129,w179,w186,w190,w202],[w82,w88,w126,w129,w186,w190,w202],[w43,w82,w129,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_1 : LevelN true n103_T 6 n103_d6_1 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xdd0808de36de44dd,0xdbde290bdf290bdf,0x5304534202dc]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_2 : List (List Nat) := [[w21,w82,w126,w129,w186,w190,w202],[w82,w126,w129,w179,w190,w201,w202],[w82,w112,w154,w179,w186,w190,w202],[w21,w82,w126,w154,w179,w201,w202],[w4,w93,w130,w186,w190,w202],[w93,w131,w154,w179,w186,w190,w202],[w4,w59,w93,w154,w179,w186,w190],[w93,w129,w131,w179,w186,w190,w202],[w4,w59,w93,w129,w179,w186,w190],[w4,w21,w93,w129,w186,w190,w202],[w4,w93,w129,w179,w190,w201,w202],[w4,w21,w93,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_2 : LevelN true n103_T 6 n103_d6_2 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xe0e10b56e153e00b,0xe1290b11e2290be2,0x708020202020202,0x43e356e353085c5b,0xe311]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_3 : List (List Nat) := [[w87,w93,w129,w179,w186,w190,w202],[w93,w112,w129,w186,w190,w202],[w21,w93,w126,w129,w201,w202],[w93,w112,w154,w179,w201,w202],[w13,w93,w154,w179,w186,w190,w202],[w28,w93,w154,w179,w190,w201,w202],[w95,w126,w154,w179,w190,w201,w202],[w90,w126,w154,w179,w190,w201,w202],[w93,w126,w154,w179,w190,w200,w202],[w83,w126,w154,w179,w201,w202],[w126,w154,w156,w179,w201,w202],[w17,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_3 : LevelN true n103_T 6 n103_d6_3 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xe0dd525f02020753,0x525208085252025f,0x2d2d632c2ce42b2c,0x2d64e42864646463,0x636a691164686264,0x67e1de626263630b,0x62e3286262646464,0x6c6a2d2929292d62,0xe2df1f1f292e5f29,0x55f5f5f5f2d2d5f,0x1f645fe4641f4343,0xc2e0c0000061f,0x2d2d2d2d052b090c,0x2d1f2d431f2d292d,0x430936002d32432d,0x431f43292d2d1f1f,0x2d2d0036431f4343,0x361f432d36142929,0x361f]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_4 : List (List Nat) := [[w38,w118,w129,w179,w186,w190,w202],[w94,w118,w129,w179,w186,w190,w202],[w60,w112,w154,w179,w186,w190,w202],[w21,w60,w126,w154,w179,w201,w202],[w43,w118,w154,w179,w186,w190,w211],[w43,w59,w118,w154,w179,w186,w190],[w43,w118,w154,w179,w186,w190,w206],[w43,w118,w154,w162,w179,w186,w190],[w43,w118,w154,w179,w190,w201,w202],[w112,w118,w129,w154,w186,w190,w202],[w21,w118,w126,w129,w154,w201,w202],[w118,w126,w133,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_4 : LevelN true n103_T 6 n103_d6_4 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xe5290be508534653,0x808290101014529,0x294500e62968e6dd,0xb002936454511de,0x9a2900]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_5 : List (List Nat) := [[w118,w126,w133,w154,w201,w202],[w112,w118,w154,w179,w201,w202],[w21,w126,w129,w152,w186,w190,w202],[w126,w129,w152,w179,w190,w201,w202],[w126,w152,w179,w199,w201,w202],[w21,w126,w152,w154,w179,w201,w202],[w21,w126,w131,w154,w186,w190,w202],[w126,w131,w154,w179,w190,w201,w202],[w4,w59,w126,w154,w179,w190,w201],[w4,w21,w126,w129,w154,w201,w202],[w4,w116,w154,w179,w201,w202],[w126,w154,w162,w179,w186,w190,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_5 : LevelN true n103_T 6 n103_d6_5 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0x2d0029000b004343,0x2d2de7009b003c2d,0x2d43432de9e89a9a,0xa52943293e291500,0x9a433e439a059a9a,0x949429454529e5df,0x3eea94949ae6a46a,0x4343313143ebea31,0x4331434343314331,0x29ecea0b29434343,0x1129ec4343ec0c00,0x2d432d2dafe343ea,0x2d2dac43435f432d,0x43ac2d2d0572]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_6 : List (List Nat) := [[w43,w123,w154,w179,w186,w190,w202],[w43,w87,w154,w179,w186,w190,w202],[w41,w126,w154,w179,w186,w190,w206],[w0,w126,w154,w162,w179,w186,w190],[w43,w121,w154,w179,w186,w190,w202],[w38,w126,w129,w179,w186,w190,w211],[w38,w59,w126,w129,w179,w186,w190],[w87,w126,w154,w179,w190,w201,w202],[w59,w121,w126,w154,w179,w186,w190],[w21,w38,w126,w129,w186,w190,w202],[w38,w126,w129,w179,w190,w201,w202],[w112,w126,w129,w148,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_6 : LevelN true n103_T 6 n103_d6_6 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xee0c0001eded0101,0xefdd08ee]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_7 : List (List Nat) := [[w21,w126,w129,w148,w201,w202],[w89,w94,w129,w179,w186,w190,w202],[w112,w126,w129,w154,w201,w202],[w126,w129,w154,w201,w202,w204],[w115,w116,w126,w154,w179,w201,w202],[w3,w116,w126,w154,w179,w201,w202],[w96,w97,w126,w154,w179,w201,w202],[w74,w126,w133,w154,w201,w202],[w21,w38,w126,w154,w179,w201,w202],[w112,w126,w148,w154,w179,w201,w202],[w112,w121,w154,w179,w186,w190,w202],[w21,w121,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_7 : LevelN true n103_T 6 n103_d6_7 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xb94343b943b8efb8,0xb7b7eede4343b7b8,0xb8afb8b9b90b15b9,0xdb7b7ba11b7b7b8,0x292d0b2929534253,0x43650b2d0b2d0b29,0xe41f282929672943,0xb2928e625252828,0x436825251fef2525,0x2943432943686825,0x432d2d4343434325,0x4343434325432511,0x43432deb2d942d43,0x2d292d0b2d2d2d2d,0x2d9b2d9b2d2d2d2d,0x2d2d2d2d9ba42d00,0xee290b4343150043,0xef6adf4300434343,0x2945f00b29f00801,69]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6_8 : List (List Nat) := [[w113,w126,w154,w179,w186,w190,w202],[w6,w76,w126,w154,w179,w186,w190],[w6,w112,w126,w154,w179,w201,w202],[w114,w126,w154,w179,w186,w190,w202],[w126,w137,w154,w179,w190,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l6_8 : LevelN true n103_T 6 n103_d6_8 :=
  levelStep_fast (nl := 24) (nx := n103_x5) (hintWords 256 8 [0xc43a5f06a0bf1f1,0]) n103_cfg n103_l5 n103_len5 rfl (by decide +kernel)
def n103_d6 : List (List Nat) := (((n103_d6_0 ++ n103_d6_1) ++ (n103_d6_2 ++ n103_d6_3)) ++ ((n103_d6_4 ++ n103_d6_5) ++ (n103_d6_6 ++ (n103_d6_7 ++ n103_d6_8))))
theorem n103_l6 : LevelN true n103_T 6 n103_d6 := (LevelN_append (LevelN_append (LevelN_append n103_l6_0 n103_l6_1) (LevelN_append n103_l6_2 n103_l6_3)) (LevelN_append (LevelN_append n103_l6_4 n103_l6_5) (LevelN_append n103_l6_6 (LevelN_append n103_l6_7 n103_l6_8))))
def n103_x6 := toC16 n103_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len6 : 101 = n103_d6.length := by decide +kernel
def n103_d7_0 : List (List Nat) := [[w43,w93,w154,w179,w186,w190,w202],[w85,w93,w126,w154,w179,w186,w190,w202],[w86,w126,w154,w179,w186,w190,w202,w209],[w82,w86,w126,w154,w179,w186,w190,w202],[w4,w86,w93,w154,w179,w186,w190,w202],[w86,w93,w126,w154,w179,w190,w201,w202],[w85,w126,w154,w179,w186,w190,w202],[w4,w78,w93,w154,w179,w186,w190,w202],[w78,w93,w126,w129,w186,w190,w202],[w78,w93,w126,w154,w179,w190,w201,w202],[w101,w126,w154,w179,w186,w190,w202],[w89,w126,w154,w179,w186,w190,w195,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_0 : LevelN true n103_T 7 n103_d7_0 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x1010a0101030103,0x101010101080801,0x124230401da0104,0xdc0101db02010602,0x2708dbddda272126,0x1f28230bdddc080a,0x60206090c292811,0x604060106020107,0x600060506120603,0x601010706010100,0xde02080702000003,0x402010102020102,0x101020102040204,0x2c2bde0201010201,0x2d28292d2d2b050b,0x1070602062e2b2d,0x604060401010602,0x600060006050612,0x1500000406060206,0xdf]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_1 : List (List Nat) := [[w1,w126,w154,w179,w186,w190,w195,w202],[w4,w93,w154,w179,w186,w190,w195,w202],[w93,w126,w154,w179,w195,w201,w202],[w93,w126,w154,w179,w186,w190,w194,w202],[w93,w126,w154,w179,w186,w190,w193,w202],[w11,w126,w154,w179,w186,w190,w202,w209],[w11,w82,w126,w154,w179,w186,w190,w202],[w4,w11,w93,w154,w179,w186,w190,w202],[w38,w93,w154,w179,w186,w190,w202],[w89,w126,w154,w179,w186,w190,w209],[w82,w89,w126,w154,w179,w186,w190],[w4,w89,w93,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_1 : LevelN true n103_T 7 n103_d7_1 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x2d2d2de102e00031,0x92d2d2d342d0c2d,0x2de02ddf2d352d1f,0x2d1f2d2d2d2d2d2d,0x2d332d2d2d32e12d,0x2011f1f362d2d1f,0x102080206020601,0x1102010106010201,0x37110811111500e2,0x70101030107e208,0x101010802010101,0x13b3a0401060101,0x101e30201010102,0x106e5e402010202,0x101010201060603,0x8020d0602000002,6]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_2 : List (List Nat) := [[w89,w93,w126,w154,w179,w190,w201,w202],[w23,w89,w93,w126,w154,w179,w190,w202],[w38,w89,w154,w179,w186,w190,w202],[w4,w89,w154,w179,w186,w190,w202],[w89,w126,w129,w179,w186,w190,w202],[w47,w89,w126,w179,w186,w190,w202],[w21,w89,w126,w154,w179,w186,w190,w202],[w89,w126,w154,w179,w190,w201,w202],[w23,w89,w126,w154,w179,w190,w202],[w4,w93,w154,w179,w186,w190,w209],[w93,w126,w129,w179,w186,w190,w202,w209],[w93,w126,w154,w179,w190,w201,w202,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_2 : LevelN true n103_T 7 n103_d7_2 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0xe400df111f363a3e,0x10700e5403b3f00,0x106010101060603,0x607110607000004,0x84206060806,0x101010d01011d01,0x1d01012601010104,0x3d01010401424204,0x43de74604e60404,0x204040804010104,0x30b013d47080802,0xe6090c030be80701,0xb0036003a00e9,0xc00000029,0x1e001e0009,0x3c47e700001e1e48,0x1e00e90000,0x1e000525001e,0x4a000b00400049,0x3d00000000000000,0x20802080208023d,0x24d4c0242020202,0x2d02024242422601,0x2d4c4c4c003ee42d,45]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_3 : List (List Nat) := [[w23,w93,w126,w154,w179,w190,w202,w209],[w126,w148,w154,w179,w186,w190,w209],[w93,w121,w154,w179,w186,w190,w202],[w1,w82,w126,w154,w179,w186,w190],[w1,w93,w126,w154,w179,w190,w201,w202],[w1,w23,w93,w126,w154,w179,w190,w202],[w4,w82,w93,w154,w179,w186,w190,w202],[w4,w82,w93,w154,w179,w186,w190],[w82,w93,w126,w129,w179,w186,w190,w202],[w82,w93,w126,w154,w179,w190,w201,w202],[w23,w82,w93,w126,w154,w179,w190,w202],[w82,w94,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_3 : LevelN true n103_T 7 n103_d7_3 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x2014d054d003fe5,0x101020102010101,0x10101030e011415,0x1010e0801010401,0x40102080101010d,0x10201e302013c47,0x4f4700ebea020201,0x3c00ea3e15e0111f,0x1c0206061ceb3f50,0x202020702060202,0x42eeed02ec02dd02,0x3eec010202520427,0xea002d2d111f114c,0x6eeeb0011053fed,0x642060206020602,0x600064d061e0627,0xef06020606060600,0x20602]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_4 : List (List Nat) := [[w82,w88,w126,w154,w179,w186,w190,w202],[w4,w82,w154,w179,w186,w190,w202],[w82,w126,w129,w154,w179,w186,w190,w202],[w82,w126,w129,w179,w186,w190,w202],[w47,w82,w126,w179,w186,w190,w202],[w82,w126,w148,w154,w179,w186,w190],[w6,w82,w126,w154,w179,w186,w190],[w21,w82,w126,w154,w179,w186,w190,w202],[w82,w126,w154,w179,w190,w201,w202],[w23,w82,w126,w154,w179,w190,w202],[w4,w93,w94,w154,w179,w186,w190,w202],[w4,w94,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_4 : LevelN true n103_T 7 n103_d7_4 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x1c0607f006062704,0x842060608060602,0x111000008060806,0x203040154010621,0x2726ef42260102da,0x1f0040b04262121,0x2642262626f12601,0x46f2262651020242,0x22602020251f346,0x204110202020202,0x5157080202020402,0x601010301060606,0x101020101010101,0x102010000020101,0x5701010202010102,0x11f40206030b0658,0x3e0000f5f2030b,0xf003e00111100,0xc00000029000b,0x1e001e00090000,0x5900001e1e590000,0x57002d2d57f300,0x1e0000001e00f5,0x3f0000001e000525,0x5003f0011110000,0x4a000b00,0x5151005a00000000,0x207020602085800,0x806060202070702,0x807080708070202,0x207080708070807,0x4206020206070802,0x4d4c08]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_5 : List (List Nat) := [[w4,w93,w155,w179,w186,w190,w202],[w4,w93,w152,w179,w186,w190,w202],[w4,w93,w129,w154,w179,w186,w190,w202],[w4,w93,w129,w179,w186,w190,w202],[w4,w47,w93,w179,w186,w190,w202],[w4,w21,w93,w154,w179,w186,w190,w202],[w4,w93,w154,w179,w190,w201,w202],[w4,w23,w93,w154,w179,w190,w202],[w59,w93,w126,w154,w179,w186,w190,w202],[w43,w93,w129,w179,w186,w190,w202],[w93,w126,w129,w179,w186,w190,w202,w211],[w59,w93,w126,w129,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_5 : LevelN true n103_T 7 n103_d7_5 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x70d020207070202,0x4c0707f642070202,0x80707070708074d,0x114d4c0807070807,0x420808f8084208f7,0x742f90742422727,0xde42070d42420808,0xfa42080842ec4242,0x5efc0808fb42425c,0x208021102080707,0x2020842080a0802,0xfdfb11085f5e3a08,0x4c114c004c11114c,0x364c4c604c43434c,0xed4c005d5d4ce136,0x4dfd4c43433afc00,0x11114d4c5d43434d,0x5054d4d114d004d,0xee4d0005054c4d,0xdb02010602015e5e,0xa0101f801010201,0x101014242045201,0x404520401f10101,0x1010d2c2b520452,0x102045242424226,0xfa01075204fe0a21,82]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_6 : List (List Nat) := [[w21,w93,w126,w129,w186,w190,w202],[w7,w93,w126,w129,w186,w190,w202],[w93,w126,w129,w179,w190,w201,w202],[w93,w112,w154,w179,w186,w190,w202],[w93,w126,w154,w179,w186,w190,w191,w202],[w21,w93,w126,w154,w179,w201,w202],[w28,w93,w154,w179,w186,w190,w202],[w93,w126,w154,w174,w179,w190,w201,w202],[w95,w126,w154,w179,w186,w190,w202],[w90,w126,w154,w179,w186,w190,w202],[w7,w93,w126,w154,w179,w190,w201,w202],[w93,w126,w154,w179,w201,w202,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_6 : LevelN true n103_T 7 n103_d7_6 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x148a452290080452,0x10ca5201149fe0a,0x1481466089488c04,0x148cef273148a40b,0xb0a4527d828a452,0x80452160b2002b,0x148a40229118a452,0x100852158a8ca52,0x1488c46291481008,0xb05652290201052,0x14560b1583cd611,0x1885632158ac5628,0x14562b02bcdce62,0xa0c462190ac502b,0xacc82b158ac56fc,0xac506215c005664,0x8c462158c8582c,0xcd80a0100c0603,0x17cbe120900c4e5f,0x17cbe020117de8e8,0x17dfe520f820105f,0x4be5f8097c3e52,0x40502010180202,0xb4520b1682c5211,0x404505f2f8a01629,0xd85005140445a2d,0xa0526a350a02236,0x7c52291702c160b,0x3d4da6d7487cd46a,0x7cd46a35044506a,0xa200640fbf45028,0x7c3e2e140a03e64,0x80e060100c0407,0xc0e07040080e02,0x17a0652290180c03,0x3c000c001b4da00,0x80402010443f03,0x40403008080401,0x800020f0080a06,0x80c0801004040c,0x80452010200402,0x4a304138984e26,0x100202008040208,0x41801028043c01,0x40206008200200,0xa47b05020041008,0x4181e361b4145304,0xd88643170ac120c,0x783e090582c1236,0x43218003e1e,0x41c002d218f8862d,0x10c6c1f1b10c8636,0xb45a32190d86c43,0xd80a1f1b07c6c33,54]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_7 : List (List Nat) := [[w92,w126,w154,w179,w186,w190,w202],[w83,w126,w154,w179,w186,w190,w202],[w93,w111,w154,w179,w186,w190,w202],[w45,w126,w154,w179,w186,w190,w202],[w126,w129,w166,w179,w186,w190,w202],[w104,w126,w129,w148,w186,w190,w202],[w104,w126,w148,w154,w179,w190,w201,w202],[w6,w104,w126,w154,w179,w190,w201,w202],[w69,w126,w154,w179,w201,w202],[w69,w126,w154,w201,w202],[w126,w154,w179,w201,w202,w210],[w126,w145,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_7 : LevelN true n103_T 7 n103_d7_7 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x40801008041001,0x205008780204,0x200c01040040401,0x80400000100208,0x80202010040402,0x14041e0100c0404,0x81006008180002,0x3e02190200401,0x181807010000107,0x13098723901c0e02,0x80e020101c0c06,0x80c4c260c86408,0x180206010040e06,0x180603030180806,0xc00030140c12,0xc03030180c06,0x743a1d0e8740200,0x204e2704020140a,0x743e26088200804,0x9c1073041cc3e1d,0x10ec763a9d4e819,0x1ec10083d820f604,0x1ec10083d9f4f87b,0x1ecf67b3d8743a7b,0xa450003e1f4a827,0xa4fa090607c0000,0x7c2a09060a47c28,0xa41629148a45229,0xa45229148a41629,0x2c5229148a45229,0xa05229148f85229,0x2c5229149a8506a,0x1a84a6a148a41629,0x1a82a1514094d46a,0xa41629058a45229,0x545c25351a84a29,0xa41629148a42215,0x2c52291482c5229,0x544a25058a45229,0x2c520b149a84a15,0xa41629058a41629,0x1a8320b1482c520b,0x1a8d46a409a8d411,0x1a8226a0a8550482,0x20422150a864226a,0x10c6c6a408542a81,0xd86c361b0d86c43,0xd800361b0d86c83,0x10c6c00000f88643,0x10c1643048007c43,0x10c324321a108611,0x10c7c432190c7c43,0x1609058242243,0x10c8629000008643,0xf88643418000029,0x7c4321a0c0000,0x40e02008f87c43,0x40801020040201,0x20020000814021e,0xc01]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_8 : List (List Nat) := [[w126,w149,w154,w179,w186,w190,w202],[w126,w154,w179,w201,w202,w203],[w12,w126,w154,w179,w186,w190,w192,w202],[w12,w126,w154,w179,w186,w190,w202],[w126,w154,w156,w179,w186,w190,w202],[w15,w126,w148,w154,w179,w201,w202],[w17,w126,w154,w179,w186,w190,w202],[w6,w15,w126,w154,w179,w201,w202],[w38,w118,w154,w179,w186,w190,w202],[w79,w118,w126,w154,w179,w186,w190,w202],[w89,w118,w126,w129,w179,w186,w190,w202],[w47,w89,w118,w126,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_8 : LevelN true n103_T 7 n103_d7_8 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x40208008200401,0x200204008100201,0x41001010041001,0x41004008180208,0xd86c43218d82815,0xd86c131b0d86c36,0xf886431b0f86c36,0xf87c43218d87c3e,0x220861f219b4866d,0x10c86432190c8643,0x1b4da6d0890c863e,0xa47c3e2190c7c6d,0x10c263e1f0a48643,0x10c7c131f0f87c43,0xf87c431f0f87c43,0x440202008180202,0x40801020040201,0x20200814021e,0x7c0c01030040401,0x8020104008121f,0x1410040200c0401,0x200a02008203c08,0x4203e1f030201006,0x3000000381c3e1f,0x7c184306420861f,0x10c3e144587c8643,0x7c3e05278149e43,0x7c120b058246c36,0x23118110887c1e0f,0x343e1f088d86c11,0x40402008000202,0x783c05018100803,0x80c00028080205,0x542b090a87c0c08,0x306c368487c6c36,0x7c6c36028146c0c,0xd81e36048d81636,0x10c86360a8d86c1f,0x7c86431b0511a1f,0xd83e36088d86c36,0x180e010300c0c07,0x180206030040c06,0x100c00000221406,0x361426030180c03,0x108c04008348426,0x801020040d]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_9 : List (List Nat) := [[w94,w118,w154,w179,w186,w190,w202],[w118,w126,w154,w161,w179,w186,w190,w202],[w118,w126,w154,w161,w186,w190,w202],[w36,w118,w126,w129,w179,w186,w190,w202],[w21,w60,w126,w154,w179,w186,w190,w202],[w60,w126,w154,w179,w190,w201,w202],[w23,w60,w126,w154,w179,w190,w202],[w65,w118,w126,w154,w179,w186,w190,w202],[w16,w118,w154,w179,w186,w190,w202],[w70,w118,w126,w154,w179,w186,w190,w202],[w70,w118,w126,w154,w186,w190,w202],[w118,w126,w147,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_9 : LevelN true n103_T 7 n103_d7_9 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x180c07018180406,0x80c06030180c02,0x181a06068340c06,0xc0d030340c0d,0x790b030180006,0x1180c03030100200,0x180406038180606,0x1180c03031180c46,0x180006000188c06,0x6030180406,0x1181a0d0e8861601,0x4301a010182c0246,0xd80a051f4348803,0x5236058a40000,0x2400361b0301836,0xf87c00488d83c36,0xd922361b0d86c00,0x11c00001e0f06c36,0xd922361b240810d,0xfc6c90200144a05,0x2c9400001000a05,0x40060009440,0x1008040200007e3f,0x40c01010040000,0x1806060380c0806,0x340c06030180e06,0xc06000180c06,0x1100c06018100c00,0x180c03220180606,0x1100c44031100c07,0x180006000188806,0x6030180e06,0xc01008180401]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_10 : List (List Nat) := [[w126,w129,w154,w168,w179,w186,w190,w202],[w41,w126,w129,w154,w179,w186,w190,w202],[w41,w126,w154,w179,w186,w190,w202],[w43,w118,w129,w154,w179,w186,w190,w202],[w43,w118,w154,w179,w186,w190,w202],[w118,w126,w129,w154,w179,w186,w190,w211],[w59,w118,w126,w129,w154,w179,w186,w190],[w59,w118,w126,w154,w179,w186,w190],[w118,w126,w129,w148,w179,w186,w190,w202],[w55,w118,w126,w129,w179,w186,w190,w202],[w21,w118,w126,w129,w154,w186,w190,w202],[w118,w126,w129,w154,w179,w190,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_10 : LevelN true n103_T 7 n103_d7_10 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x41a02020980206,0x802070300c0826,0x180c04030180206,0x180a060f0180603,0x6030000c00,0x4380601008040e01,0x440020801838070f,0x118060100c441008,0x52b12050280646,0x40d0e0680c0201,0x43c0e0300804020e,0x80c010300c0c06,0x40e06030180c06,0x3030180c01,0x428f60413004020d,0x1501a21858044c0e,0x44c064607084a846,0x11088117300c8800,0x45ce29000d80114,0x252243604830520b,0x8a0006c00]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_11 : List (List Nat) := [[w98,w126,w154,w179,w186,w190,w202],[w47,w118,w126,w148,w179,w186,w190,w202],[w50,w118,w126,w154,w179,w186,w190,w202],[w115,w126,w154,w179,w186,w190,w202],[w118,w126,w154,w179,w199,w201,w202],[w96,w126,w154,w179,w186,w190,w202],[w118,w126,w133,w154,w179,w186,w190,w202],[w118,w126,w133,w154,w186,w190,w202],[w54,w118,w126,w154,w179,w201,w202],[w49,w118,w126,w154,w179,w186,w190,w202],[w118,w126,w132,w154,w179,w186,w190,w202],[w118,w126,w132,w154,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_11 : LevelN true n103_T 7 n103_d7_11 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x40206010040e06,0x140c1e030100c04,0x180c06000180006,0x80808020000006,0xc0806018100c08,0x180206010040e06,0x140c1e0300c0c04,0x180c06000040006,0xb47843218000006,0x250120b05824782d,0xd92836168d85a36,0x2605a2d4a0d46a94,0xb4864316a512894,0x25128944a2500000,0x1c0c944a0f87c05,0x180806008180401,0x205030780c03,0x180c02030180006,0xc0c0d030000006,0x4553407018001600,0x600058001008,0x480025000f00402,0x2680402000000000,0x780204020049a,0xd80000168000116,0x13a00000d8002d,0x22d15000000094,0xb4004321800009e,0x120005800782d,0x285402d16a80009f,0x182a001690c862d,0xc0c0d008181004,0x1180c21018188c06,0x180606230180e06,0x1180c46031180c02,0x80c06000180006,0xc46030194406,0]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_12 : List (List Nat) := [[w118,w126,w154,w173,w179,w201,w202],[w112,w118,w154,w179,w186,w190,w202],[w118,w126,w144,w154,w179,w186,w190,w202],[w21,w118,w126,w154,w179,w201,w202],[w22,w118,w126,w154,w179,w186,w190,w202],[w22,w118,w126,w154,w186,w190,w202],[w4,w126,w130,w154,w186,w190,w202],[w126,w129,w152,w179,w186,w190,w202],[w47,w126,w152,w179,w186,w190,w202],[w126,w152,w179,w186,w190,w199,w202],[w20,w126,w152,w179,w186,w190,w202],[w21,w126,w152,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_12 : LevelN true n103_T 7 n103_d7_12 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x8e0008800da00,0xa40000000d80000,0x14600148001600,0xa12828000000094,0x94000000015,0x540000002500028,0x26888030400c1c03,0x431d09a04038109a,0x2682412019108803,0x269289a89a90149a,0x40c0d00a693517,0xa46c36058a40604,0xa1349a1402c5236,0xa00a00002507917,0x4422e9369b47c3e,0x114160b05914530d,0x1a9286a352505229,0x1b4d4284a1148a6a,0x114509414450d46d,0x18060d032512845,0xc8806018188806,0x1100c440301c0c06,0x180006220188806,0x180c06038180c00,0x200e080381c0000,0x1c1007010081007,0x80e08038200e08,0x1c0e077b0200e02,0x29d4c070401c0402,0x4081d0e8043a01,0xc40801008041c01,0x100201008200201,0x1008a72a0040201,0x1010a88c8200918,0x101004008040804,0x80804020200808,0x201000042a5503a,0x563415188206208,0xe80208040040215,0x100201008380201,0x40201008201001,0x41008008542a00,0x237180580c1001]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_13 : List (List Nat) := [[w126,w152,w154,w179,w190,w201,w202],[w23,w126,w152,w154,w179,w190,w202],[w126,w129,w131,w154,w179,w186,w190,w202],[w126,w131,w154,w179,w186,w190,w202],[w4,w59,w126,w129,w154,w179,w186,w190],[w4,w59,w126,w154,w179,w186,w190],[w4,w21,w126,w129,w154,w186,w190,w202],[w4,w126,w129,w154,w179,w190,w201,w202],[w48,w126,w154,w179,w186,w190,w202],[w4,w100,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w197,w202],[w4,w116,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_13 : LevelN true n103_T 7 n103_d7_13 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x547448028e80a00,0x2c523e1f1215448,0x54181521800520b,0x2a83c1e550240043,0x10c7519000f87c00,0x547c3e218563415,0x55544321850291b,0x2a140a0142805,0xfc7e3b280149205,0x542a002502c164a,0x2a150001f8fc0000,0x8410f91f8fc2a15,0x40c02038100601,0x1c0e070381dee07,0xc0e01010080207,0x1c0a020201c0e03,0x40e0c038000e1e,0x1c0f1c108180e02,0x20060100805571d,0x402060301c0efa,0x3e00e07010080e03,0xe3808042b63c07,0xa63eae7d8223011,0x2c5319088a47d1d,0x4787c15563f0da09,0x80206010080f1f,0x200204038100202,0x1c10070401c1007,0xe80e070301c0406,0x200c02018080ea8,0x241003040200402,0x80406038200402,0x80c5e1d0201006,0x1c0401010040407,0x200e150a81c1004,0x1802080401c0e08,0x81802038180407,0x20be08010081006,0x200402041301808,0x1315806010080c07,0x1309920]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_14 : List (List Nat) := [[w4,w126,w154,w179,w199,w201,w202],[w4,w126,w132,w154,w186,w190,w202],[w4,w126,w144,w154,w179,w186,w190,w202],[w4,w21,w126,w154,w179,w201,w202],[w126,w129,w154,w162,w179,w186,w190,w202],[w43,w126,w154,w179,w186,w190,w202,w211],[w43,w59,w126,w154,w179,w186,w190,w202],[w43,w126,w129,w148,w179,w186,w190,w202],[w41,w43,w126,w154,w179,w186,w190,w202],[w43,w126,w154,w179,w186,w190,w202,w206],[w0,w43,w126,w154,w179,w186,w190,w202],[w43,w126,w154,w162,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_14 : LevelN true n103_T 7 n103_d7_14 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0xb4222d2190d2843,0x24860b21c688643,0xf85a43168f88643,0xb45aac218d48643,0x10c872021a608643,0x10c862d1690d58ac,0x10c28435610d5843,0x200c0621ab08643,0x1c04020401c1007,0x200e08038200e08,0x80c07040080407,0x54ea6038200c02,0x2c5229218041007,0x1b4506d148f81643,0x2c166d14c6cda11,0x1b4d46d148a4da0b,0x10c8628141b4daac,0x3f4864336814da15,0x1b4da28561148a28,0x2bcdaac36c7cda6a,0x18020a009b558af,0x201004008280d21,0x48a1c0a040080d21,0x840c0810818140a,0x28030f01c8c1406,0x48c100a3d8040808,0x181124034900646,0x301225090280710,0x224a080509a4406,0x111050064a06]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_15 : List (List Nat) := [[w126,w154,w162,w179,w186,w190,w202],[w43,w126,w148,w154,w179,w186,w190,w202],[w6,w43,w126,w154,w179,w186,w190,w202],[w43,w126,w154,w179,w190,w201,w202],[w44,w126,w154,w179,w186,w190,w202],[w123,w126,w129,w154,w179,w186,w190,w202],[w126,w129,w148,w179,w186,w190,w211],[w126,w148,w154,w179,w186,w190,w211],[w122,w154,w179,w186,w190,w202],[w87,w126,w129,w154,w179,w186,w190,w202],[w59,w126,w129,w148,w179,w186,w190,w202],[w59,w126,w129,w148,w179,w186,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_15 : LevelN true n103_T 7 n103_d7_15 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x40e060301c0401,0x200c04030180202,0x180006028183c06,0x200200000180c00,0x1c0201008040208,0x2c5229930281401,0xa412051482c1e05,0x30120c048240009,0xf800250f0784a00,0x2452291408c003e,0x241828890944a0c,0x94120c090485229,0x40402008040225,0x480e05038100408,0x80c070481c0007,0x180e03008040c07,0x40c0d008481206,0x6440d010104c01,0x10020100810f727,0x44201009f4027c,0x1ec08043d9500201,0x410013e1f41004,0x100208008100201,0x40201008200208,0x2002140a8540808,0x3406040200c0208,0x341a0d068341a0d,0x4080107020100e,0x200208008200204,0xc1001040041001,0x100604018100604,0x242412020200803,0x381008070482412,0x200e0107020100e,0x48c0e04018044201,0x1ec08540082168fe,0x4427b020044221,0x1ee50013d8100201,0x40204008040204,0xf87d3d810087b]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_16 : List (List Nat) := [[w87,w126,w154,w179,w186,w190,w202],[w59,w126,w132,w154,w186,w190,w202],[w59,w126,w148,w154,w179,w186,w190],[w6,w59,w126,w154,w179,w186,w190],[w7,w59,w126,w154,w186,w190,w202],[w59,w126,w154,w179,w190,w201,w202],[w38,w126,w129,w154,w179,w186,w190,w202],[w38,w126,w129,w148,w179,w186,w190,w202],[w38,w126,w129,w179,w186,w190,w202],[w49,w126,w129,w148,w186,w190,w202],[w21,w126,w129,w148,w186,w190,w202],[w7,w126,w129,w148,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_16 : LevelN true n103_T 7 n103_d7_16 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0xc0202010040c06,0x1c3c07028080807,0x1c0401038300e00,0x180c420381db606,0x180e06010196929,0x480c1b030080c08,0x180006000182406,0x1806060301c0c06,0xc0206000004e06,0x180201008180201,0x402010081c0206,0x40000020040801,0x10020100ca80227,0x216cb5138100201,0x180c08040202006,0x180c06000182408,0xa00000001006,0xb000f80129,0x914800003e,0x1200000001800,0x30000000078001e,0xc8f0003c1e,0x5200000a400b5,0x43c00000002400,0x101001330041007,0x408080401c1001,0x281401008201008,0x743a26020200808,0x4a24e0804076141d,0x4b01008958743a49,0x40801008101049,0x41004040100808,0x200201008040208,0x1ec107b969ecf87d,0x10087c3d9ec1008,0x2c2a7b95b981008,0x1ed5c7b3d9ecf67b,0x1f25c7d3e150227b,0x2010083d918107c,0x1f4207c04020101b,0x1181008230100808,0x1f410083d820f608,0x7c]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_17 : List (List Nat) := [[w126,w129,w148,w179,w190,w201,w202],[w121,w126,w129,w154,w179,w186,w190,w202],[w94,w126,w129,w179,w186,w190,w202],[w94,w129,w179,w186,w190,w202],[w112,w126,w129,w154,w186,w190,w202],[w126,w129,w154,w186,w190,w202,w204],[w21,w126,w129,w154,w201,w202],[w120,w126,w129,w154,w186,w190,w202],[w80,w126,w154,w179,w186,w190,w202],[w35,w126,w154,w179,w186,w190,w202],[w38,w47,w126,w179,w186,w190,w202],[w126,w154,w165,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_17 : LevelN true n103_T 7 n103_d7_17 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x2dd187d459f658e7,0x1f4fa3e05854fab7,0x1f47c3e3e9f4fa7d,0x2dcfa8c3e9f4fa8b,0x1f5707d5c2ec22b7,0x1f0f87d532dcfb2e,0x281a015badcfa6d,0x4981a04019980201,0x844c11950380801,0x41604130104e21,0x14c4c5313898a626,0x154a6b4210988427,0x1597abd2b15578bc,0x7c040213108850b,0x2d032462307c4c26,0x1084e53299084e53,0x15578bc2a94d6842,0x108852f2b2f57a56,0x14caa5308844a6ef,0x108a65629958a655,0x154a6550f94c4e53,0x1583e530f958a61f,0x154842729ad08453,0x108aa565a15432bc,0xd7a56211597855,0x81603018081603,0x20080932994040b,0x7c14030199c0608,0x2412120902814ff,0x4b406030580c1513,0x118241298024241f,0xc1008018208c08,0x441002010201008,0x202412094c41212,0x201204048201065,0x4c05229148a45208,0xa452c1148a45229,0xa42229148a45229,0xa45229148a45229,0xa45331148a44a29,0xa45229350a45229,0x94501f088a2001f,0xa22825128944a25,0xa4520b148a4511f,0x545229128a45229,0x944a25128a45229,0x443e119707c4a25,0x944a25128944a1f,0x1180446018081008,0x10100923194ca02,0x9c1046041180603,0xd8403040208c09,0x180c12049188c03,0x80203010180c02,0x180606020180206,0xc00030140c1e,0x180c02030180c06,0x80206030000002,0x200e04038200202,0x1c10070401c1007,0x180e040301c0406,0x100804021247406,0x200804040080804,0x802491d020101d,0x40401038180c07,0x780c03030100c06,0x181006000180a06,0x180015030000006]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_18 : List (List Nat) := [[w115,w116,w126,w154,w179,w186,w190,w202],[w3,w116,w126,w154,w179,w186,w190,w202],[w75,w126,w154,w179,w186,w190,w202],[w116,w126,w154,w179,w201,w202],[w9,w126,w154,w179,w201,w202],[w10,w126,w154,w179,w186,w190,w202],[w96,w97,w126,w154,w179,w186,w190,w202],[w81,w126,w154,w179,w186,w190,w202],[w97,w126,w154,w179,w201,w202],[w126,w133,w154,w179,w201,w202],[w126,w133,w154,w201,w202],[w126,w154,w179,w201,w202,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_18 : LevelN true n103_T 7 n103_d7_18 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x2500d32030081008,0x180d33010098602,0x8020c010180c02,0x180606020180206,0xc00030140c1e,0x180c02030180c06,0xb4180c168000002,0xa4182d048b4222d,0xb42613148b5882d,0x4cc7c2d990145a35,0x445a11168b45a3e,0xb42634098b4182d,0x314262d1a8b42635,0xb4182d903158a2d,0x5c5a35168445a34,0x306a35060b42e2d,0xd426131a030680c,0x10c7c3e218d42613,0xf886112190c6c3e,0xa47c431f0a48643,0x10c263e218f87c43,0xd86c43218d87c3e,0xd86c131b0d86c36,0x1b47c43218f86c36,0x10c18430890cda43,0x1b42243218f88643,0xf886431f1b4da6d,0x187c3e2190c263e,0x1c1001010080206,0x200e08038200e04,0x180e020301c1007,0x2158ac030180e08,0x180d34010180408,0x80209010180c02,0x180606020180206,0xc00030140c1e,0xc02030180c06,0x445a2d048245a00,0x2c5a29048b4182d,0xb53e2d63318522d,0xb47c151f0b668a1,0x245a11168445a2d,0x27c5ac64f8b4162d,0x542a1516a85422d,0xb4222d058b4122d,0x245a151685c5a9f,0x2c120b0482c120b,0xa53ec60a8558cc6,0x3205c29058a45229,0xa41629148a59011,0x944a25128a4520b,0xa590150ac544a25,0xa45229148a41629,0x2c5229148a45229,0xa45229148f85229,0xa4520b1482c5229,0x542a2e128944a25,0xa4520b148a45211,0xa41629148a41629,0x542a251282c5229,0x5c520b058a44a25,0x944aca6505c2211,0xa66a150ac5994ca,0x2c520b1482c520b,0x944a11058a41629,0x32994110a8542e11,0x10c863612b282a15,0x32c6c361b0d86c36,0xf886001b0d86c36,0x10c8636000d80043,0x44860b21824003e,0x10c7c432190c4a43,0x10c863e2190c2243,0x10c000b0482c1211,0xa48643148000043,0x7c4321b2c0000,0x10c003e2190d9600,0x7c3e]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_19 : List (List Nat) := [[w38,w126,w148,w154,w179,w190,w201,w202],[w23,w38,w126,w148,w154,w179,w190,w202],[w21,w38,w126,w154,w179,w186,w190,w202],[w38,w126,w154,w179,w190,w201,w202],[w23,w38,w126,w154,w179,w190,w202],[w49,w126,w148,w154,w179,w190,w201,w202],[w99,w126,w154,w179,w186,w190,w202],[w126,w148,w154,w179,w198,w201,w202],[w56,w126,w148,w179,w186,w190,w202],[w56,w126,w179,w186,w190,w202],[w112,w126,w148,w154,w179,w186,w190,w202],[w21,w126,w148,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_19 : LevelN true n103_T 7 n103_d7_19 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x10c86000010c8605,0x200e07040000005,0xf800009b4ac060b,0xa4160b148541e05,0x301843060240043,0xf800ce0f0799c00,0x338903a1d0e8003e,0x10c863a960000048,0x3388643249266c3a,0xe89225028940ace,0x1282805028fc0000,0x180c00128160b,0x763b000fc7e00,0x10cfa3e059249200,0xb8fa43218000043,0x40202010041004,0x140812020100802,0x101006000101204,0x241204020100806,0x2409020101008,0x783c43000008643,0x10c8600218008643,0x10c8600218001243,0x10c86432190d1843,0x10c8600218008643,0x1ec10060410c0043,0x1c0e06008040c06,0x200c08030200c06,0x181006040181006,0x340e07040000006,0x202808108204208,0x200c00040541014,0x340e0d038340c08,0x1c1a070001c1a07,0x8442210301c0e06,0x200c00108840021,0x5028150a0000c08,0x200c06040200c00,0x200208040040c08,0x4b414e8030200001,0x2c860b14cdc3f37,0x8643058a48629,0x1a9d2432187c2800,0x1b43e1f1722cd536,0xb8160b05a2c526d,0x443e6a3507c5229,0x45701f972e03e11,0x542a1f0f844da6d,0x3e1f]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_20 : List (List Nat) := [[w126,w148,w154,w179,w201,w202,w214],[w21,w121,w126,w154,w179,w186,w190,w202],[w121,w126,w154,w179,w190,w201,w202],[w23,w121,w126,w154,w179,w190,w202],[w6,w112,w126,w154,w179,w186,w190,w202],[w6,w21,w126,w154,w179,w201,w202],[w89,w94,w154,w179,w186,w190,w202],[w42,w126,w154,w179,w186,w190,w202],[w42,w126,w132,w154,w186,w190,w202],[w61,w126,w154,w179,w186,w190,w202],[w76,w126,w154,w179,w186,w190,w202],[w112,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_20 : LevelN true n103_T 7 n103_d7_20 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x10c6c1e0010c8600,0x10c00432190c0000,0x10c8600218008600,0x10c866d0890c8643,0x10c00432190c8643,0xc8643218008600,0xc89380682c060d,0x3c0a001f0fa7244,0x6c29058d85236,0x348000c0a8d86c09,0x7c3e000d83c36,0x3486c36368d86c47,0x4e42a151e0f87c36,0x146cd21f0f82840,0xfc7e360a0500a40,0x2c804a200140a00,0xfc00000a900004a,0xfd6440200f0003f,0x4e0140b00ce8023f,0x2cda299e4ec1044,0x1a8da29149b4160b,0xa452af0f9b6726d,0x1a8da290582d5e0b,0x10e781f369b43e6d,0x10c866d0a1b42a43,0x1b4da1f0f87c8a45,0x2bd5e6d0f9b4226d,0x341a0603818da1f,0x183c06138188406,0x180c00030000c4d,0x792f030180c02,0x404020080c0600,0xc0603020080406,0x241200028482405,0x80606020200c00,0xc24091300c0602,0x6c0402108080403,0x241200090482412,0x80606040200c00,0x424091300c0602,0x1002010080c0202,0x40a010f0040801,0x18020800800020b,0x18160b0f8047001,0x40c020081c0c02,0x183c06018180806,0x180c00030000c05,0xa400009d8180e06,0x2c16110582c5229,0xa4160b058a4520b,0x2c160b05864520b,0xf8163e0582c0a0b,0xa0d42835404500b,0x1a8520b0582c5229,0xa0d46a3504cd429,0xa4506a141aa2e28,0x1a83e290582c1730,0xa43f3c0fcdc3e6a,0x2c520b1482c520b,0xd413099a82613]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_21 : List (List Nat) := [[w126,w150,w154,w179,w186,w190,w202],[w126,w154,w179,w201,w202,w204],[w13,w126,w154,w179,w186,w190,w202],[w18,w126,w154,w179,w186,w190,w202],[w7,w21,w126,w154,w201,w202],[w126,w137,w154,w179,w186,w190,w202],[w28,w126,w154,w179,w190,w201,w202],[w31,w126,w154,w179,w190,w201,w202],[w120,w126,w154,w179,w190,w201,w202],[w126,w151,w154,w179,w190,w201,w202],[w126,w154,w179,w190,w200,w202],[w125,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_21 : LevelN true n103_T 7 n103_d7_21 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 512 7 [0x40208008200401,0x200204008100201,0x41001040041001,0x200204008180208,0x10c86360582c0208,0x4c6c291b0d85236,0x10c863e1b0d86c36,0xf87c43218d87c3e,0x7c860b0590e6229,0x10c86432190c4a43,0xa42243218f88643,0x10c86291482c520b,0xa48643148a47c29,0xf87c432184c7c3e,0x10c7c3e2190c263e,0x80401030185229,0x1c0a070201c0601,0x180e0b038200e1e,0x180c07810180e02,0x67a0101004160b,0x780204008100201,0x40001058040a01,0x18021f008180202,0xa452290582d4c04,0xa4d429148a45229,0xa45229148a45229,0xa45229148a4522e,0xa4520b148a44a29,0xa45229148a45229,0xa45229148a45229,0x948ad4228b85229,0x2bc8a25228948a25,0x544a25128948aaf,0x2bd5e250a8555eaf,0x40207010042a15,0x100204008040207,0x41801028043c01,0x2a27c060081c0200,0xa67c6d089b40000,0x241200048a41205,0x1b43c6d001b4126d,0xa206001f0f80025,0x4a25060245229,0x482429148241800,0x140a6d368946c36,0xa4120914800002e,0x120906024da00,0xf8002536878da09,0xa44a2506024003e,0xa45200000241829,0x94126d09048126d,0xd82236828a4526d,0xd86c00148240a00,0xd84a36000d81236,0xd8003e1f0006c1e,0xd812091b0a4522e,0xa0123e1f0d84a36,0xf82440148a4120c,0x145c05828d84a3e,0x5229128941809,0x301243000a41209,0x783c25048008609,0xa452001f0f80025,0xa412291f0f88643,0x948643090485c09,0xd85236170da0c15,0x301236048245209,0xf86c36128d84a36,0x4c1209048a46c3e,0x241209060241229,0xf87c15128944a25,0xa45209048a45215,0x245225048a41209,0x241229048f85209,0xa45213128241209,0xf87c3e1f0240a12,0x55aa3e1f0942a09,0x6c36000f87c3e,0xd80036148006c11,0x146c001b04c0029,0xd8003e000f80000,0xd86c361b0d86c36,0xd86c36098d86c6d,0x7c3e1f0f80036,0x211081f061b4da0c,0x1b418001f0f8001f,0x3e1f000da84,0x1b0f87c13]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7_22 : List (List Nat) := [[w119,w126,w154,w179,w201,w202],[w126,w154,w175,w179,w201,w202],[w25,w126,w154,w179,w186,w202],[w62,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_22 : LevelN true n103_T 7 n103_d7_22 :=
  levelStep_fast (nl := 101) (nx := n103_x6) (hintWords 256 8 [0x11363636363e3e3e,0x3629363636293636,0x3e3e3636363636d6,0x3636363636363e3e,0x363636d636363636,0x9363e3e3e3e3636,0x3611888811090b0b,0x360b090b09363e3e,0x363e3ed636363e3e,0x2929293611362e36,0x2929362929290b29,0x3625362536252529,0x29290b2929363e3e,0x25290b2929292929,0x296d3e3e6d252525,0xb29292929292929,0x29292929293e2929,0x293e29290b292929,0x6d6d3e3e256d2929,0x150808000d070700,0x1400140009000b00,0x708070d06080806,0x70d070d070d070d,0x80b080906070706,0x608080608140814,0x60808060b090b09,0x701020106080806,0x1e01040104010101,0x701000108010501,0x151507010601]) n103_cfg n103_l6 n103_len6 rfl (by decide +kernel)
def n103_d7 : List (List Nat) := ((((n103_d7_0 ++ n103_d7_1) ++ (n103_d7_2 ++ (n103_d7_3 ++ n103_d7_4))) ++ ((n103_d7_5 ++ (n103_d7_6 ++ n103_d7_7)) ++ (n103_d7_8 ++ (n103_d7_9 ++ n103_d7_10)))) ++ (((n103_d7_11 ++ (n103_d7_12 ++ n103_d7_13)) ++ (n103_d7_14 ++ (n103_d7_15 ++ n103_d7_16))) ++ ((n103_d7_17 ++ (n103_d7_18 ++ n103_d7_19)) ++ (n103_d7_20 ++ (n103_d7_21 ++ n103_d7_22)))))
theorem n103_l7 : LevelN true n103_T 7 n103_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n103_l7_0 n103_l7_1) (LevelN_append n103_l7_2 (LevelN_append n103_l7_3 n103_l7_4))) (LevelN_append (LevelN_append n103_l7_5 (LevelN_append n103_l7_6 n103_l7_7)) (LevelN_append n103_l7_8 (LevelN_append n103_l7_9 n103_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n103_l7_11 (LevelN_append n103_l7_12 n103_l7_13)) (LevelN_append n103_l7_14 (LevelN_append n103_l7_15 n103_l7_16))) (LevelN_append (LevelN_append n103_l7_17 (LevelN_append n103_l7_18 n103_l7_19)) (LevelN_append n103_l7_20 (LevelN_append n103_l7_21 n103_l7_22)))))
def n103_x7 := toC16 n103_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len7 : 268 = n103_d7.length := by decide +kernel
def n103_d8_0 : List (List Nat) := [[w126,w148,w154,w179,w186,w190,w202],[w6,w126,w154,w179,w186,w190,w202],[w86,w93,w126,w154,w179,w186,w190,w202],[w86,w126,w154,w179,w186,w190,w202],[w78,w93,w126,w154,w179,w186,w190,w202],[w78,w126,w154,w179,w186,w190,w202],[w93,w126,w154,w179,w186,w190,w195,w202],[w11,w93,w126,w154,w179,w186,w190,w202],[w89,w93,w126,w154,w179,w186,w190,w202],[w89,w126,w154,w179,w186,w190,w202],[w93,w126,w154,w179,w186,w190,w202,w209],[w126,w154,w179,w186,w190,w202,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_0 : LevelN true n103_T 8 n103_d8_0 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 256 8 [0x5011c0705071c01,0x704071d01080701,0x71f0700071e0714,0x10e0e0106070706,0x103040b010b0403,0x105080f010f0805,0x609080c010c0809,0x2004010410011111,0x801080108010801,0x1411060e010e1108,0x6041f0400041e04,0x1014191e00060804,0x808060608080600,0xe0e01050e0e0106,0xb040301100e010d,0x140e0e0103040e01,0x150e0e01050e0e01,0x10e0e08090e0e01,0xd0d04040d010808,0xe0d0d0d0d0d0d0d,0x1040104010e0808,0x108010801080108,0x4210e11080e080e,0x40e042104210421,0x1414141514140408,0xe08080e0e08080e,0x101da0a010b0101,0x105010f0102010a,0x1db010d0111011f,0x1010a040101010a,0xc01120125010304,0x10add01dc010901,0x2adf0401de0a0101,0x3040a03010a0303,0x303011203030103,0x303010903030105,0x303010e03030109,0x40403010a0a01e0,0x909091212121203,0x104010a0a0a0a09,0x109011201120104,0x304032701270109,0x304030403040304,0x1212121209121204,0x209090909121212,0x102020202020b02,0x101010a02020205,0x402040204020402,0x202020204020402,0x40a040102030401,0x402040204020402,0x202020202020402,0x201e20401e10202,0x3022ae327042704,0x3020a0203020502,0x3040a0203020b02,0x403021204030203,0x403020904030205,0x403020e04030209,0x2030302020202e4,0x902120212020a04,0x4020a020a020902,0x40204020a040203,0x402040204020402,0x304030312040302,0x304030403030904,0x1212121209121204,0x209090909121212,0xc0230020c020202,0xc01191101021102,0xe602e5090202020c,0x202020202020202,0x10232e702020202,0x202330201020101,0x2051f1fe81f1f04,0x20d02e901010f02,0x101111101090101,0x10f010401040137,0x1ea010d01020105,0x104010401010111,0x10c0c01010c0111,0x138ec01eb011911,0x1f1f0401ed390101,0x101ee1c010e0101,0x10f01040104010d,0x1020111011f0105,0x10401040101013c,0x10001e5013d011e,0x107f0060101ef0d,0xf3f20401f11c0101,0x3010d0d011cf407,0x50103040b010b04,0x901051e0f010f1e,0xf00609000c010c00,0x4071d013c070141,0x1c0700071e073d07,0x106f5071c070607,0x11e01f7040104f6,0x10d0100013c013d,0xf80400041e043d06,0xf91e00060d040604,0x6060d0d0600fa3d,0xdc02020202060000,0x15024b0214022102,0x801ef0d0102eb02,0x20202410202020e,0x202fb0802020202,0x2fc021102020a02,0x227020102010101,0xf020205fefd0402,0x20201011f020211,0x20d020d020d0202,0xd0e020d020d020d,0xe020d02020e0802,0x221022105020e02,0x215021502140214,0xa02020e0802ff08,0x212111020e020e02,0x80e212121212121,0x3020e02030e0e08,0x1414141514140b0e,0xe02050e0e08080e,0xe08080e140e0e02,0x150e0e020e02090e,0xe0e08]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_1 : List (List Nat) := [[w1,w93,w126,w154,w179,w186,w190,w202],[w1,w126,w154,w179,w186,w190,w202],[w82,w93,w126,w154,w179,w186,w190,w202],[w82,w126,w154,w179,w186,w190,w202],[w4,w93,w154,w179,w186,w190,w202],[w93,w126,w129,w154,w179,w186,w190,w202],[w93,w126,w129,w179,w186,w190,w202],[w47,w93,w126,w179,w186,w190,w202],[w93,w126,w148,w154,w179,w186,w190,w202],[w6,w93,w126,w154,w179,w186,w190,w202],[w21,w93,w126,w154,w179,w186,w190,w202],[w93,w126,w154,w174,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_1 : LevelN true n103_T 8 n103_d8_1 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x6000d008700201,0x40801020043801,0x44021f00814020f,0x40201040040401,0x50024e008100204,0x2002010a805cc01,0x4020d80834020e,0x40e0404008201001,0x4380e008341c0e,0xc080e0082c0803,0x381c010a0381c01,0x380215070380205,0x20020e07020120e,0x341a04020340208,0x341a0d068341a0d,0x4080107020100e,0x200208008200204,0x841001040041001,0x104204108104204,0x54281402020080e,0x381008070502814,0x38040207020100e,0x80402050080402,0x100401010080217,0x80a02078084e02,0x8040100844041f,0x1440426013740402,0x9d802000083c02,0x4041a01013c00c01,0x80402010080402,0x41c02010141a0b04,0x181c41010440d08,0x140c170bc240405,0x181402088181c02,0xe140b0302c4c03,0x781e06078780a06,0x300c0c000240c05,0x8041c780181200,0x1440426010980402,0x88202000083c02,0x42c8207208088206,0x4380426014361806,0x15c0400010780451,0x1a200d0143c0c02,0x4444c00130783c51,0x780006068340c00,0x341a060044ca312,0x4501006000000c06,0x3d5e2110405c2f15,0x20220808c581008,0x1341042041081117,0x209808260209a08,0x109bc0d06834140a,0x1309a5d2e935c242,0x3ec10f578931dae7,0x22331885c160808,0x20760826c681042,0x201008040e8104c,0x10898422f1089a08,0x134840804108851b,0x209a4c8e936385d,0x49808041309a08,0x28020101804020a,0x406010082c0201,0x4020a020040201,0x42401128040604,0x430022100824020c,0x368020a050040401,0x44e01050041401,0x402018c028080a,0x7c02050083c0202,0x63c01068042201,0x4c204008041404,0xac0232008b00262,0x10081f138044e01,0x9c142a0c89c081f,0x4140a05004020a,0x2c140400814020b,0x4c401710101601,0x3d8022b008c8022c,0x14140186c1802fc,0x28a40500c7c140a,0x188c42c290280804,0x28142b190c8562c,0x28c20405464140a,0x45601160045801,0xa8a52100c80022b,0x28085205010a404,0x1481404290124452,0xa85924310b00923,0xc8566216188582b,0x8040a05008642b,0x28c204010140405,0x80802020080802,0x440404010100404,0x8160405808080a,0x100404010100404,0x4380404013dc0802,0x188042c010100452,0x81402190085602,0x148085201468140a,0x10a40429010a404,0xa85819310b00852,0xc8566216188582b,0x70020104004642b,0x41c01008280201,0x40801008040a01,0x7c0214008780204,0x5fe08008040001,0x28020200c3c0c01,0x4020700bb8021c,0x100201008201001,0x40a01078040801,0x10020200844021f,0x42e19008041a01,0x4020a008041c01,0x802010e004020e,0x4030006804020a,0x41e01020040801,0x802110087c0205,0x40801008041001,0x7c0214008440204,0x41c08008042a01,0x4020106c401a01,0x5c0217020041008,0x5c320d008040201,0xc16020580c0203,0x17c140b0082c0602,0x64a0a2f8081402,0x3c0a0a088040402,0x341a1f020100a0f,0x28060a050282326,0x4806031382c160b,0x24180c048484a25,0x44140a8888442f8,0x1483f1b05028140a,0x280804089481522,0x7c3f270f87c4e0a,0xc0c010381c1427,0x84221008844202,0x48060b0580c0606,0x180c000483c1e,0x9c1407030381c06,0x108140a210081407,0x40401211080528,0x3c0a0d06948a402,0x10221f0f8440a0f,0xaa5204068340804]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_2 : List (List Nat) := [[w7,w93,w126,w154,w179,w186,w190,w202],[w93,w126,w154,w179,w190,w201,w202],[w23,w93,w126,w154,w179,w190,w202],[w93,w126,w154,w179,w186,w190,w202,w214],[w24,w93,w126,w154,w179,w186,w190,w202],[w126,w154,w160,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w205],[w126,w154,w166,w179,w186,w190,w202],[w37,w126,w129,w179,w186,w190,w202],[w103,w126,w154,w179,w186,w190,w202],[w2,w126,w154,w179,w186,w190,w202],[w104,w126,w129,w154,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_2 : LevelN true n103_T 8 n103_d8_2 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x2254020680c0208,0x81b2b008340602,0x340202010041a02,0x341a2f078340a0a,0x10220d0f8345405,0x2c060d068201004,0x24242512848060b,0x34100806824180c,0x9c100806820100d,0x284e0a2902a4652,0xaa580d020101a27,0x37c1e0f078442211,0x25c60b1402c5009,0x7c260c7407c1211,0xbc5e1904864220c,0x3c85e2f0783c1e0f,0x44a0e1581055faf9,0x3c1e11088441e0f,0x3c3211078a01e28,0x3c1e2f0783cdc1f,0x470dc6e079b8dc0f,0x64222814490320f,0x442e110885c2211,0x4432110c8441e0f,0xcc51270f8a03211,0xa25828948a01e0f,0x465a1f088a85411,0xbc5e0f178bc3e19,0x140a25088140a0f,0x140a05028144a11,0x440a6f028440a11,0x440a11028645411,0xa80a05028442211,0x48540b3782cde12,0x44181f0607c1211,0x5206147f3e9e609,0x442211028162708,0x440a6f029bc0a05,0x1c0e005380143e05,0x44de6f150a80b1d,0x442e1108844222a,0xa8de1f378442217,0x7c221f089bc546f,0x2c1609068341008,0x300014128942809,0x4000804000000c,0x20020e0400a5c00,0x20100d97800040e,0x81a0206820100d,0xcc0401010046432,0x7e5a1f0f8101a04,0x34220f028340a1f,0x181a0d0687c1a0d,0x80c15010541801,0x8981f0a8042a0c,0x8033038930040a,0x1466040207c0202,0x44220d068141e0f,0x2c16090381c2211,0x3000140f0782809,0x1c0c0e07018000c,0x130981f0c81c2211,0x441a110f87c6432,0xc060a05028140d,0xc06030500c0a03,0x4824030500c0603,0x281209048242412,0x28060301828140a,0x2806030180c1603,0x4824120900c0603,0x9c2227048241209,0xc06030180c0611,0xc06050180c0612,0xc12030180c1203,0x4c40603018380603,0xc24030180c0603,0xc06030180c1203,0x2424120180c060a,0x482412090482412,0x202e0d048241209,0x341a0d068341a08,0x341a0d068341a0d,0x381c08040341c0d,0x381c08070201a0e,0x202808108204205,0x201015040541014,0x401011040201c08,0x841408070201c08,0x844221108844221,0x381c0e04020420e,0x2c1c03040381003,0x3828140a0542814,0x141c0e070201014,0x38280e070201c08,0x241c15070201c08,0x202a0e070201c08,0x180e080385c1c0e,0x140c1c038380e1c,0x780e1f038740e1d,0x700c070f81c0007,0x202006030700e07,0x4c84e0503038100a,0x7810110b8203a08,0x200c08088200008,0x200606088181011,0x140c030402c0c0b,0x180a08078181e08,0x24100c030301009,0x743c1e0f8442206,0x204e060007c3a00,0x44321e000184e08,0x7c10080f8180017,0x7c0c080f8200c06,0x198140a050284e0a,0x198160a0502c1411,0x1e4f26b3b9e0f077,0x4c84e111389c226b,0x1980a66050141466,0x1e0ee6605028140a,0x28d6793c9acee78,0x198141133028140a,0x1accc6b331dccc77,0x1dc3e66139984e66,0x198146b33028ee66,0x9ccc0a05198d61f,0x1acf4770c9e0ee0a,0x1acf26b3c1dcf077,0xc06061080c0e79,0xc06270180c0c11,0xc0c120180c0c03,0x181200018180a03,0x281403030240003,0x1c06070181c1407,0x240e00038480e12,0xc06060381c0c07,0x2412090480603,0x181a0d030001209,0xc06000180c0603,0x4800060180c0c00,0x341a06000482409,0xc0606000000c06,0xc10110400c100d,0xc10030180c4e08,0xc06080c0480603,0x2406030404c0a03,0x3806080480c0608,0xc060306820100d,0x341a0d068341a03,0xc1c08040381a0d,0x2024081080c1003,0x201009040241012,0xc0603018201008,0x2010030180c0603,0x482412048482403,0x20100e07020100e,0xc06030500c060e,0xc06030180c1403,0xc0603018280603,0xc24030180c0603,0xc06030180c1203,0x1406030180c060a,0x2814030180c0603,0x48241205028140a,0x281409048241212,0xc060a0180c140a,0xc06030180c0603,0x4824120900c0603,0x9e6627048241209,0x4812120909c4e27,0x242412090482412,0x241209]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_3 : List (List Nat) := [[w104,w126,w148,w154,w179,w186,w190,w202],[w6,w104,w126,w154,w179,w186,w190,w202],[w104,w126,w154,w179,w190,w201,w202],[w69,w126,w154,w179,w186,w190,w202],[w69,w126,w154,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w210],[w77,w126,w154,w179,w186,w190,w202],[w110,w126,w154,w179,w201,w202],[w24,w110,w126,w154,w179,w186,w202],[w126,w146,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w203],[w126,w154,w179,w186,w190,w192,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_3 : LevelN true n103_T 8 n103_d8_3 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x2014030080c0804,0x28020a01820060a,0x500e07008201001,0x3e1d000503c1e,0x740a1d030201006,0x341a07020100e05,0x3c1e050182c1603,0x984e09060301205,0x344e7b0ecccf627,0xc0601084d04e0d,0x341c0d00828140d,0x341a05028340603,0x3c0a030682c061d,0x34120d060340a0d,0x4100800810080d,0x5428113f0501a0d,0x341008068543e7e,0x34422706810080d,0x24127f9a8344e0d,0x24522804824520b,0xa45209048a45009,0x245229048243209,0x3c1209148241213,0x241229128241229,0x3c5028048245215,0x241209078241e28,0x301209048241229,0x941e0f078941e09,0x241229078a01e28,0x241809048a45009,0x4d04a0f078941209,0xa41229148ba6a2e,0xa41229048a41229,0x242412090245209,0x944a09048241809,0xc0603078944a0f,0xc060b0180c0605,0xc16030180c1603,0xc24030180c0603,0x240603018140603,0xc06030480c0603,0x28140b0180c060e,0xc16030180c140a,0x4824120900c060b,0x542a0a048241209,0x2c060b0180c060a,0x242412090480603,0x442a15138241209,0xc06030900c0603,0xc06090180c0612,0xc16030180c1203,0x2424120902c0603,0x482412090482536,0xc1209048242412,0x2c060b0182c060b,0xc12030900c2403,0x28320b0182c0609,0x242425128481411,0x282a1540024180c,0x301809090944a12,0x9424110a8543209,0x641219094dc3281,0x242a09128482a12,0x341a0d040201a15,0x1a0d068341a0d,0x20100d000001a0d,0x201c0806800000e,0x20160804814000e,0x541000040501014,0x201c08040641008,0x201c08070203208,0x24000b0482c1211,0x8040000009,0x2c0003040381003,0x5029380a8502800,0x8040002800,0x50000e040381005,0x1c08040381200,0x38100a07024000e,0x38100e0a8001c08,0x140c0e038300c0e,0x182a150c8182a07,0x2c1603030542a11,0x540a06018241606,0x140c050a83c0c15,0x1812000a8181c00,0x240e11038641209,0x1c3c074281c1607,0x1ce206038540e00,0x24160b048182a07,0x542a00088783c11,0x182a0d068640c00,0x241200058241609,0x540006068340c00,0x341a06000542a15,0x181200000240c06,0x242e110484c2613,0x2432090c8242217,0x21832259bcd83209,0x642a1904ce02a09,0x24160b0483c220f,0x1b8dc0f0783d0c0f,0x24160b0483c2a15,0x542a190883c1e11,0x2c120b0482c1211,0x2182a15432181609,0x140e0706834000f,0x540e150381c0a07,0x542a070481c1607,0x541209038541e07,0x2a000a8001815,0x540015048002a09,0x3800070a8540015,0x1c22070c81c1c00,0x1c180c0382c0e09,0x1c0e07038300e25,0x944a0c0482c1609,0x2c1207068340e0c,0x1c0e0d0681c1609,0x150e090081c1a0d,0x21c6e01028043e1f,0x300804060043e11,0x301811060450e0c,0x3002871ba1c6e87,0x2c020b0200c020c,0x41e11028040604,0x30180900814180f,0x7e7201048440a01,0x10021f0f838020e,0x41801088040801,0x44021106004180c,0x30080c020302201,0x101804060101804,0x30181f0607c180c,0x30220c088441811,0x341a0d06820100d,0x341a0d068341a0d,0x381008068381a0d,0x38100e040341c0e,0x501021040840a0e,0x202a080a8202808,0x227408040201008,0x84421104038100e,0x384221108844221,0x381003070381008,0x502814058380608,0x3828140a0527615,0x141c0e070201014,0x381c0807020260e,0x38100e070601c14,0x38120e070541c08,0x382a0e070201c08,0x7c0e8907038100a,0x1c18074501c1807,0x180e0c038000e1e,0x140c19038380e09,0x300c890381d1206,0x303c1e06031148a,0x7e7206000301800,0x340c11034f67811,0x181e0f0300c0d,0x2d140303000180c,0x341a0605818060c,0x260c098780006,0x180a1e078780a06,0x18180d068300c0f,0x181c00060001206,0x300c00060000c05,0x301806]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_4 : List (List Nat) := [[w15,w126,w148,w154,w179,w186,w190,w202],[w6,w15,w126,w154,w179,w186,w190,w202],[w15,w126,w154,w179,w201,w202],[w15,w126,w154,w179,w186,w189,w202],[w4,w118,w154,w179,w186,w190,w202],[w89,w118,w126,w154,w179,w186,w190,w202],[w36,w118,w126,w154,w179,w186,w190,w202],[w60,w126,w154,w179,w186,w190,w202],[w103,w118,w126,w154,w179,w186,w190,w202],[w68,w126,w154,w179,w186,w190,w202],[w109,w118,w126,w154,w179,w186,w190,w202],[w14,w118,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_4 : LevelN true n103_T 8 n103_d8_4 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x203e0c008300000,0x4e4021f06020193e,0x10081f008201001,0x1c0e140f078288b,0x700a1c030201006,0x341a000381c0005,0x3c1e050482c1609,0x442209060301205,0x7c220d06845188c,0x40e070f87e7e1f,0x3403400f8341c0d,0x140a0d060301a0e,0x241a0b0687c1a0d,0x541a0d028341e05,0x341a19048341a0c,0x7c0208040041a15,0x5022110a2340804,0x541a08040341a0d,0x34220d068341a0d,0x341a150ad042a1f,0x302e1f060642613,0x30180c098303e13,0x4c180f0784c1813,0x1b82613064ec260c,0x3c500f0603c3e0f,0x1b8260f0783c260f,0x3050280603cdc0f,0x5043f3f0f83c1e1f,0xa0180c0783c181f,0x4c260f0984c500c,0x30220c04824120f,0x9418090582c121f,0x340e0d068341825,0x440e19038381a0e,0x1c18070581c1207,0x1c0e050381c0e25,0x2c12070381c0e05,0x1c182512830120b,0x1c1a0d0381c2211,0x4c1207058241609,0x1c1a0d0381c3209,0x4c4a8e4703c4a07,0x301a0d0601c1e07,0x341c07060300e07,0x1c10070401c100a,0x200e08038200e08,0x181c0e0381c1007,0x340c0d0681810f5,0x181a06068181a06,0x841c8f030000c00,0x2028080a0204208,0x201006040541000,0x840021108844206,0xc08040180021,0x200c000a0502a14,0x180c08040180c08,0x340d42038182206,0x183c06a18184206,0x180c00030000c05,0x341a067a81c0c41,0x180806068040c06,0xc0d030340c0d,0x180c07030180006,0x180c00005168806,0x181a06a301c0c1c,0x5228e06030284206,0x180006028183c06,0x180e060e0180c00,0x181a0d030340406,0x340c0d030340c0d,0x80c06000180006,0x3ca48180c06,0x340a01028341c01,0x1006010e034020d,0x14020302034020b,0x40a0d068041e0d,0x241a0d008301a0d,0x341c01070340a01,0x41a0d06834020d,0x341a0d06810080d,0x341a0d068341a0d,0x40801068341a0d,0xf00290008f00204,0x34020d068047801,0x108e0448011200d,0x240080d02034094a,0x341a47a62429691,0x181a0d068341a0d,0xf00c21038181606,0x183c060681a9a06,0x180c00030000c05,0x340c0d0301c0c0a,0xc0606030341a06,0x180006068181a06,0x180c06038180c00,0xc0a030180c0000,0x440603018340603,0xc06031380c0603,0xc06030900c0603,0xc06090180c0605,0xc1c030180c1203,0x341a0d068340603,0x34060d0180c0603,0x341a0d068341a0d,0xc0603068341a0d,0x4824120900c1403,0x341a0d048241209,0xc06030900c060d,0xc0603018240603,0x48240d0180c0603,0x341a0d090482409,0x180c0d068341a0d,0x187806a701c0c0c,0x180c0a108180c47,0x19261e0301aa14f,0x180c00032480a06,0x340c0d0301c0c71,0x181a06068181a06,0xc06068000c0d,0x180c06038180c0d,0x1c0c09030180000,0x840d51030f00c15,0x180a060f0192806,0x180e06448180c00,0x340c0d030340c0d,0xc06068181a06,0x1c0c06068000c0d,0x180c06]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_5 : List (List Nat) := [[w118,w126,w129,w154,w179,w186,w190,w202],[w47,w118,w126,w154,w179,w186,w190,w202],[w118,w126,w142,w154,w179,w186,w190,w202],[w118,w126,w154,w179,w186,w190,w199,w202],[w20,w118,w126,w154,w179,w186,w190,w202],[w54,w118,w126,w154,w179,w186,w190,w202],[w118,w126,w148,w154,w179,w186,w190,w202],[w55,w118,w126,w154,w179,w186,w190,w202],[w118,w126,w154,w173,w179,w186,w190,w202],[w21,w118,w126,w154,w179,w186,w190,w202],[w118,w126,w154,w174,w179,w186,w190,w202],[w118,w126,w154,w179,w190,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_5 : LevelN true n103_T 8 n103_d8_5 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x5481a03008184221,0xc020daa54c0c0d,0x9c234908bd80344,0x118080a021180601,0x242425128480603,0x1c140a05024180c,0x280f56aa8281a0a,0x28422105028140a,0x783c05052584221,0x55c0c004a2500005,0x2ab206ac0381a0e,0x29255bad2584221,0x9255d2311ab80a,0x34040d068100606,0x1c0e0aaf0180803,0x780a0a4b084420a,0x1800944a0000a1e,0x128a08040181c0e,0xc0811010f004f7,0x484a250900c0804,0x280402048301809,0x852c0204020040a,0x124471e57c420a,0x340000048040c15,0x41a010007c0006,0x240804000040011,0x60004a00,0x1c6e07000000000,0x12800000000015,0x24c3c00005800021,0x180000490140000,0x1e0180000,0x8043c040200000,0x9418090582c123c,0x18120c060241825,0x80c0d01036c294,0x25c040206a501a0c,0x810080101d2807,0x250000000250003c,0x252c4944a0852821,0x251281e028780a94,0x300c01030381c06,0x441a0d008341a11,0x8e0703a502206,0x780a94108852800,0x381c064a2500a1e,0x42211008542a06,0x944a0c048100809,0xe0700906030120c,0xf128001c0542a38,0x1206012512800,0x18000d000081a00,0x25000990381c0163,0x5900000050840000,0x930f0000165,0x6000012405,0xf00402000201006,0x4a00048001600,0x8040000000000c,0xf00000010201002,0x180000b30007800,0x340c060e0040c07,0x40a01030440c06,0x340206030341006,0x181a06068180806,0x180c00030000c0d,0x5080c07068180e06,0x380c06030180e06,0x183c06b38184206,0x180c00030000c05,0xc0603036bf5a,0x340c06088180c00,0x183806030140c06,0x5180e06030340e06,0x181421030181c06,0x140c1e035a6d006,0x180c06000180006,0x180c0d010180c07,0x181a06068181a0d,0xc00030340c0d,0x180c41030080c06,0x340c0d03018795b,0x440021000000006,0x3000188e00,0xc0000098000c0d,0x4a00018001600,18,0x15038280e00,0x2800004a2500000,0x140000498780000,0x180000030000092,0x5a80094000000021,0x3416030300c0000,0x2c0c0b01834060d,0x2934070681d340a,0x16c4a0f1296b,0x184221028783c05,0x45f021108181c0e,0x2c160b2200e9411,0x484a250900c0644,0x110140a048301809,0x2ab80a108841444,0x2508844000844200,0x180e064a252da94,0x180606030340c0d,0x180c0b030181a06,0x180c0d068180c03,0x181a06068180603,0x1c0c06030000c00,0x1c0c210301c1a06,0x844206030184206,0x140c21030380c06,0x340c06000180006,0x546c00000180c06,0x4400111b3e40015,0x1636048029636,0xd80009000246c0b,0x246c0006000260c,0x3c000f1b24c0019,0xd8dc0f078012636,0x6c281b0a06c47,0x24c1e00372506c6e,0x541e36370d83c36,0xa0515d078002a36,0x5980094b12500047,0xd86c00238783c93,0x2da94145a80000,0xd86c00140783c94,0xd80000492492800,0xd86c93000006c00,0x93]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_6 : List (List Nat) := [[w23,w118,w126,w154,w179,w190,w202],[w118,w126,w154,w179,w186,w189,w190,w202],[w24,w118,w126,w154,w179,w186,w190,w202],[w4,w126,w154,w155,w179,w186,w190,w202],[w4,w126,w152,w154,w179,w186,w190,w202],[w126,w152,w154,w179,w186,w190,w202],[w126,w154,w177,w179,w186,w190,w202],[w4,w126,w129,w154,w179,w186,w190,w202],[w4,w47,w126,w154,w179,w186,w190,w202],[w4,w126,w154,w179,w186,w190,w199,w202],[w4,w20,w126,w154,w179,w186,w190,w202],[w4,w126,w148,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_6 : LevelN true n103_T 8 n103_d8_6 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0xa05129000a00,0x2480a05028140a25,0x2512805378152405,0x100000520000dc92,0x22407d0002814,0x2c8012005308011,0x1200091001600,0x14000900030000c,0x14de051e014e005,0x140094028000a6f,0x2480a000a1002805,0x1289400248de6f,0x250de00001008000,0x201000000,0x181a06038180000,0x340c0d030340c0d,0x180c09030181a06,0x140c06060180c0d,0xc06068000c06,0x340c07030180c0d,0x1c0e07035380c07,0x188e3c030180c06,0x5bc0d6e050184206,0x180a93030780c06,0x181a06000000c92,0x180c06000180c00,0x181a06030300c06,0x180c09030180a06,0x182a07030181a07,0x540c21030540c15,0x180006028182a06,0x340c0d0301c0c06,0x181a06068181a06,0x180c0d000180c0d,0x1c0e07030181a00,0x180000030182a06,0x200e07038180006,0x1c0e07070080e0e,0x1c10070401c101c,0x80e08038200e08,0x1c0e078b0200e02,0x340e070381e2a07,0x840e08038080407,0x840e07038541008,0x140e211081c0f70,0x1c2a070a81c2807,0x1c28150381c0e07,0x3802070881c0e07,0x100e08070200e07,0x1c10070401c1007,0x3d40e070381c0e08,0x200e0d0381c0e07,0x1c0e070381c0f17,0x1c10070401c1007,0x200e08038200e08,0x2010210381c0e07,0x7002140a81c0e15,0x40a010e01c0a07,0x1c3a010e0200e1c,0x540e1c038500e04,0x1c0e070381c3807,0x2c0803008381c01,0x200a01018101601,0x2402050403c020f,0x41208060041808,0x440e0e008380e10,0x6e40400812e201,0x6e608008200208,0x38020e040041174,0x102a04540102807,0x500e080201c0975,0x200e15bb852ecaa,0x280e080401c0e08,0x140e030381c1407,0x1c06030181c4207,0x1c24070901c4203,0x1c0e07038240e09,0x8406210180c0e07,0x4806030180c0607,0x241209048482412,0xc0603038381c07,0xc06070900c0607,0xc0e090180c0e05,0x1c1c070181c1203,0xc06030182c0e03,0x1c0603018240603,0x4824070180c1c03,0x381c07090482409,0x284207070380e07,0x22f3780380c0208,0x8402030081c1c21,0x22e201108844e11,0xc1404040100603,0x841809090844a12,0x1c1407050844209,0x84140a05466300a,0x204221108284221,0x2b02a050783c0a08,0x201c081081c2aac,0x204221045ec0f7a,0x22f82110a9c4221,0x1c0602042c2fa08,0x80e0e02022fc04,0x440408020281003,0x100808b90101002,0x301012040941003,0x1c1008010081208,0x20117f050200e0d,0x200a08078204208,0x1c10080385410ac,0x8100804468100a,0x204208040201002,0x201094042c07408,0x22e608040082202,0x30102504024100b,0x381008048202a08,0x1c1c02040300407,0x25c10080100b0008,0x3410070401f0208,0x202a08040080408,0x841008560201008,0x200a150ae082aac,0x201007040541e08,0x442207070041007,0x541801038382a08,0x542a11088540294,0x54120402026e801,0x242a15048302a25,0x54740703ab02a15,0x3c0aac108855815,0x201007040200a0f,0x5470150a8e87407,0x182a150a8201015,0x200e012081c0e06,0x1c10070201c1001,0x1c0e08038200e08,0x1c0e077a8180e07,0x1c0e06038211e06,0x200e08038200e06,0x1c10070401c1007,0x1c10081081c0e08,0xa0540e07]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_7 : List (List Nat) := [[w4,w55,w126,w154,w179,w186,w190,w202],[w4,w21,w126,w154,w179,w186,w190,w202],[w4,w126,w154,w179,w190,w201,w202],[w4,w23,w126,w154,w179,w190,w202],[w43,w126,w129,w154,w179,w186,w190,w202],[w43,w126,w154,w179,w186,w190,w202],[w126,w128,w154,w179,w186,w190,w202],[w126,w129,w154,w179,w186,w190,w202,w211],[w126,w154,w179,w186,w190,w202,w211],[w5,w126,w154,w179,w186,w190,w202],[w59,w126,w129,w154,w179,w186,w190,w202],[w59,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_7 : LevelN true n103_T 8 n103_d8_7 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x81006030700e07,0x200e08038200e02,0x1c10070401c1007,0x1c1a070381c0402,0x1c0e0803c540e07,0x1f06210381c4221,0x540e15038140e14,0x80406038200e07,0x1c1007038204206,0xc06080a0540e08,0x1c1c0b0402c1607,0x842221050840603,0x84160b058840775,0x242421128480603,0x1c1421108244215,0x570808042b01407,0x8442050783c0a21,0x110151b038201007,0x86f821050844244,0x2b15cae108844215,0x1b82a360a8570a15,0x542a3e088542a3e,0x2c7c0b368247d76,0x5432091f0f8126d,0x242a130a8f87c15,0x542a3e078542a3e,0xda386e0a8547cb1,0xd8da36141b86c3a,0x3c6c6e0a8d82a15,0x546c6e1b03c6cb1,0x1b6fa15078d82a3e,0x542b820a854746d,0xf82a3a0783d6215,0x6142a6d0a8542a3e,0xf8da6d079b5586d,0xf82a140a050da3e,0xf962150a8f87c3e,0x5028051f8542a3e,0x248284002814283f,0x50283f08850283f,0x2c7e0b590487f77,0xfc2a14048fc24b2,0x140a051f8242814,0x500a14028140a05,0x5428140a0156405,0x163a700a0fc7e05,0x156405379c00a3b,0xfc2840028540a15,0x2c964b00a0140a05,0xfc28150a8542ab0,0x2c9641559054283f,0x507e3f0a2c87e3f,0x41405018280201,0xc020a05028140b,0xc1404050100603,0x241209090482412,0x4078610886a609,0x414030080c1403,0x28060301804151f,0xc060a0182aaa03,0xc12030900c2403,0xc158801e1c0609,0x24240313e240603,0xc06120480c1403,0x2814050502c1403,0x280a0a0180c140a,0x3c4a050900c060b,0x301209028481e25,0x553140904830180c,0x2b1d8d076301d8b,0xc060a0502814da,0x944a120180c140a,0x5581409060301212,0x28140305028140a,0x301212128942403,0xc4f9013e3c120c,0x240609018480612,0x6444a120500c1403,0x94242509024f412,0x1c0601060241809,0x1c020300e480e05,0x480e040380c0227,0x1c12070001c2407,0x8406010301c0e06,0x4806030080c0604,0x6010280c0601,0xc0c090000c0209,0x4802040081002b3,0x40001048042401,0x100604018180221,0x4008060200c0800,0x481212000180603,0x180c12090180012,0xf0e0d018180000,0x64c43571080c4f20,0x201021018284221,0xc12030900c2403,0xc10010180c0209,0xc0608598840621,0x44201ca0840208,0x9c4211008841421,0xc1003018242403,0xc14080200c0608,0x482412048100608,0x41209048242412,0x34060d040201a01,0x341a0d06834060d,0x20100d070341a0d,0x201c08068381c0e,0x204208018141c0e,0x541009040501012,0x381008076541008,0x20140e050201c08,0xc1c1104038100e,0xc4209018480612,0xc10080180c1215,0xc100e0400c060e,0x5024150a048160e,0x141c0e040201c09,0x38280e070201c08,0x381009070381008,0xc06080a8381c08,0x414050180c0601,0xc03960680c0603,0xc06010180c0827,0xc0603008602403,0x240603018042605,0x6412030180c0213,0x41008008380608,0x341a0d018100803,0x201c0d068341a0d,0x40801020041c08,0x200208008200208,0xc1c08008201c01,0xc1204018100604,0x4808080200c0803,0x201c12090481212,0x54c1c08040381c08,0x841c0310e5c140a,0x44e11138841601,0xc0604050116603,0x241212090482403,0x6200e03008041209,0x5eab0b30189e4207,0xc24030180c4203,0x180200018240012,0xc4e03018044203,0x9c0399cc0040603,0xd6603018242403,0x1ea806090240603,0x2c0d9a038140c05,0x1814b3088181c21,0xc1606072cc4203,0x3c3c050306c079b,0x1206028481e06,0xc0c09000300c0c,0x1c06071381e3c03,0xe1e038480e21,0x1c0f590301c1807,0x4806211080c0d7b,0x180c000483c1e,0xc0d9d108873806,0x609000480612,0x6780603598840606,0x16612cf8780006,0x6030484206,6]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_8 : List (List Nat) := [[w126,w129,w148,w154,w179,w186,w190,w202],[w126,w129,w148,w179,w186,w190,w202],[w6,w126,w129,w154,w179,w186,w190,w202],[w55,w126,w129,w179,w186,w190,w202],[w21,w126,w129,w154,w186,w190,w202],[w7,w126,w129,w154,w186,w190,w202],[w126,w129,w154,w179,w190,w201,w202],[w100,w126,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w207],[w126,w154,w159,w179,w186,w190,w202],[w47,w126,w148,w179,w186,w190,w202],[w39,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_8 : LevelN true n103_T 8 n103_d8_8 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x680140100e3c0e01,0x104e01138740201,0x414010080c0201,0x4020b008040601,0x428010f0040801,0x654100100800021f,0x40201ce0180201,0xc0801008280801,0x41801090044a01,0x40204008440209,0x4f8015b8044004,0x40221009f4028c,0x103e040207c4e27,0x7121d008403208,0x1ec03a2d0875ec01,0x2dcf87b080100933,0x568fa8c461f4f8b7,0x401401008744221,0x80080b00838020a,0x1f4027c009f00220,0x41d9410804fa01,0x2c200400e67300e,0x56e01d18101601,0x9c4e7d00a30027c,0x40087b02040f627,0x1ec09a43d840087b,0x2dcf804d29ec2004,0x1f0427c3e840f9a6,0x28028c3e884fab7,0x40203008074e01,0xc020107004020a,0x280801008400201,0x44a01018100201,0x840209008300212,0x9c4e0100e401a01,0x440204008040204,0x42a010f8042801,0x6744201008381001,0x40201008040801,0x20081f020114e21,0x984e2613844fe19,0x844221d4ea04e27,0x2c420a0589c4254,0x2ed7cbf5faf84e54,0x150202713aed80c0,0x8442272a1504e26,0x2ed7cbf5faf8a8b3,0x984221adaed80c0,0x2f8a8be2a0442254,0x3842545d9517654,0x1517c1f2a09c1c54,0x7ca81f5d9503ebe,0x844e5459884a8bb,0x2f976b35f0657ebe,0x30176215dafd7c21,0xf54030180c0603,0xc06030d80c0603,0xc06110180c0603,0xc06030180c0603,0x6ac06030480c0612,0xc14030180c0603,0x7c220a9107c0603,0x24121209048240a,0xc157c055701209,0xc06030180c1603,0x2406030180c0603,0x480603018540603,0x241209048482412,0x483e110f847481f,0x482412d60242412,0x241212090482412,0xc1003018201209,0x2036030180c11ad,0x4406080400c0603,0xc0608018200608,0x2034120180c1003,0xc1003018201203,0x48c4e030180c060a,0x488c122309c1008,0x208c46049181246,0xc06210180c8c08,0x2406030180c0612,0xc10030180c0603,0x481012cf00c0608,0x6941008048201208,0x242412138201008,0x481008090482412,0x241229048201009,0x490320914e44120f,0x241229140642228,0x241209048a42609,0x944a2512894120c,0x241228be8a2ba25,0x24122904824520b,0x2412091484c1209,0xa41e09048a43209,0x541209148941209,0x242209cf8241229,0x301209048a41209,0x944a25128241209,0x443211d30644a25,0xa45209048a45219,0xa41209148275809,0x245213048a44a09,0x301209090482409,0x944a25128241209,0x280403018084a25,0x100a02058081402,0xc040b020140403,0x81e04078080a04,0x30080c010240805,0x101c02af0101202,0x81402016b8040e,0x808020180c0411,0x241202128082403,0x28040a048081802,0x10041b0200afe0a,0x10040401010040a,0x80802020080802,0xc08030200c0803,0x942404018100604,0x484a12048a82419,0x20080c048301225,0x3406040200c0808,0x341a0d068341a0d,0x101a0e07020100e,0x6c080507038080e,0x101004020840804,0x380808020200808,0x101c11040101c08,0x101c04070101c10,0x100604018281c0a,0x1006030200c0803,0x380803020100608,0x542812058100604,0x381008070242812,0x381c04070100a0e,0x241c0e040201c14,0x202a0e070101c04,0x180e08038100603,0x140daf038140f5e,0x780e12038100e03,0x1c0c070601c0007,0x101404080180c07,0x1008040202c0c0e,0x101004040101004,0x440c04088200c08,0x101606070100606,0x3c0c0f040140c03,0x181808048180a08,0xc060303024100c,0x100604000100604,0xc03040100606,0x200c0008048321e,0x200c08040180c08,0x104221020101004,0x200808020202020,0x201c04040101004,0x6c010087b810080e,0x2dcf87b02010f604,0x57cfa8c461f4f8b7,0x101604020741008,0x10100404010080b,0x1ec2211040200808,0x10f6043d810f604,0x656e7c02020087b,0x2dc10083e1f4207c,0x24120946020107d,0x7c141102a1c181f,0x2c160b0580c121f,0x941e250287c0609,0x150e09048143e0f,0x543e1f04824181f,0x7c3fb10f8382a0e,0x2c16090fa1c2287,0x241287128943e09,0x542a37048243e87,0x9422090582c1287,0x7c1211088242225,0x2c120b048442a15,0x241609048241209,0x243e250f894120b,0x242a09128542a1f,21]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_9 : List (List Nat) := [[w50,w126,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w212],[w57,w126,w154,w179,w186,w190,w202],[w116,w126,w154,w179,w186,w190,w202],[w126,w154,w179,w199,w201,w202],[w126,w154,w179,w186,w190,w196,w202],[w9,w126,w154,w179,w186,w190,w202],[w97,w126,w154,w179,w186,w190,w202],[w126,w133,w154,w179,w186,w190,w202],[w126,w133,w154,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w208],[w126,w154,w157,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_9 : LevelN true n103_T 8 n103_d8_9 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x100603028100603,0xc080b0200c080b,0xc0603018101604,0xc0a040180c2404,0x240803018240803,0x100603070100603,0x10060408a1c080b,0x4824120180c080b,0x56c009048241212,0x2c0804018110e15,0x240812020480804,0xc22040a8101204,0xc0803018100604,0xc060b0200c1204,0x482412048482404,0x241209090482412,0x341a0d040201a09,0x1a0d068341a0d,0x1008000001a0d,0x1c08070201a00,0x202808058201205,0x201015040001014,0x7c100807020101f,0x242208070201c08,0x12090002c120b,0x200600000201000,0x50000b0000c100e,0x201000000502815,0x38100e040140000,0x381008048002800,0x38100e040240000,0x7c0c0e070202a00,0x182a07028180a07,0x542a11030382a0c,0x2416060582c0606,0x3c0c150a8140c03,0x181c00048180a15,0x7c1209030240015,0x1c16070481c2207,0x540e00038780e1f,0x2c12060381c0c07,0x221e0f044120b,0x542a1f030002a15,0x1609058240c15,0x18120b030001209,0x1800150a8542a00,0x9030182a15,0x28040c060080c09,0x300a02048082202,0xc040b1802c0403,0x81e11078080a0c,0x30180c010242205,0x6cc1c02b0ec80a02,0x82202016d0040e,0x4c6013010300411,0x300411010301802,0x25c040c060300411,0x81802c0a5d2e02,0x440411010300430,0x82e020b8081802,0x30180c06030180c,0x301830060c0180c,0x4c1813066d42613,0x44181108830220c,0x4c1817088442e0c,0x4c180cda84c1813,0x4c260c0604c2613,0x4c220c62e098b62,0x3026110985c220c,0x442e110b84c220c,0x30181306030260c,0x4c181306030180c,0x4c260c06030260c,0x4c260cdb04c260c,0x200e170604c260c,0x1c18070981c1807,0x180e0c038000e1e,0x140db7038140f61,0x4c100c0301c0e06,0x2000080f0201808,0x20220808018100c,0x202208030240c0e,0x181e0f0302206,0x2c100303000180c,0x201006058180608,0x260c098780006,0x180a08078200a06,0x181808040300c0f,0x181c08060201206,0x300c08060200c0c,0x141c0e040301806,0x201c08068381c08,0xc1010040381011,0x20060e07020160e,0x141c0e040501c0e,0x381c080a8381c08,0x20100d070381009,0x341a0d068341a0d,0x381a0d068341a0d,0x204208108381008,0x541015040501014,0x441008070201008,0x844221108844221,0x50280e040201c21,0x5028140a6d82a14,0x381c0e04020280e,0x240415070201c08,0x300411010280409,0x2c1602018240a02,0x3c04050f80c040b,0x81209028081e25,0x58f7009010303e05,0xb7202070541c02,0x81202088082202,0x2404250107c040b,0x932090107c0409,0x2c0409010542a15,0x81202128082202,0x2404150105c0411,0x2412090482c120b,0x5c4a09058241609,0x7c2e090b8977419,0x541215048942a15,0xc16030280c0603,0xc06c708b1c4e03,0x4806030580c1603,0x241209048482412,0xc0603638542b64,0xc060b0180c060b,0xc06120180c0603,0xc12030180c0a03,0x380603018240603,0xc06030580c0603,0x4824030182c060b,0x9c1209048242412,0x480603018442a15,0xc06030900c0603,0xc06090180c0609,0x4816030180c1603,0x482412dd8242412,0x241212090482412,0x5c060b0580c1209,0x484a250905c2211,0x542b65048301809,0x48060b0182c06c9,0xc12030480c2403,0x484a250902c060b,0x542a17048301809,0x4b78190b8942411,0x9424150905c1217,0x20100d0a8242a09,0x341a0d068341a0d,0xd068001a0d,0x34000d000201c08,0x240a00070201c08,0x2028080a0201608,0x381008040541000,0x381010040441008,0x241609088201c08,0x20000004824000b,0x201c08018000008,0x5428140002c0003,0x2000140005029bd,0x201c08028000008,0x20100900050000e,0x201c0804800000e,0x5c1c0e04054000e,0x140f630301c1007,0x2c0e09028182a07,0x1c00070f01c3e07,0x180e15038180e15,0x381015040400ccc,0x44100b040241806,0x202a08000203c08,0x182206040541006,0xc100b0302c1003,0x201e060a8200a06,0x540c0e040240c05,0x2c1209048181208,0x180009048001609,0x542a15000181008,0x180c08040180015,0x6048201009]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_10 : List (List Nat) := [[w54,w126,w154,w179,w201,w202],[w89,w126,w148,w154,w179,w186,w190,w202],[w38,w126,w148,w154,w179,w186,w190,w202],[w38,w126,w154,w179,w186,w190,w202],[w6,w126,w148,w154,w179,w186,w190,w202],[w6,w126,w148,w179,w186,w190,w202],[w126,w128,w148,w154,w179,w186,w190,w202],[w49,w126,w148,w154,w179,w186,w190,w202],[w49,w126,w154,w179,w186,w190,w202],[w126,w148,w154,w179,w186,w190,w198,w202],[w19,w126,w148,w154,w179,w186,w190,w202],[w126,w148,w179,w186,w190,w202,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_10 : LevelN true n103_T 8 n103_d8_10 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x4774170485c2e09,0x242e09608242613,0x3342e25de6ec2e09,0x5c2a1704ef42a09,0x24160b0485c2211,0x5999aa1128959acd,0x24160b04a842a15,0x542a17088944a11,0x2c120b0482c1211,0x3342a1566b341609,0x40a010081c0225,0x40801020041a01,0x20000850021e,0x1c380103c3c0c01,0x4020603005e801,0x43c01020040801,0x18020000800021e,0x201030040801,0x40a07038040200,0x1c0807040041007,0x200e08038200e08,0x40e060381c0c07,0x4021c0081c0ef4,0x1c10070401c0c06,0x200e08038200e08,0x2011a10381c1007,0x3d00fbfdf01c0e07,0x28100503838101c,0x201607018203807,0x3c0e050400c0e0b,0x1c12080281c1e08,0x440e0903830100c,0x702e070701c1c07,0x1c3a1c038200eee,0xe80e1c039240e1d,0x1c0f420381c3807,0x203a08d16803807,0x2074081d82093b0,0x1240e080401c103a,0x77801d1d074921d,0x7059c49038201007,0x1c1008038eb8449,0x40e01038201007,0x50020400810020d,0x400010a8042801,0x40208040042208,0x100204008041007,0x41001040041001,0x40801088200208,0x200208008200204,0x18020e040041001,0x380207008502a17,0x101c01050401c01,0x38020e008840801,0x381c08000041c01,0x100e0d0081c0e01,0x1c00070681c1a07,0x40c07038180e0d,0x200208008100204,0x382e06040041001,0x840800020840821,0x500006040100c04,0x201006000502815,0x1c0206040200c06,0x40207038040207,0x100221008041601,0x400010a0043c01,0x40201ce0180200,0x40604008042004,0x20000848021e,0x40c01020040c01,0x1c1000000180c01,0x4080b020100807,0x4022002010080e,0x101004040101001,0x100c08020180808,0x100204020101008,0x2008d0020040803,0x101004040101004,0x100801d18100208,0x9c081e020100808,0x1006080870c0c06,0xc09c40200c1005,0x104e04018101604,0x202404018200603,0x240803040140803,0x100608048100608,0x20081b0200c100e,0x4806040200c0808,0x241209048482412,0x1006040e8201167,0x20080802011a004,0x101004040101004,0x100603090100608,0xc0803018240803,0x482410020200803,0x201012090482409,0x200009040201212,0x200e08038000008,0x200008000200008,0x219000041000,0x20100904020100c,0x4100100804108c,0x100008040201008,0x1c5000780808,0x180201000201000,0x1c0206040200c06,0x40209008040e01,0x780204008100215,0x440c01040042801,0x402010081c0e01,0x78021e008100204,0x640001060000201,0x40c01020040c01,0x180e07030000001,0x340e0d038340e0d,0x1c0c070681c0007,0x180e08038380c07,0x200c08030200c08,0x382206040181006,0x844221e383b8c08,0x200c00108840021,0x381008108380c08,0x28140a850000e,0x20100e030201006,0x200006040200c0e,0xe070201c08]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_11 : List (List Nat) := [[w21,w126,w148,w154,w179,w186,w190,w202],[w126,w148,w154,w174,w179,w186,w190,w202],[w7,w126,w148,w154,w179,w186,w190,w202],[w126,w148,w154,w179,w190,w201,w202],[w23,w126,w148,w154,w179,w190,w202],[w126,w148,w154,w179,w186,w190,w202,w214],[w24,w126,w148,w154,w179,w186,w190,w202],[w124,w126,w154,w179,w186,w190,w202],[w126,w154,w178,w179,w186,w190,w202],[w121,w126,w154,w179,w186,w190,w202],[w126,w154,w176,w179,w186,w190,w202],[w6,w55,w126,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_11 : LevelN true n103_T 8 n103_d8_11 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0xc0203e401c0e1f,0x2c06080182c100b,0x208040041601,0x1008140f0782800,0x70014f8030201006,0x22c06211089d160a,0x4806031382c160b,0x24180c048484a25,0x1ec3fa43d87c2211,0x100800088844211,0x7f921f0f8542a00,0x1c0c060381c0c1f,0x41c060301c0c07,0x180221030180606,0x2c0c06018180c0b,0x780c03018180c21,0x180006000182406,0x180221030200206,0x180c213d9ec0c21,0x840c21030200c06,0x100c06000180006,0x1c1000000180c06,0x4101b040201a07,0x18020e04020100e,0x2010cf0a0201006,0x1000080a8202014,0x34100d040201a04,0x181003018181008,0x20280809020420b,0x201008040541009,0x201008040234a7b,0x100c15108504208,0x13df2000a0540c04,0x44320f007077c0f,0x908b45cd03211,0x33d9e009f87c3e19,0x542a00679203c1e,0x22c12000a8542a00,0x240009e182c000b,0x1800098338a00,0x3c3ccf000641219,0x442200678781e00,0x3211458474c19,0x782217000442e11,0x542a1508854221e,0x7243e1f0c8002200,0x54008b0f0791600,0x10080440015,0x559e000006401ca,0x4428110a0019e15,0xa14128440a00,0x4428110a0442825,0x500019080442214,0x6fc0a507d0000014,0x5c22110b81401c2,0x7c3e000822d1610,0x5028000a0500000,0x2c000b458480014,0x1800048002410,0x40221100024000c,0x44001008a2c2210,0x502814088500011,0x1f0f8002200,0x2814,0x8000201000,0x2000080401c1007,0x1000040001000,0x201008040200008,0x201008040204211,0x200800040041001,0xe50002804,0x181006000001008,0x180e06040200c06,0x540c06060040c07,0x41201030300c06,0x540206030541006,0x182a060a8180806,0x1c0c06030200c14,0x180c070381c0c07,0x780c090302c0c0e,0x181800030182806,0x2311806030540006,0x180000030180c15,0x81c0e010180006,0x14041101034040a,0x8160d06808060d,0x3c1a0d010141a03,0x341a02048340a02,0x38040d06834040c,0x340402028081c0e,0x81a02068082202,0x34040d01034040d,0x81c0e070081a02,0x440414010840427,0x81a02088082a02,0x54421110850040e,0x341c0e068843e21,0x342a170a0642214,0x341c0e068341c0e,0xc0603068441a27,0xc0603018840605,0x481a12018840603,0x381a0d04834120d,0xc42030180c1a0e,0xc42030180c060b,0x242412090480603,0x381c21108241209,0xc06030180c4221,0xc0a030180c2403,0x240603018240603,0xc06030700c0603,0x4806030180c060b,0xc0603018240603,0x4824030180c1c03,0x381c12090482409,0x381c09070381212,0x281a05068701a0e,0x341a0d018341a0d,0x341a050680c1a0b,0x34120d028341e0d,0x341a0d068301a0d,0x340a0d070381c0e,0x341a0d068341b00,0x341a0d068841a0d,0x381a0d068341a0d,0x8443a7068381c0e,0xf02a141e0f0283c,0x501a0e070342a47,0x8796210a885a221,0x731a414068381c0d,0x341c0e068579a14,0x9c1a04068381c0d,0x8408050200c0604,0x4806040200c0603,0x34120d04834240d,0x100604068381c0d,0xc080302084080b,0x102404020840804,0x840809020240812,0xc060410884080e,0x100603090100603,0xc06090200c0605,0xc1c040180c1204,0x1006040182c0803,0x3808030200c0803,0x481212090100603,0x24240e070482412,0x71c2e0e040241c0e,0x381c080701c0e08,0x38100e040841c08,0x381c08000201c08,0x182e07030340e06,0x500c17108184221,0x180006000182806,0x340e0d038341c17,0x1c1a070001c1a07,0x8442210301c0e06,0x200c00108840021,0x5028150a0000c08,0x200c06040200c00,0xc08]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_12 : List (List Nat) := [[w6,w21,w126,w154,w179,w186,w190,w202],[w6,w126,w154,w179,w190,w201,w202],[w6,w23,w126,w154,w179,w190,w202],[w94,w126,w154,w179,w186,w190,w202],[w94,w154,w179,w186,w190,w202],[w126,w132,w154,w179,w186,w190,w202],[w126,w132,w154,w186,w190,w202],[w126,w154,w173,w179,w201,w202],[w112,w126,w154,w179,w186,w190,w202],[w126,w144,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w204],[w126,w154,w179,w186,w190,w191,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_12 : LevelN true n103_T 8 n103_d8_12 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x4160b1080c0601,0x284203018841c0b,0xc06ae0f8879621,0x9424030582d5c0b,0x8412210a8242421,0x2003ce068343e21,0x442214108540208,0x841008108100814,0x4442211087c8844,0x2b95c21020102a21,0x547c150af3c2a1f,0x5798360a8f81e36,0xf8166d048f83215,0x542a091f024da0b,0x242a150a8f82615,0x547c0f0a8547c19,0xd832150a8f9a615,0x546c6d1b4d46c11,0x34da636a08546c15,0xf87c36698d82236,0x542a11369b43236,0x4422110a8542a17,0x442a151f0542a11,0x1b79e15368542a15,0xf87c6d36844da8d,0xf87c150a050286d,0xf87cd30a8547c3e,0xfc2814028fc2a15,0x1480141f8142814,0x402814e69000a3f,0x2c8163f05ac8243f,0x507e150a0247e12,0x10028140a0fc1214,0x5028140a0502840,0x502a140a05164b2,0x10022400b8507e3f,0x548015202c8807f,0x2c8fe401f8fc8040,0x502a150a85422b2,0x5428110a0507e14,0x2c87e3f592c82ab2,0x4422020a0fc7e14,0x81c02088081402,0x2c4c0b0100c4e05,0x441e020287c0602,0x30040908814040f,0x8380704808181f,0x5c0441010380e0e,0x982e02088082202,0x9c04b4132d00427,0x82211088083e1f,0x7c3e1f01044221f,0x1c8202a301c2202,0x9805a8139040515,0x440411010442e02,0x81a02038082202,0x7c4c11130444c1f,0x442207068340e26,0x341a070885c2219,0x442e07068340e07,0x7c4eb45a09c2e11,0x443e1f0887c2211,0x47522784c5483d0,0x4422110885c2227,0x5c2217088442211,0x7c221f088443e11,0x4568275a09c221f,0x443e110b8443211,0xc3e110f844221f,0xc07d1018140603,0xc0603130444c27,0x48240301acc06b3,0x5a01209048242412,0x440603018984221,0xc06030580c0603,0xc06030900c0603,0xc06090180c0605,0xc1c030180c1203,0x44060301acc0603,0x4824120180c3603,0x844e09048241212,0xc24030180c2221,0x240603018480603,0xc06030480c0603,0x4824b30180c06b3,0x482412090482409,0x2880609048241212,0x482e110885c07d2,0x24180c048484a25,0xc22035160d4569,0x24061201848061b,0x4b36035980c1203,0x24180c048484a25,0x644a120885c2217,0x942425090242e12,0x445019060241809,0xa42613140645228,0x9426131482c1629,0xa02a15b504c5025,0xa582290884c2229,0x444a25088a4160b,0x4c2629088542a19,0xa426151484c2625,0xa41629058a42a19,0x542a130982c520b,0x2c16030180c4a13,0xfa60b0582c220b,0xc160b0282c1603,0x3c160509064060b,0x2c120902848160b,0x2c16050482c160b,0x2ba80b0702c1c0b,0xc060a050281525,0x48060a0182c160b,0x2c1212090944a12,0x2ad60a0482c160b,0x2c17aa01828140a,0x24242512848060b,0x7f9c1fe4024160b,0xc12030900c2403,0x2c240b0182c0609,0x2c120b097541613,0x241609128484a12,0x7c16050582c020b,0xc0211438040a01,0x484a250900c0804,0x6110f6c0482c1609,0x1006010180c0287,0x1402030202c020b,0x40a12058041e0b,0x24120b0082c1609,0x2c1c010702c1601,0xc08010200c021f,0x2c1601090044a01,0x440211008241601,0xc08030200c0803,0x104e03058100604,0x48120b0902c1612,0x2c120b048942425,0x341a0306820100d,0x341a0d068341a03,0x381c08040381a0d,0x141c0e04038100d,0x48100b058235603,0x201608048202808,0x23ac08040201008,0x48061104038100e,0xc12030480c2403,0xc060e018201003,0x48160e018201c08,0x241612eb82c280b,0x381c08040481c0b,0x381c08070200a0e,0x2c1c08070201c14,0x381c0807020120e,0x7c0f260180c100b,0x1c24070581c0607,0x180e0b038000e1e,0x140dd8038140e0b,0x2c16030301c0e06,0x2c00120f0782403,0x2c220b05818000b,0x1842210302c0dd9,0xc12000900c2403,0xc160e0580c0c00,0xc0c0b030641603,0xc150180c160b,0x140c0005848160b,0x181606028481e0b,0x240c06090484212,0x181606070001600,0xc0c0b030001600,3]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_13 : List (List Nat) := [[w7,w21,w126,w154,w186,w190,w202],[w21,w126,w154,w179,w201,w202],[w28,w126,w154,w179,w186,w190,w202],[w31,w126,w154,w179,w186,w190,w202],[w7,w126,w154,w174,w186,w190,w202],[w126,w154,w174,w179,w190,w201,w202],[w120,w126,w154,w179,w186,w190,w202],[w126,w151,w154,w179,w186,w190,w202],[w7,w126,w154,w179,w187,w190,w202],[w7,w126,w154,w179,w190,w201,w202],[w126,w154,w179,w201,w202,w214],[w8,w126,w154,w179,w201,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_13 : LevelN true n103_T 8 n103_d8_13 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0xc06190180c0603,0xc060a0180c0603,0x9c06030180c0603,0xc06030180c0603,0x2406030180c0603,0xc06030182c0603,0xc4e030180c0603,0xc06030180c2403,0xc06030180c0609,0x4888d42209c2a03,0x1101244049102444,0x482412222b95c44,0x2b82a09048241212,0x7681212090482aae,0x2b95c12090482412,0x4c5209572b81212,0x5c1629ea82c520b,0xa426131482c2629,0x2c5213058a41613,0x7c51270584c53d7,0x208520b0982c5228,0x5b42628128942613,0x2c17ac148a30a28,0x7243e251287c5213,0xa416131487f9e1f,0x7685213058a4260b,0x9426131284c260b,0x440e211080c0607,0x1c0603ed81c4221,0x1424030382c4205,0x240a07108841e07,0x240e21108300e09,0x1c1c070701c1607,0x280e0a03ca01421,0x4806071081c0603,0x1c18070481c4a07,0xc42070381c4207,0x484a250900c4221,0x341a07048301809,0x240612018480607,0x480e030681c1203,0x340e095804bb825,0x40e0d0681c0e0d,0x9c4205008144221,0x2c08030080c0601,0x840a01018101601,0x24020509084020f,0x41209108041821,0x84420e00838420b,0x1008030089cfc01,0x301212128942403,0x4422110884120c,0x940203020040803,0x41201060042401,0x100621108044221,0xc08030200c0803,0x9424041080c4204,0x484212049fc25dd,0x1c1021048841221,0xc1008040200607,0x200603040280603,0x200008018200603,0x180e08038341c03,0x1c1a07068180e07,0x1c0e06038340e00,0x1842030400c0c06,0x241000040481012,0xc0c06040200c08,0x2400060180c0c12,0x1c03030000606,0x200c00090481212,0x4a40c08040180c08,0x3c1209000a05c28,0x24122904803b809,0x1809048240029,0x4a250f0784a25,0x44120900000da6d,0x24122904803ba09,0x240009060240029,0x1b4da00128783c25,0x1200048245200,0x2400090004c1209,0x1e09048003209,0x1609000941209,0x245200148a41229,0x245215048241229,0x12090481200,0x1b44a0000024006d,0x340603018004a6d,0x341a11068341b2b,0xc160d028340603,0x3c1a0d068141a03,0x341a0d048340a0d,0x381c0d068341a0c,0x341a0d028341c0e,0x341a03018344e0d,0x341a0d068340603,0x381a0d068341a09,0x875a03068381c0e,0x484a250900c1421,0x381c0d048301809,0x24061201848060d,0x481a030700c1203,0x381a094904bbc25,0x41a0e070341a0e,0x14022704014112b,0x100803008201001,0x34120d128342403,0x41a08040341a0c,0x41604018040603,0x3c10050080c080b,0x201201028201e01,0x40020904030020c,0x42208070041c08,0x200203020040803,0x41001040041001,0x100608070041c08,0x9c06100200c0803,0x942404040100604,0x2010120484025df,0xc1015040201214,0x201a03018201a03,0x9c1003040441003,0x4c24030180c0603,0xc06080480c0608,0x20100d0700c1009,0x341a030180c060d,0x381a0d068341a0d,0xc1003018381008,0x241012040481021,0x201008040201208,0xc0603018480603,0xc06030180c1203,0x48240e0180c0608,0x20100e090482409,0x24520e040201c0e,0xa7bc36048a41e36,0x77c1209148441209,0x641229148241229,0x242609148a41209,0x4c1e09048245209,0xfbc025048241229,0xa46c2e1b4b01609,0x246c09048a41236,0xd84a36128946c0c,0x2452361f0f86c25,0x3012091484c1209,0x944a25128241209,0x2452290a8f87c15,0xa413da048a45209,0x245209048a44a09,0x48241504824123e,0x247c3e1f0f81212,0x4b42a151f0f84a15,0xd8da36060d83e36,0xd82636060d82613,0xf87de11b0d87c3e,0x7c186d368306c13,0x7c7c3ee507c180c,0x302e1f1f04c7c1f,0x1b47c3e369b4186d,0x4cda131f0f8266d,0x4c180c098f87c13,0x4c323e0604c7c3e,0xfbc4361f0d8323e,0x647c110b8f82e11,0x35c3225f18247c09,0xd822360c84c263e,0xd9aed71b02c6c09,0xd87c3e1b35c6c25,0x944a110482c1609,0x2c12111f0f83211,0x35c163e1f0241609,0x256b8f87cd7]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8_14 : List (List Nat) := [[w16,w126,w154,w179,w186,w190,w202],[w22,w126,w154,w179,w186,w190,w202],[w22,w126,w154,w186,w190,w202],[w126,w154,w179,w186,w189,w202,w214],[w125,w126,w154,w179,w186,w190,w202],[w126,w153,w154,w179,w186,w190,w202],[w119,w126,w154,w179,w186,w190,w202],[w126,w154,w175,w179,w186,w190,w202],[w8,w24,w126,w154,w179,w186,w202],[w111,w126,w154,w179,w186,w190,w202],[w126,w143,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l8_14 : LevelN true n103_T 8 n103_d8_14 :=
  levelStep_fast (nl := 268) (nx := n103_x7) (hintWords 512 7 [0x440e190c8241207,0x1c06090c81c2211,0x1558030382c160b,0x340a07078941e07,0x240e0c560140e0e,0x1c1c070701c1807,0x640e11038643213,0x940eac0382c0e09,0x240eac038241207,0x2512070381e9c07,0x444a2508824160b,0x341a07048442209,0x24120b0482c1207,0x240e0d0681c1209,0x340e090c8943225,0xc0e0d0681c0e0d,0x2c0603018140603,0xc06030580c0603,0xc06030180c060b,0xc06050180c0612,0xc12030180c1203,0x2c0603018380603,0xc0603450451427,0x4824030182c060b,0x5b81209048242412,0x2c060301a284221,0x4824120180c1603,0x844e09048241212,0xc24030180c2221,0x240603018480603,0xc06030480c0603,0x48240b0180c060b,0x482412090482409,0x2c0609048241212,0xc16030580c1603,0x240609018480612,0x4422190580c1603,0x301212128942419,0x49b0150adbc120c,0x24180c048484a25,0x644a12088542a19,0x942415090243212,0x200e0d0a8242a09,0x1c1a070681c1a07,0x180c07038180e0d,0x200e0d000180e07,0x50100b040240e0e,0x182a08030202808,0x201008030201006,0x240c0b0482c1208,0x201006030541221,0x500c00040200006,0x500c140a2382a14,0x201000030201006,0x382a00070540c00,0x381c0e0703811e4,0x342200068365c00,0x2c000d0680c000d,0x1a0d02800060d,0x340009000141a0f,0x1a00028001800,0x341a0500038000e,0x841a0d068341a0d,0x341a0d068501a0d,0xc068341a00,0x841800070381c0e,0x281f0f8501821,0x1c0e00000180c,0x304200108304214,0x300000070380000,0x4c00130a7842613,0x1a00000381c00,0x14112e008340000,0x201001028043e08,0x34280d020101801,0xc068001a11,0x41c0e008001008,0xc080b0082c0803,0x201e01078200a01,0x30020c040240205,0x41c08080041208,0x4080c00844100e,0x41001040041804,0x200208060041808,0x30081404038020e,0x100004060100004,0x7c281f060000808,0x200000040200000,0x641a0e070380008,0x341a0d088341a0d,0xc1a0b068341a03,0x341e0d068340a0d,0x301a05068241a05,0x381c0e068341a0d,0x341a0d068141a0e,0x341a0d068341a0d,0x341a0d068241a0d,0x241a0e070381c0d,0x504a250a024160b,0x381c0d048442209,0x24120b0482c120d,0x241a0e070341209,0x243214f1065ac25,0x341a0d070381a19,0x441a27068341c0e,0x2c06050180c060d,0xc060d0180c0603,0x34120d090342403,0xc1a0e070341a09,0xc060b0182c0603,0x48060b0180c0603,0x241209048482412,0xc0603108381c21,0xc06030900c0603,0xc06090180c0605,0xc1c030180c1203,0xc06030182c0603,0xc12030180c0603,0x4824030180c1c03,0x4824120978c1212,0x381c09090381c12,0x3811e40a8380009,0x201008068380e07,0x38100e040381008,0x381c0807038100e,0x181006038180e06,0x500c090302c0c15,0x3812060a0500c14,0x340e0d038200e0d,0x1c0c070681c1a07,0x50100b040240c07,0x181008030202808,0x201006058241609,0x540e06040200c06,0x542a11038542a0c,0x54160701857ca07,0x3c0e050a80c0e0b,0x1c12150281c2a15,0x240e05038381a15,0x1c42a070701c1c07,0x1c18710387c0f30,0x1c2607060300ed9,0x1c2a150a81c2a0c,0x302a070381c2a07,0x303e1f06031b2d9,0x341a070a8542a15,0x542a0c060301807,0x540e0d0681c2a15,0x340e150a8542a15,0x40e0d0681c0e0d,0x14021f0a8142a15,0x10080c008442201,0x542a0c08844180c,0x42a150a8542a15,0x41604018041815,0x3c2a050080c080b,0x541201028542a01,0x2402090a8380215,0x42a15070041c15,0x300211008100204,0x42a15008542a01,0x1018150a8042a15,0x54081502054080c,0x542a150a8102a04,0x542a150a8542a15,0x542a15]) n103_cfg n103_l7 n103_len7 rfl (by decide +kernel)
def n103_d8 : List (List Nat) := (((n103_d8_0 ++ (n103_d8_1 ++ n103_d8_2)) ++ ((n103_d8_3 ++ n103_d8_4) ++ (n103_d8_5 ++ n103_d8_6))) ++ (((n103_d8_7 ++ n103_d8_8) ++ (n103_d8_9 ++ n103_d8_10)) ++ ((n103_d8_11 ++ n103_d8_12) ++ (n103_d8_13 ++ n103_d8_14))))
theorem n103_l8 : LevelN true n103_T 8 n103_d8 := (LevelN_append (LevelN_append (LevelN_append n103_l8_0 (LevelN_append n103_l8_1 n103_l8_2)) (LevelN_append (LevelN_append n103_l8_3 n103_l8_4) (LevelN_append n103_l8_5 n103_l8_6))) (LevelN_append (LevelN_append (LevelN_append n103_l8_7 n103_l8_8) (LevelN_append n103_l8_9 n103_l8_10)) (LevelN_append (LevelN_append n103_l8_11 n103_l8_12) (LevelN_append n103_l8_13 n103_l8_14))))
def n103_x8 := toC16 n103_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len8 : 179 = n103_d8.length := by decide +kernel
def n103_d9_0 : List (List Nat) := [[w93,w126,w154,w179,w186,w190,w202],[w37,w126,w154,w179,w186,w190,w202],[w104,w126,w154,w179,w186,w190,w202],[w110,w126,w154,w179,w186,w190,w202],[w15,w126,w154,w179,w186,w190,w202],[w118,w126,w154,w179,w186,w190,w202],[w4,w126,w154,w179,w186,w190,w202],[w126,w129,w154,w179,w186,w190,w202],[w47,w126,w154,w179,w186,w190,w202],[w126,w142,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w199,w202],[w20,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_0 : LevelN true n103_T 9 n103_d9_0 :=
  levelStep_fast (nl := 179) (nx := n103_x8) (hintWords 512 7 [0x370140a0505c2e17,0x37dbc0a0502814dd,0xa8302f0c0bc262a,0x4dc213700643213,0x399cae471b883219,0x5c2e0a053a5d0e7,0x28140a050281417,0x58141905058142a,0x29d4160b0282c0a,0xa9da1705029d8eb,0x5c32170c8a82e17,0xa8142a0bbbc2eee,0x29e20a78028320a,0x3d054f3178a814f2,0x3d4322f150bc5419,0x2814160b85dec19,0x28140a0506c220a,0x44301109845ee27,0x4c22170884c2218,0x5c2e110c8442611,0x5c2ef90b85c22f8,0x28141705028140a,0x4414110507c140a,0x282c0a0b0283e0a,0x442e1105029f427,0x442211088442211,0x44141f0885c2217,0x284e0a0f828220a,0x5c2219088441427,0x7c22110f8443e11,0x374060a050283e11,0xc140a0d80c140a,0xc14120980c140a,0x281219018282418,0x29f603050242603,0x28140a053f0060a,0x28140a05028140a,0x242425128481403,0x28140a05024180c,0x48060a05029fa03,0x24180c048484a25,0xc240313bfc4efe,0x280609018240612,0x682500128481403,0x301225090942409,0x6412130984c1809,0x2432110b8242e11,0x28121a050641219,0x942609814043209,0x644a18048883019,0x64120a050243413,0x6608150c8260615,0x24160b04828220a,0x28260a128942613,0x5814090984c260a,0x24160b048282a15,0x442209088944a11,0x2c12110a8543209,0x241209048241609,0x650c250482c120b,0x542619048644b05,0x5412150c8244a15,0x7c260c0c84c2706,0x4c19070f84c1817,0x30260c05030140c,0x4c18130604c1813,0x420261306028140c,0x7c14168484c260c,0x28180c05028180a,0x28140c0984c1813,0x30141605058260a,0x303e1f06030140a,0x42c3f0a0f830181f,0x30180c06030181f,0x30140c05030180c,0x30260c8604c260c,0x43426130604c1813,0x5a1c0d09830260c,0x342f100b835c70f,0x28140a06bee2511,0x24c300d09a4a260d,0x4c1a198a04c1a18,0x28140d0c8342715,0x281a0a068581a16,0x342c0d0b035240d,0x4381a16050341a16,0x24a2e0a05458140d,0x46e35198c2492693,0x24814928e8341b1c,0x36400a8f82a3c0a,0x489252149a48140d,0x364693068352493,0x39c1c1687036480d,0x3a4f260b8382f25,0x4a0420a0702842fc,0x50300e0c050260e,0x4c1c130a8641c13,0x3a82c0a050383215,0x841a0a0b0342c0d,0x342a0d0b034280d,0x34140e870341a16,0x52542110ca42c0a,0x56592b0a85162b1,0x2c04214970381d2d,0x384221978842a21,0x4c4293058850420e,0x382a14070382815,0x4c8140a6e80c2a0e,0x9c14ec758280733,0x68140a7e80c14fa,0x301212128942403,0x28152905458120c,0x4c061b0d80c140a,0xc26120c00c3012,0x6412130184c1219,0x4e26e039b4d66803,0xc140a050681539,0x30121212894241b,0x9e78279dce8120c,0x68240309068073d,0xc133e018681203,0x94240a9f80c340a,0x484a12048682540,0x6c060c048301225,0x2a821b0500c140a,0x4c061a0d80c140a,0xc26120d80c3012,0x6412130184c121b,0x6c3603a106c3603,0x282e11053b42f43,0x944a12018281403,0x2a2e09060301212,0x28140a0d80c152a,0x24242512848141b,0x5c23440b824180c,0xc24030900c2e11,0x28060a018240609,0x48121a090644a12,0x30120c048942425,0x268a1f0507c3209,0x2c121908844320a,0x243e251287c120b,0xdc2a158c0243e1f,0x2812190484c2611,0x942609a30241409,0x644a18048883019,0x6412170b8243413,0x2690150c8268e15,0x444a2508824160b,0x5c12130884c2e11,0x241609088542a19,0x2c120904824120b,0x644a19128241609,0x5412250a8543e09,0x302e110885c2a09,0x302211060302613,0x329213088301811,0x25e320a0984c180a,0x301813088312f2b,0x302617088302211,0x5c26170884c2213,0x30180c060442e11,0x30260c06030180c,0x4c180a0604c180a,0x528261306030260c,0x30260c09830260c,0x4418130604c1813,0x30221309830220c,0x4c260ca584c1811,0x2822130604c194c,0x6426110c844140c,0x30140c05030260c,0x4c18130604c1813,0x4c181309830260c,0x643211098303211,0x302613060642211,0x30181106044220c,0x441839960e63411,0x441811088301813,0x6426170884c1813,0x30180c060443211,0x30260c06030180c,0x30260c098301813,0x44181108830220c,12]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9_1 : List (List Nat) := [[w54,w126,w154,w179,w186,w190,w202],[w126,w148,w154,w179,w186,w190,w202],[w126,w154,w179,w186,w190,w202,w213],[w6,w126,w154,w179,w186,w190,w202],[w55,w126,w154,w179,w186,w190,w202],[w126,w154,w173,w179,w186,w190,w202],[w21,w126,w154,w179,w186,w190,w202],[w126,w154,w174,w179,w186,w190,w202],[w7,w126,w154,w179,w186,w190,w202],[w126,w154,w179,w190,w201,w202],[w23,w126,w154,w179,w190,w202],[w126,w154,w179,w186,w189,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_1 : LevelN true n103_T 9 n103_d9_1 :=
  levelStep_fast (nl := 179) (nx := n103_x8) (hintWords 512 7 [0x5c14090505c2e09,0x2436090984c234d,0x5c120a048681417,0x602e25098269f4e,0x682617128601222,0x5402a17048642e09,0x442217a88542e09,0x943e090582c1217,0x46c121f0f8243e25,0x24160b04a642a15,0x442e09088944a11,0x542a170985c2213,0x24120b0482c1211,0x241609058241209,0x242e25a90642e25,0x5412250a8543e17,0x550141c71d4c2a09,0x702e17770283955,0x33c38100e04020fe,0x723819850703210,0x4d2b0dbabd58392d,0x42b559050401410,0x4c2018678619e13,0x64275c09d6c3219,0x42773a0b85c2e19,0x402e17085102e10,0x5742e170b8642e19,0x4020100b85eaf56,0x42be10af0403210,0x5882161678402160,0x58c32cf0833c2019,0x9c1a110685ec819,0x34220d0a034420d,0x381c0d0687c1a15,0x5c1c0a075941a0d,0x5022211089c140d,0x5422110a8502211,0x5c2217075742e17,0x8422210a05c2e11,0x381c211087c4215,0x6c1c0a075984221,0x5c2819088501421,0x4c2814070382815,0x54301409838300e,0x4c1c190a8541c0e,0x5db60e098542e0e,0x34140e05035ce0e,0x866e0e6d55ead67,0x4c1d68108281c0a,0x3826140c0383014,0x642a130704c2a19,0x342e0d7785c2e0e,0x34c1a14068841aff,0x381a0d858342a0d,0x502e2110cf01a0e,0x5432170a8502e17,0x5a42e170b83aaf56,0x5a84215109fc4214,0x34c2821070384221,0x381c140adb0296b,0x5c2215070382a14,0x5c14110b0282e17,0x442e1708dbada17,0x28221a0505c4e1b,0x442611b85bc2e27,0x5c2213088602218,0x5c3211098442611,0x9c2e110885db417,0x7c22110f89d66b3,0x4b8831d0887c3e11,0x5c222708cf44e41,0x442211088442211,0x5c2e170885c2e11,0x7c221f088443f69,0x4566275989c221f,0x443e110b8443211,0x643e110f844221f,0x28141901828220a,0x2c16030500c2613,0x301212128942403,0xc14150ac78120c,0x6c06130884c2219,0x944a120182c1603,0x543209060301212,0x4c06130980c2215,0x4826031104c2612,0xc140a048682613,0x4c2a190184c2a19,0x4c14090900c2403,0xc1603050242603,0x4ae21309894240b,0x9424150904c1213,0x2c26030a8242a09,0x4c077205828060a,0xee60b0980c2e0b,0xc26120980c2613,0xc140a0484c2413,0x5d4161301dd01613,0x4c16030507c14f0,0x484a2509200060b,0x4bc151f048301809,0xc260b05cf8060a,0x301809090944a12,0x48061fb507ebc09,0x2414090980c2403,0x5d806130580c260a,0x4aee1309894240b,0x9424250904c1213,0x9c14f1060241809,0x5e0420a10bec060a,0x4806211080c1403,0x24180c048484a25,0x866803050844320,0x84061b01de44217,0x242425128480621,0x9c4221af824180c,0x6024130186af403,0x243203098483003,0x2842190484c0613,0x24061201848060a,0x5e8061a050841203,0x68257b128481421,0x841225090842409,0xc140d7e00c1809,0x5c4f3701df01a0a,0x6af403be89c3603,0xc4418bf0482603,0x64061a098682418,0x3832090980c2609,0xc1a2706bc8140a,0x344a0d0900c420d,0x381c0d068301a09,0xc342110cfc060d,0x301809090944a12,0x4806270703ac009,0x68120309068061a,0x281d7a01826ec03,0x4afe25090681421,0x24280e07048121a,0x1b83219798541c0e,0x4e0a193704c2700,0x4c2622110661813,0x500dd3037484446e,0x4e94130c8642613,0x58432130988aa419,0x4c277109866d619,0x5ec26130984c2777,0x64341a0984efe13,0x884413c08670013,0x4c3413098884413,0x4c261a09868261a,0x6826220d04c2613,0x68e0170bbd03413,0x6426130c8682613,0x4c261a384c4e122,0x5ec4170984c321a,0x6826130984c2f6c,0x4c32130c84c3413,0x2c16090c8442219,0x641213128942609,0x241409c10641419,0x5646098684c2619,0x44120b058251215,0x5c2219048444a25,0x4422090b8243211,0x2c12110a8543209,0x6414090c8241609,0x2813840ce0c121a,0x241609048241209,0x8832181284c120b,0x2430090d0642625,0x4c26090c8943225,0x6432091284c2a15,0x270a130a84c2615,0x4c2a19]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9_2 : List (List Nat) := [[w126,w154,w179,w186,w190,w202,w214],[w8,w126,w154,w179,w186,w190,w202],[w24,w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l9_2 : LevelN true n103_T 9 n103_d9_2 :=
  levelStep_fast (nl := 179) (nx := n103_x8) (hintWords 512 7 [0x841a0c0687c1af5,0x342a0d09834280d,0x341a0e070341a0c,0x281a13070281d86,0x7c3e1406084420c,0x3ac615060302a14,0x38260ec387c3e0e,0x8418210a05c3e13,0x381c21108304215,0x4c1c0a0704c4221,0x6002613060501421,0x381c14098542614,0x4c1c130704c2814,0x4c1d85098542614,0x641c13098542615,0x281c0a068641c13,0x382e110c83b100d,0x281219070642217,0x50260ec4824140e,0x642818070883019,0x4c1c190c8243413,0x34120d088343213,0x241a25068501a0b,0x341c0e06834260d,0x944a140482c1609,0x383209088441214,0x24160905824220e,0x2c1c0e048241209,0x6429810cb5c4a09,0x4c1c0e098503209,0x4c2a13070641214,0x28180a0a84c198a,0x302e15098331615,0x282a13066302a13,0x54260c09854140c,0x4c2a130a84c1813,0x7c3ef60c84c2a13,0x4c180c0984c1871,0x4c180c830541813,0x7c18710a8564815,0x54181f0f8301813,0x7c2a15b2054180c,0x30181506030180c,0x302a130a8541815,0x542a0c0a84c1813,0x4c2a130a84c2a13,0x18a]) n103_cfg n103_l8 n103_len8 rfl (by decide +kernel)
def n103_d9 : List (List Nat) := (n103_d9_0 ++ (n103_d9_1 ++ n103_d9_2))
theorem n103_l9 : LevelN true n103_T 9 n103_d9 := (LevelN_append n103_l9_0 (LevelN_append n103_l9_1 n103_l9_2))
def n103_x9 := toC16 n103_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len9 : 27 = n103_d9.length := by decide +kernel
def n103_d10_0 : List (List Nat) := [[w126,w154,w179,w186,w190,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l10_0 : LevelN true n103_T 10 n103_d10_0 :=
  levelStep_fast (nl := 27) (nx := n103_x9) (hintWords 256 8 [0x161a1adc16db16da,0x16de16dd1a22161a,0xe21a1ae116e016df,0xe6e5e4e31a22221a,0x1a1a1a1aeae9e8e7,0x1aee1aed1aec1aeb,0x221a22f01aef221a,0xf4f3f2f1221a]) n103_cfg n103_l9 n103_len9 rfl (by decide +kernel)
def n103_d10 : List (List Nat) := n103_d10_0
theorem n103_l10 : LevelN true n103_T 10 n103_d10 := n103_l10_0
def n103_x10 := toC16 n103_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len10 : 1 = n103_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 11 :=
  lowSearch n103_B n103_l10 (by decide +kernel)


def raw : Nat := 9838263190508877119
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [11, 6]⟩, ⟨.not, [15]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n103_T) (V := 13) (p0 := 0) (p1 := 9) (p2 := 13) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n103_B n103_L h hlt

end PEqualNP.Outside.V_meta_127858__k13

theorem PEqualNP.Outside.V_meta_127858__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263190508877119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263190508877119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127858__k13.upper, PEqualNP.Outside.V_meta_127858__k13.lower⟩
