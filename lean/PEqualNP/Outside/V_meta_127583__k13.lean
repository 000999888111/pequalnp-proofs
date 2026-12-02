import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127583__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18374966859414961920
def w6 : Nat := 10127624197330734220
def w7 : Nat := 4919131752989213764
def w8 : Nat := 11574427654092267680
def w9 : Nat := 13889313184910721216
def w10 : Nat := 3472328296227680304
def w11 : Nat := 5787213827046133840
def w12 : Nat := 4539697694678990592
def w13 : Nat := 18229723555195321596
def w14 : Nat := 9982943851654580874
def w15 : Nat := 768438411859724970
def w16 : Nat := 18226345803934399728
def w17 : Nat := 922126094231669964
def w18 : Nat := 12288259087233755784
def w19 : Nat := 14754017507706719424
def w20 : Nat := 1084258154755919628
def w21 : Nat := 868082074056920076
def w22 : Nat := 14699973487531969536
def w23 : Nat := 18432388630850633676
def w24 : Nat := 57421771435671756
def w25 : Nat := 1080880403494997760
def w26 : Nat := 6124988953138320640
def w27 : Nat := 17216961135462248174
def w28 : Nat := 18384537154654240546
def w29 : Nat := 13474975696904305408
def w30 : Nat := 14766965554206919918
def w31 : Nat := 12259548201515919906
def w32 : Nat := 12249977906276641280
def w33 : Nat := 18422818335611355050
def w34 : Nat := 47851476196393130
def w35 : Nat := 3674993371882992384
def w36 : Nat := 18085043209519168250
def w37 : Nat := 18442521884633399280
def w38 : Nat := 18446462603027742720
def w39 : Nat := 3689292520605548544
def w40 : Nat := 6148820867675914240
def w41 : Nat := 6144129543616877892
def w42 : Nat := 13527593556008217258
def w43 : Nat := 9838301035402668714
def w44 : Nat := 14757170082422194176
def w45 : Nat := 1012762419733073422
def w46 : Nat := 18377781652132396810
def w47 : Nat := 723401728380766730
def w48 : Nat := 15348501729628968192
def w49 : Nat := 10304393179985645312
def w50 : Nat := 8102099357864587376
def w51 : Nat := 16927600444109941482
def w52 : Nat := 13763210471169638144
def w53 : Nat := 12731870419501494448
def w54 : Nat := 18397485201154441040
def w55 : Nat := 12610271374108307200
def w56 : Nat := 17294086455919964160
def w57 : Nat := 3038287259199220266
def w58 : Nat := 5832250510525092080
def w59 : Nat := 11596945995831746800
def w60 : Nat := 3526372316402430192
def w61 : Nat := 9259542123273814144
def w62 : Nat := 8574984534393648896
def w63 : Nat := 4629771061636907072
def w64 : Nat := 4899991162510656512
def w65 : Nat := 5497853135693827148
def w66 : Nat := 6845575888801652480
def w67 : Nat := 5764695485306654720
def w68 : Nat := 4957412933946328268
def w69 : Nat := 9857404096456984780
def w70 : Nat := 13835269164735971328
def w71 : Nat := 17197820544983690922
def w72 : Nat := 18062524867779689130
def w73 : Nat := 4611404544524353536
def w74 : Nat := 12605204747216924398
def w75 : Nat := 12605200057112636074
def w76 : Nat := 12316969972951591662
def w77 : Nat := 18429010879589711808
def w78 : Nat := 18428729679490842624
def w79 : Nat := 17524350579108937728
def w80 : Nat := 18374686483949813760
def w81 : Nat := 14703126886881165312
def w82 : Nat := 14703351238792891404
def w83 : Nat := 18446673709260324864
def w84 : Nat := 922337200464252108
def w85 : Nat := 922112023918804992
def w86 : Nat := 4593741714853740480
def w87 : Nat := 4557361348983324672
def w88 : Nat := 71776119077928960
def w89 : Nat := 18392419407486713856
def w90 : Nat := 13906834177581318144
def w91 : Nat := 18389041707765399552
def w92 : Nat := 13892690936171643084
def w93 : Nat := 54044020174749888
def w94 : Nat := 13835058058503389184
def w95 : Nat := 13889101254044418048
def w96 : Nat := 67555025218437360
def w97 : Nat := 17307597460963651632
def w98 : Nat := 3688504376926679856
def w99 : Nat := 14973571339666640844
def w100 : Nat := 18445899635894321148
def w101 : Nat := 216176080698999552
def w102 : Nat := 17577817561837401072
def w103 : Nat := 18446639212082995360
def w104 : Nat := 187647121205930
def w105 : Nat := 18446742978492890880
def w106 : Nat := 1152654100211371212
def w107 : Nat := 18216212550151634124
def w108 : Nat := 17524614461899665408
def w109 : Nat := 1148435428713435120
def w110 : Nat := 66992066674950382
def w111 : Nat := 18446687779573189836
def w112 : Nat := 1075813776603614958
def w113 : Nat := 16208139425533583598
def w114 : Nat := 17213020425657839328
def w115 : Nat := 70932776479359228
def w116 : Nat := 18446740556131335372
def w117 : Nat := 230528005979701248
def w118 : Nat := 3689345297163694080
def w119 : Nat := 18446726485818470400
def w120 : Nat := 14987923264947342540
def w121 : Nat := 12680641192044179450
def w122 : Nat := 6147507294877799760
def w123 : Nat := 11532205763330744330
def w124 : Nat := 17149969068787297792
def w125 : Nat := 1152640029898506240
def w126 : Nat := 12658122850304700330
def w127 : Nat := 16204198715729174752
def w128 : Nat := 17339123139398922400
def w129 : Nat := 70369817935872250
def w130 : Nat := 17721934948970067440
def w131 : Nat := 17348130476094714048
def w132 : Nat := 13902824189954408688
def w133 : Nat := 12320347724212513530
def w134 : Nat := 12252792698994076170
def w135 : Nat := 278159262022908
def w136 : Nat := 18446575191300466278
def w137 : Nat := 275951648832250
def w138 : Nat := 8606510212828919664
def w139 : Nat := 12295014589755599520
def w140 : Nat := 281406257299440
def w141 : Nat := 18084822448200102450
def w142 : Nat := 15914838024376868060
def w143 : Nat := 15911460273115946192
def w144 : Nat := 9980129058937145984
def w145 : Nat := 14970193588405718976
def w146 : Nat := 13452457355164826288
def w147 : Nat := 193101729673120
def w148 : Nat := 18442296759627559728
def w149 : Nat := 18442334280461866320
def w150 : Nat := 12295102894283225840
def w151 : Nat := 18442256971050520320
def w152 : Nat := 17940362863843014904
def w153 : Nat := 18446612720724707464
def w154 : Nat := 150117696964744
def w155 : Nat := 8608349214746279936
def w156 : Nat := 7378697629483820646
def w157 : Nat := 262705969688302
def w158 : Nat := 8608386744170521122
def w159 : Nat := 18446650250148948650
def w160 : Nat := 18442240478376099840
def w161 : Nat := 9836011671804479616
def w162 : Nat := 18446727516610621680
def w163 : Nat := 10344636989198796936
def w164 : Nat := 8608480056630015744
def w165 : Nat := 9871759028214794376
def w166 : Nat := 18446648042535757992
def w167 : Nat := 12655308057587265440
def w168 : Nat := 18446650104120060552
def w169 : Nat := 3708432819026329600
def w170 : Nat := 14738254668489084040
def w171 : Nat := 3684788551609941930
def w172 : Nat := 18422593451123684130
def w173 : Nat := 12297791853048793224
def w174 : Nat := 12297679264776069666
def w175 : Nat := 17361652519204354810
def w176 : Nat := 187604171532960
def w177 : Nat := 18446650207199275680
def w178 : Nat := 18446479095702163200
def w179 : Nat := 12297641778301501450
def w180 : Nat := 2461817710668554794
def w181 : Nat := 264913582878960
def w182 : Nat := 18413248040372076424
def w183 : Nat := 1085086035472220160
def w184 : Nat := 18446500132451983906
def w185 : Nat := 18420003542893920160
def w186 : Nat := 12153149036796881064
def w187 : Nat := 18388477864458649392
def w188 : Nat := 18082228416801733360
def w189 : Nat := 18446649520004508160
def w190 : Nat := 3684563667122271010
def w191 : Nat := 12297641735351828480
def w192 : Nat := 281105609588650
def w193 : Nat := 18446518678120772352
def w194 : Nat := 2459715994191571626
def w195 : Nat := 18374967589559402410
def w196 : Nat := 15987159432502824140
def w197 : Nat := 18442520853841248000
def w198 : Nat := 1081144286285725440
def w199 : Nat := 18374967890207113200
def w200 : Nat := 18374702976624234240
def w201 : Nat := 11574438692158220970
def w202 : Nat := 18442505391958978800
def w203 : Nat := 67818908009165040
def w204 : Nat := 12297828652328593920
def w205 : Nat := 12249978636421081770
def w206 : Nat := 17361376567555522560
def w207 : Nat := 280375465148160
def w208 : Nat := 4551519827321880490
def w209 : Nat := 17361641477096079360
def w210 : Nat := 18446532142843275946
def w211 : Nat := 18446532052648962730
def w212 : Nat := 18446518897164100130
def w213 : Nat := 13889313181676863488
def w214 : Nat := 18229723554386857164
def w215 : Nat := 4557430891173694668
def w216 : Nat := 18446532142843284684
def w217 : Nat := 18446518897164091392
def w218 : Nat := 15402545747643618560
def w219 : Nat := 14468034567110044330
def w220 : Nat := 18085043208171727530
def w221 : Nat := 868082077290777804
def w222 : Nat := 13527612320434006698
def w223 : Nat := 14757170083281174528
def w224 : Nat := 16927600443031988906
def w225 : Nat := 18446744069414584320
def w226 : Nat := 4557430890601032362
def w227 : Nat := 18440833008998743978
def w228 : Nat := 18446744072277895850
def w229 : Nat := 211930866319104
def w230 : Nat := 18422818334185269930
def w231 : Nat := 18206079295561452680
def w232 : Nat := 4278255360
def w233 : Nat := 1083695200249511850
def w234 : Nat := 4551519825895795370
def w235 : Nat := 281470681743360
def w236 : Nat := 4575445563988421290
def w237 : Nat := 3689348814455579170
def w238 : Nat := 281470681787050
def w239 : Nat := 13871298509715559680
def w240 : Nat := 13889101252242243584
def w241 : Nat := 4340410372709993676
def w242 : Nat := 13816973011718941354
def w243 : Nat := 18446532142843232256
def w244 : Nat := 13811061947013704362
def w245 : Nat := 18446532052648919040
def w246 : Nat := 12297923206033615530
def w247 : Nat := 4289396650
def w248 : Nat := 18429010879577128704
def w249 : Nat := 18386788988836577194
def w250 : Nat := 17555862175411745570
def w251 : Nat := 14757170082708520960
def w252 : Nat := 14954993708538986410
def w253 : Nat := 14954993707112901290
def w254 : Nat := 14974415776858679978
def w255 : Nat := 18446518892869189632
def w256 : Nat := 18157383380992961194
def w257 : Nat := 3689348813882916864
def w258 : Nat := 14738254669346963370
def w259 : Nat := 17578661995559780352
def w260 : Nat := 14754017508549787392
def w261 : Nat := 1012762423505907438
def w262 : Nat := 12587190074903293678
def w263 : Nat := 1084258158795096012
def w264 : Nat := 6147507294872556800
def w265 : Nat := 18442296759611817984
def w266 : Nat := 12320347724207270570
def w267 : Nat := 3688729501073735424
def w268 : Nat := 18446475848706936012
def w269 : Nat := 1229782937960972288
def w270 : Nat := 18446481367739858944
def w271 : Nat := 281251638476748
def w272 : Nat := 17578393771416158208
def w273 : Nat := 866956160199609480
def w274 : Nat := 4557430887737720832
def w275 : Nat := 1513232565966755072
def w276 : Nat := 13889313185955118848
def w277 : Nat := 258290743290538
def w278 : Nat := 18446744073709486080
def w279 : Nat := 3038287261355125418
def w280 : Nat := 18374966855136706560
def w281 : Nat := 13871298508289474560
def w282 : Nat := 17339123135361843200
def w283 : Nat := 18422818331321958400
def w284 : Nat := 4551519823032483840
def w285 : Nat := 216739040049902370
def w286 : Nat := 18228597637295688840
def w287 : Nat := 18225219886040009932
def w288 : Nat := 6076574518128952388
def w289 : Nat := 6148914689804861440
def w290 : Nat := 281200098868992
def w291 : Nat := 6143003626525709568
def w292 : Nat := 13811061948439789482
def w293 : Nat := 4539697697900265216
def w294 : Nat := 18446528831423499468
def w295 : Nat := 14106118458713505792
def w296 : Nat := 278159262010572
def w297 : Nat := 18446462603027808000
def w298 : Nat := 1083695198823426730
def w299 : Nat := 13889101255088799744
def w300 : Nat := 225176545460172
def w301 : Nat := 14974415773995368448
def w302 : Nat := 18206079294420584584
def w303 : Nat := 5859553998519926784
def w304 : Nat := 18378344609832815820
def w305 : Nat := 18432388626559008768
def w306 : Nat := 17555862175126528546
def w307 : Nat := 14757170083277832192
def w308 : Nat := 14757395259823292364
def w309 : Nat := 13455272147612773034
def w310 : Nat := 14974187290325090304
def w311 : Nat := 18446515585744306176
def w312 : Nat := 3472328295419215872
def w313 : Nat := 18228597636154820744
def w314 : Nat := 17578380516860764706
def w315 : Nat := 3684563666837053986
def w316 : Nat := 13890439099908899908
def w317 : Nat := 868082078146428876
def w318 : Nat := 14738310889610988680
def w319 : Nat := 1085099285193673932
def w320 : Nat := 18442521884617670400
def w321 : Nat := 12297904441321516782
def w322 : Nat := 17361654722775272652
def w323 : Nat := 225176545447116
def w324 : Nat := 5787213825698693120
def w325 : Nat := 67555025202708480
def w326 : Nat := 3472553471964662988
def w327 : Nat := 14757395255531667456
def w328 : Nat := 18446744072850558156
def w329 : Nat := 281470681795788
def w330 : Nat := 18389322302270537472
def w331 : Nat := 3689348814741897216
def w332 : Nat := 1085089350934265856
def w333 : Nat := 13889313185719185648
def w334 : Nat := 18378344610688466892
def w335 : Nat := 18446727516610560000
def w336 : Nat := 70932776476213452
def w337 : Nat := 281406257299200
def w338 : Nat := 18432388629994982604
def w339 : Nat := 4557430892032622592
def w340 : Nat := 18374403900601986798
def w341 : Nat := 93823560581120
def w342 : Nat := 12297923203170304000
def w343 : Nat := 3689573990428311552
def w344 : Nat := 868346990873595084
def w345 : Nat := 18446742974197923840
def w346 : Nat := 18374967950353367040
def w347 : Nat := 18446742978492825600
def w348 : Nat := 18388477864455503616
def w349 : Nat := 3467824627072368640
def w350 : Nat := 3472328299697471232
def w351 : Nat := 14974415778290270208
def w352 : Nat := 14757382013288448000
def w353 : Nat := 3689345503322112000
def w354 : Nat := 14738254667348215944
def w355 : Nat := 1084258157939444940
def w356 : Nat := 14757451553103989964
def w357 : Nat := 17361376563513262080
def w358 : Nat := 264913582817280
def w359 : Nat := 18229445395124846592
def w360 : Nat := 18446462598732840960
def w361 : Nat := 1157442765139738624
def w362 : Nat := 6148909172203520000
def w363 : Nat := 18446686903399861248
def w364 : Nat := 18446687775278235648
def w365 : Nat := 18446687779573137408
def w366 : Nat := 18446462603027795148
def w367 : Nat := 14757451334060670924
def w368 : Nat := 14757170958595522764
def w369 : Nat := 57421774858276044
def w370 : Nat := 14757395255545037004
def w371 : Nat := 14757395258967588864
def w372 : Nat := 14757170082422246604
def w373 : Nat := 3435973836

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 9169468756315897664
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[6,10,12],[2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [64,1024,4096]
def s2_QM : List Nat := [4,8,16,128,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8970181431921507452
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64]
def s3_QM : List Nat := [1,2,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w4,w1],[w7,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 6944656592455360608
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [32,64]
def s4_QM : List Nat := [2,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w8,w9],[w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w8,w4,w1],[w10,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8647043227959982080
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[11,13,14],[3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2048,8192,16384]
def s5_QM : List Nat := [8,32,64,512,1024,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 3 6 64 4161 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [2272]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 16782920098433788136
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64]
def s6_QM : List Nat := [2,4,16]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8953292675616898112
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[6,10,11,12,13,14],[2,3,4,7,8,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,1024,2048,4096,8192,16384]
def s7_QM : List Nat := [4,8,16,128,256,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 5 5 63 6 6 64 1090785345 68719476735 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1,4,5]]
def s7_d_3 : List (List Nat) := [[w12,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w2,w9,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 5 [151856]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 1 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 1) (nx := s7_x_4) (decHints s7_P 20 [1315704064513684192,68424210]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 18266878819065462144
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[7,8,11,12,13,14,15],[0,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,256,2048,4096,8192,16384,32768]
def s8_QM : List Nat := [1,8,32,64,512]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 7 5 32 1108378657 34359738367 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,10,11,4,13,6,15,8,2,3,5,14,12,7]]
def s8_d_3 : List (List Nat) := [[w2,w9,w13,w5],[w14,w4,w1,w5],[w15,w4,w1,w5],[w2,w4,w16,w5],[w17,w2,w1,w5],[w18,w4,w1,w5],[w2,w19,w1,w5],[w20,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w9,w4,w1,w5],[w2,w4,w1,w13,w5],[w21,w2,w4,w1,w5],[w2,w22,w4,w1,w5],[w2,w4,w1,w5,w23],[w24,w2,w4,w1,w5],[w25,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 12 [148461251993617]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 14 [3112468976968998368,949]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 8607636129915893620
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32,256,512]
def s9_QM : List Nat := [1,2,8,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 5 4 16 69905 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 15625477333024561368
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [2,4,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 15096296302146802048
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,256,16384]
def s11_QM : List Nat := [1,8,32,64,512,1024]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 63 3 6 64 4161 262143 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1]]
def s11_d_3 : List (List Nat) := [[w26,w2,w4,w1],[w2,w9,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [12816]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 10416984888683040912
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [16,128]
def s12_QM : List Nat := [1,8,32,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 2 4 16 17 255 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,3,2,1]]
def s12_d_1 : List (List Nat) := [[w10,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w8,w4,w1],[w10,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 2 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 11029483783996872976
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true),(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[(3,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[4,8,11,15],[0,1,3,5,6,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,256,2048,32768]
def s13_QM : List Nat := [1,2,8,32,64,128,512,1024,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 7 7 1023 4 10 1024 1074791425 1099511627775 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,1,7,8,10,16,0,14,3,4,5,6,9,11,12,20],[17,18,19,13]]
def s13_d_3 : List (List Nat) := [[w0,w27,w1,w5],[w2,w4,w1,w28],[w2,w29,w4,w1],[w2,w30,w1,w5],[w31,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [6]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w4,w1,w5],[w2,w4,w27,w1,w5],[w3,w2,w4,w1,w5],[w32,w2,w4,w1,w5],[w2,w4,w1,w5,w33],[w34,w2,w4,w1,w5],[w35,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 24 [114843383947665921,2954494292]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 7 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 30 [4263571841249254194,10050745031993655371,256]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 7377008753853359712
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[5,6,9,10],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,512,1024]
def s14_QM : List Nat := [2,4,16,2048]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [736]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 18163294447063858192
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [16,1024,4096,8192,16384]
def s15_QM : List Nat := [1,32,64,256,512]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 5 5 32 1082401 33554431 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 8607510287374091520
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(1229782938247303441,3,[2,4,3],false),(3689348814741910323,4,[0,2,3,4],false),(1085086035472220160,3,[0,1,3],false),(71776119077928960,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[8,10,18,20,21,22,24,25,30],[0,2,4,6,9,12,14,16,17,19,23,27])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [256,1024,262144,1048576,2097152,4194304,16777216,33554432,1073741824]
def s16_QM : List Nat := [1,4,16,64,512,4096,16384,65536,131072,524288,8388608,134217728]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,1,0,3,4,5,6,7,8,9,10,11,12,13,14]]
def s16_d_4 : List (List Nat) := [[w2,w4,w36,w37,w38],[w39,w40,w2,w1,w5],[w25,w2,w4,w13,w38],[w41,w4,w1,w5,w38],[w42,w4,w1,w5,w38],[w39,w42,w1,w5,w38],[w39,w43,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 7 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w2,w4,w1,w36,w5,w38],[w2,w4,w1,w5,w33,w38],[w40,w2,w4,w1,w5,w38],[w2,w4,w1,w13,w5,w38],[w2,w4,w1,w5,w23,w38],[w2,w44,w1,w5,w38],[w39,w2,w4,w1,w5,w38],[w39,w2,w1,w5,w38],[w2,w4,w1,w5,w37,w38],[w2,w4,w1,w37,w38],[w25,w2,w4,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 7) (nx := s16_x_4) (decHints s16_P 33 [12182940680252237396,216227621380313105,11782]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 11 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 11) (nx := s16_x_5) (decHints s16_P 42 [7062262493476950561,52372561455022449,216227621249231643]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 18296152663326785000
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1]],[3,5,6,8,10,11,12,13],[0,2,4,9])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,64,256,1024,2048,4096,8192]
def s17_QM : List Nat := [1,4,16,512]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 15 8 4 16 286331153 4294967295 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,2,0,3,6,4,5,7,10,8]]
def s17_d_2 : List (List Nat) := [[w45,w4,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w4,w27,w1,w33],[w45,w2,w4,w5],[w2,w4,w1,w46],[w47,w4,w1,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 2 [51]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w2,w4,w27,w1,w5],[w47,w2,w4,w1,w5],[w2,w4,w1,w33],[w2,w4,w1,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 13 [281782121424163]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 26 [4683750210163317041,8623554849]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 10741249009731540240
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,4,[1,2,0],true),(17361641481138401520,4,[3,0,1],true),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(0,[]),(1,[(0,0,1)]),(3,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(0,[(3,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,8,10,12,15],[0,2,3,5,6,7,9,11,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,256,1024,4096,32768]
def s18_QM : List Nat := [1,4,8,32,64,128,512,2048,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 12 12 1023 5 10 1024 1100586419201 1125899906842623 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,2,3,5,0,4,7,17,19,20,12,13,14,15,16,21],[25,18,22,23,26,27,24,6,28,30,9,46,8,29,31,32],[33,34,37,38,41,42,43,44,48,55,35,36,10,39,40,45],[47,49,50,51,52,53,54,56,57,11,58,59]]
def s18_d_2 : List (List Nat) := [[w11,w9,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
def s18_d_3_0 : List (List Nat) := [[w49,w2,w4,w1],[w50,w2,w9,w5],[w0,w51,w1,w5],[w2,w52,w4,w1],[w2,w53,w9,w5],[w11,w2,w9,w54],[w11,w2,w55,w9],[w11,w32,w9,w5],[w11,w26,w9,w5],[w11,w26,w4,w56],[w11,w9,w51,w5],[w57,w11,w9,w5],[w58,w2,w9,w5],[w59,w2,w9,w5],[w10,w26,w2,w56],[w60,w2,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_0 : LevelN true s18_T 3 s18_d_3_0 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 5 [656452]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_1 : List (List Nat) := [[w61,w51,w1,w5],[w2,w9,w48,w1],[w2,w52,w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_1 : LevelN true s18_T 3 s18_d_3_1 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 1 [10]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3 : List (List Nat) := (s18_d_3_0 ++ s18_d_3_1)
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := (LevelN_append s18_l_3_0 s18_l_3_1)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 19 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w50,w2,w4,w1,w5],[w62,w2,w4,w1,w5],[w0,w2,w9,w1,w5],[w63,w2,w4,w1,w5],[w2,w53,w4,w1,w5],[w64,w2,w4,w1,w5],[w2,w29,w4,w1,w5],[w7,w2,w9,w1,w5],[w7,w2,w22,w1,w5],[w65,w2,w4,w1,w5],[w66,w2,w4,w1,w5],[w26,w8,w4,w1,w5],[w6,w2,w4,w1,w5],[w67,w2,w4,w1,w5],[w11,w2,w4,w1,w54],[w11,w2,w55,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 19) (nx := s18_x_3) (decHints s18_P 20 [12766334611462601249,7363542268675]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w2,w55,w4,w1,w5],[w2,w55,w4,w1],[w11,w32,w4,w1,w5],[w11,w26,w4,w1,w5],[w11,w2,w9,w4,w5],[w11,w2,w9,w5],[w11,w2,w4,w56,w5],[w68,w2,w4,w1,w5],[w58,w2,w4,w1,w5],[w32,w2,w9,w1,w5],[w10,w32,w2,w1,w5],[w69,w2,w4,w1,w5],[w59,w2,w4,w1,w5],[w26,w2,w9,w1,w5],[w10,w26,w2,w1,w5],[w26,w2,w22,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 19) (nx := s18_x_3) (decHints s18_P 44 [1153837486796276309,5416010349515392113,6558844508525607762,212966217]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w26,w2,w4,w56,w1],[w2,w4,w51,w1,w5],[w2,w70,w4,w1,w5],[w12,w2,w4,w1,w5],[w2,w9,w22,w1,w5],[w61,w2,w9,w1,w5],[w2,w9,w51,w1,w5],[w57,w2,w9,w1,w5],[w63,w2,w9,w1,w5],[w2,w70,w9,w1,w5],[w12,w2,w9,w1,w5],[w10,w2,w56,w5],[w2,w4,w71,w1,w5],[w60,w2,w4,w1,w5],[w2,w4,w1,w72,w5],[w17,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 19) (nx := s18_x_3) (decHints s18_P 44 [12682630257194939568,14127810155216833354,2022193936889788594,192266103407976036]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ (s18_d_4_1 ++ s18_d_4_2))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 (LevelN_append s18_l_4_1 s18_l_4_2))
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 48 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w2,w4,w1,w5],[w7,w2,w4,w1,w5],[w8,w2,w4,w1,w5],[w11,w2,w4,w1,w5],[w32,w2,w4,w1,w5],[w26,w2,w4,w1,w5],[w2,w9,w4,w1,w5],[w2,w9,w1,w5],[w10,w2,w1,w5],[w2,w22,w4,w1,w5],[w2,w4,w56,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 48) (nx := s18_x_4) (decHints s18_P 248 [1229678564350300945,2826853376108597683,1238491621974161074,10030360828137636683,3005502096760025568,4389602275440175906,13912501086264344652,2516161017051676735,12885105445064965170,3731439809906069509,5562732978213863970,13911905948769825459,1449526933859979808,14250199138241965376,16194175345201103943,13313168530648993857,8344380526689963967,13915507125304148625,410950437275046173,432363221119976044,36569836]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 11 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 11) (nx := s18_x_5) (decHints s18_P 26 [8224613813521002778,2340484311562590315,0]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 9025351369183231296
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,4,[1,2,0],true),(14757395258967641292,3,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,8,10,11,12,13],[2,3,4,7,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,256,1024,2048,4096,8192]
def s19_QM : List Nat := [4,8,16,128,512]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 31 6 5 32 34636833 1073741823 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[2,0,1,3,4]]
def s19_d_3 : List (List Nat) := [[w12,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w2,w9,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 3 [577]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (decHints s19_P 14 [221540675495283168]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 9210213083837972480
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (18446462603027742720,7,[3,2,1,0],true) := mkSlice (w := 16) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(12297641735351828480,4,[1,2,3],false),(17294086455919964160,3,[0,1,4],false),(13889313184910721216,3,[0,3,4],false),(18446462603027742720,7,[3,2,1,0],true),(18374966859414961920,4,[0,1,2,4],false),(9838263505978427528,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(14699973487531969536,3,[0,2,4],false),(11574427654092267680,4,[1,3,4],false),(71776119077928960,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[(0,1,2)]),(4,[(0,1,2)]),(5,[]),(6,[]),(7,[(0,0,1)]),(3,[(2,2,3),(0,1,2)]),(8,[]),(8,[(0,1,2),(3,4,3)]),(9,[(0,1,2),(3,4,3)]),(9,[]),(10,[]),(9,[(3,1,2)]),(3,[(0,1,2),(3,0,2)]),(8,[(2,1,3)]),(8,[(0,1,3)]),(9,[(0,1,2)]),(3,[(0,1,2),(1,0,2)]),(11,[]),(7,[]),(3,[(2,1,3),(1,4,0)]),(3,[]),(3,[(2,1,3),(3,4,0)]),(8,[(0,1,2)]),(3,[(0,0,1),(0,4,2)]),(12,[]),(3,[(0,1,2),(1,4,0)]),(3,[(3,0,1),(0,4,2)]),(3,[(0,0,1),(0,1,2)]),(3,[(0,1,2),(3,0,1)]),(3,[(0,0,2),(3,4,1)]),(3,[(3,0,2),(1,4,3)]),(3,[(3,0,2),(3,4,3)]),(3,[(3,0,2),(3,4,1)]),(3,[(0,0,1),(3,4,2)]),(7,[(2,1,2),(3,4,0)]),(3,[(3,0,1),(3,4,2)]),(3,[(2,2,3)]),(3,[(2,1,3)]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[(3,1,2)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(7,[(0,1,2)]),(3,[(0,0,1)]),(7,[(2,1,2)]),(3,[(3,0,1)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[14,16,20,22,23,25,26,27,29,30],[0,2,4,6,7,9,10,12,13,15,17,18,19,21,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16384,65536,1048576,4194304,8388608,33554432,67108864,134217728,536870912,1073741824]
def s20_QM : List Nat := [1,4,16,64,128,512,1024,4096,8192,32768,131072,262144,524288,2097152,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 50 50 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,12,9,13,21,2,6,1,20,7,4,23,3,18,0,15],[14,27,8,26,50,11,25,51,57,67,52,54,58,74,30,45],[49,55,56,59,68,29,44,47,53,60,61,65,71,72,33,42],[62,63,66,69,70,73,75,80,24,40,41,43,48,64,17,76],[77,81,31,32,34,35,36,38,39,10,78,79,82,83,84,85],[46,16,19,22,28,86,37]]
def s20_d_3 : List (List Nat) := [[w73,w74,w9,w5],[w73,w75,w9,w5],[w73,w76,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w73,w7,w2,w9,w5],[w7,w2,w70,w77,w38],[w2,w4,w56,w78,w38],[w2,w9,w79,w5,w38],[w17,w2,w9,w80,w38],[w2,w9,w81,w5,w38],[w2,w9,w82,w80,w38],[w74,w70,w9,w5,w38],[w17,w2,w9,w5,w83],[w17,w73,w2,w9,w5],[w84,w2,w9,w5,w38],[w2,w70,w4,w77,w83],[w73,w2,w70,w4,w77],[w73,w2,w9,w44,w5],[w85,w73,w2,w9,w5],[w24,w73,w2,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 8 [1133985387721210683]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w86,w2,w70,w4,w38],[w2,w70,w44,w77,w38],[w2,w70,w4,w78,w38],[w87,w2,w70,w44,w5],[w88,w87,w2,w70,w4],[w76,w70,w9,w5,w38],[w24,w2,w9,w78,w38],[w2,w9,w44,w5,w89],[w24,w2,w9,w90,w38],[w12,w76,w9,w5,w38],[w24,w12,w76,w9,w38],[w24,w12,w31,w9,w38],[w76,w9,w5,w91,w38],[w24,w76,w9,w80,w38],[w31,w9,w92,w5,w38],[w31,w9,w5,w91,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 11 [737295529455890869]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w24,w31,w9,w80,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 1 [59]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2))
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 33 = s20_d_4.length := rfl
def s20_d_5_0 : List (List Nat) := [[w7,w2,w70,w9,w5,w38],[w7,w2,w9,w5,w77,w38],[w93,w7,w2,w9,w5,w38],[w12,w7,w2,w9,w5,w38],[w73,w2,w9,w4,w1,w5],[w73,w2,w4,w1,w5],[w2,w4,w56,w77,w38],[w17,w2,w9,w5,w38],[w2,w9,w82,w5,w38],[w17,w2,w70,w9,w5,w38],[w2,w94,w9,w4,w5,w38],[w2,w70,w9,w4,w5,w83],[w73,w2,w70,w9,w4,w5],[w73,w2,w9,w4,w5,w38],[w73,w2,w9,w4,w5],[w2,w70,w4,w77,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 33) (nx := s20_x_4) (decHints s20_P 94 [14668266642274488329,6537746783131832329,14347930751740130677,7791883836814574941,13747110440832022467,15093208052860105162,13695336153469745846,16124431856896629434,24098290341]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w2,w70,w95,w4,w5,w38],[w87,w2,w70,w4,w5,w38],[w24,w2,w70,w9,w5,w38],[w2,w70,w9,w44,w5,w38],[w2,w70,w9,w4,w80,w38],[w88,w2,w70,w9,w4,w38],[w24,w2,w9,w77,w38],[w2,w9,w44,w5,w77,w38],[w2,w9,w4,w5,w78,w38],[w2,w9,w4,w5,w89,w38],[w93,w2,w9,w44,w5,w38],[w93,w2,w9,w4,w80,w38],[w2,w9,w90,w4,w5,w38],[w12,w2,w95,w4,w5,w38],[w24,w12,w2,w9,w5,w38],[w24,w12,w2,w9,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 33) (nx := s20_x_4) (decHints s20_P 77 [13092559629233902363,14474207264251814100,6994629656774529456,1358330818332566966,13169006942987507231,17560310313130375889,17586366030345481008,48767850337872]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_2 : List (List Nat) := [[w12,w2,w9,w44,w5,w38],[w24,w76,w9,w5,w38],[w76,w9,w5,w38],[w24,w31,w9,w5,w38],[w24,w2,w9,w92,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 33) (nx := s20_x_4) (decHints s20_P 57 [2137134379660943200,17586451056452418048,4484386392318544385,18014588518839067578,12454881925367727712,373154]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ (s20_d_5_1 ++ s20_d_5_2))
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 (LevelN_append s20_l_5_1 s20_l_5_2))
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 37 = s20_d_5.length := rfl
def s20_d_6_0 : List (List Nat) := [[w7,w2,w9,w5,w38],[w2,w4,w1,w5,w54,w38],[w2,w55,w4,w1,w5,w38],[w2,w70,w9,w4,w1,w5,w38],[w2,w70,w4,w1,w5,w38],[w2,w4,w1,w5,w77,w38],[w93,w2,w9,w4,w1,w5,w38],[w93,w2,w4,w1,w5,w38],[w12,w2,w4,w1,w5,w38],[w24,w2,w9,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 37) (nx := s20_x_5) (decHints s20_P 262 [7340972984924475665,13599094470014308505,3315285118442520015,17560572895796166913,16151951166069738369,18616935445811313,10221062157098486749,5455355316498807611,13310588488545693760,10047780043342917856,289509708321731371,1519216945698775525,10399005848739467794,4827862405447662379,4233577934002795316,6567450023003663390,3121299871614772497,6587485210897592501,2461059418409350485,453538725782759335,5438843622417065478,62]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w2,w9,w4,w56,w5,w38],[w96,w2,w9,w4,w5,w38],[w2,w70,w9,w4,w5,w38],[w2,w9,w4,w5,w77,w38],[w93,w2,w9,w4,w5,w38],[w12,w2,w9,w4,w5,w38],[w24,w2,w9,w5,w38],[w24,w2,w22,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 37) (nx := s20_x_5) (decHints s20_P 290 [3680198644327844232,3103740746620453713,2462128084595995313,3715479649323260732,2457895645603377425,3842452876482949555,3101019950504415146,14899514895158227867,3151148608797073855,10204079146134605109,6147572494088641835,1309885196160815315,12804513524895359514,14065502056748169553,3710882242761536849,401753797463548757,2472776753569436928,6757016887539487413,14775847827128276315,2234382477287355919,11252852934324477955,6945875237532311825,3290372522937550432,5450686225740528858,1240572832934793523,875]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w60,w2,w4,w1,w5,w38],[w24,w76,w4,w1,w5,w38],[w76,w4,w1,w5,w38],[w24,w31,w4,w1,w5,w38],[w2,w4,w97,w1,w5,w38],[w17,w2,w4,w1,w5,w38],[w96,w2,w4,w56,w5,w38],[w2,w82,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 37) (nx := s20_x_5) (decHints s20_P 210 [3540412817898422276,3690716517094066955,3460884579270146063,3459362029674773307,225039449505124352,4268635657681954990,32496491360932667,7214614898644586739,1346646947522805814,11597350833304547627,5161397443613887243,1346914025287909383,13479004353529455281,12750590732300704626,3941531766333354231,2178368946874790435,846941858596729131,3729246449204671243,246003]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ (s20_d_6_1 ++ s20_d_6_2))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 (LevelN_append s20_l_6_1 s20_l_6_2))
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 26 = s20_d_6.length := rfl
def s20_d_7_0 : List (List Nat) := [[w7,w2,w4,w1,w5,w38],[w11,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 26) (nx := s20_x_6) (decHints s20_P 167 [1691057473578004,5044225143946477574,11205255344868442436,8897756624174774241,18662077354463480,57139438592987152,4966626720158322608,2314953838215446080,13750020645648195614,4485636082050716595,72059440905585728,4287989803934410782,15220825327690598459,47256239375]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := [[w26,w2,w4,w1,w5,w38],[w2,w9,w4,w1,w5,w38],[w2,w9,w4,w5,w38],[w21,w2,w4,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 26) (nx := s20_x_6) (decHints s20_P 176 [144728719875900420,4958475287315629128,12891780458043925508,5570173440013206451,16326255502055505993,13970483841769998594,16262997275887554765,2462925501089558704,3369288532561019873,2457595549778639906,10419555892487331355,15136437119117987984,16220577711978045872,16239453733004632497,16145226613575934049,1]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := [[w2,w22,w4,w1,w5,w38],[w24,w2,w4,w1,w5,w38],[w2,w4,w56,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 26) (nx := s20_x_6) (decHints s20_P 211 [6944658244405428294,14317483145956451846,13576964303984767536,2213485940263268531,13532106552858754065,7765168086998300347,12773366741448297732,3535657150959170334,16234434368151178060,1180049093680980065,3708399743661496513,5425514067357119687,8107723438356034755,13281669972169203844,2390194728815324040,3155945210571252460,13244078381366127499,2459741526334421168,920858016846308044]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_3 : List (List Nat) := [[w96,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_3 : LevelN true s20_T 7 s20_d_7_3 := levelStep_fast (nl := 26) (nx := s20_x_6) (decHints s20_P 62 [3548189173444249667,13458377595666218289,16322031377494838064,14018236765353545969,3180575108739833391,1622519287498466]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := ((s20_d_7_0 ++ s20_d_7_1) ++ (s20_d_7_2 ++ s20_d_7_3))
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append (LevelN_append s20_l_7_0 s20_l_7_1) (LevelN_append s20_l_7_2 s20_l_7_3))
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 11 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 11) (nx := s20_x_7) (decHints s20_P 40 [15875105996587774996,12789133789767614644,17017063445288262685,2064571375794]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 9205498103099064256
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,1024,2048,4096,8192,16384]
def s21_QM : List Nat := [4,8,16,32,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 7 5 32 1108378657 34359738367 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2272]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 10778544444154385680
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,10,12,16,18,20,31],[0,2,5,6,9,11,14,15,17,22,27,29])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,256,1024,4096,65536,262144,1048576,2147483648]
def s22_QM : List Nat := [1,4,32,64,512,2048,16384,32768,131072,4194304,134217728,536870912]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [126944]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 8607505889327579392
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(1229782938247303441,3,[2,4,3],false),(361700864190383365,3,[1,4,3],false),(71776119077928960,3,[0,1,2],false),(3689348814741910323,4,[0,2,3,4],false),(1085086035472220160,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[8,18,20,21,22,24,25,29],[0,2,4,5,6,9,10,12,16,17,19,23,27])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,262144,1048576,2097152,4194304,16777216,33554432,536870912]
def s23_QM : List Nat := [1,4,16,32,64,512,1024,4096,65536,131072,524288,8388608,134217728]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,3,1,0,5,6,7,8,9,10,11,12,13,14,15,16],[17,4]]
def s23_d_3 : List (List Nat) := [[w98,w2,w13,w38],[w2,w99,w13,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w2,w4,w13,w37,w38],[w25,w2,w4,w13,w38],[w2,w4,w1,w100,w38],[w39,w2,w13,w5,w38],[w2,w4,w13,w100,w38],[w101,w2,w4,w13,w38],[w41,w4,w1,w5,w38],[w41,w4,w1,w23,w38],[w20,w2,w4,w1,w38],[w2,w4,w1,w102,w38],[w42,w4,w1,w5,w38],[w98,w2,w4,w1,w38],[w2,w4,w99,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 7 [88425300]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w2,w4,w1,w5,w33,w38],[w40,w2,w4,w1,w5,w38],[w2,w4,w1,w13,w5,w38],[w2,w4,w13,w5,w38],[w10,w2,w4,w5,w38],[w2,w4,w1,w5,w23,w38],[w2,w4,w1,w23,w38],[w35,w2,w4,w1,w38],[w39,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w37,w38],[w2,w4,w1,w37,w38],[w25,w2,w4,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (decHints s23_P 65 [2992379246737909058,1229679554626461987,3724495652975024992,6566250779500486663,2249216]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 12 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 12) (nx := s23_x_5) (decHints s23_P 44 [5981628316965344049,1157618732391077729,7719210100244787739,480]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 17906585351233796224
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[7,11,13,14],[3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,2048,8192,16384]
def s24_QM : List Nat := [8,32,64,512,1024]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 4 5 32 33825 1048575 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [736]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 18365959522719170272
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[5,6,9,10,12],[1,2,4,8])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,64,512,1024,4096]
def s25_QM : List Nat := [2,4,16,256]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 5 4 16 69905 1048575 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [736]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 18441309741782970752
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (17361641481138401520,6,[1,0,4,3],false) := mkSlice (w := 4) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,5,[1,0,2,3],false),(5787213827046133840,3,[1,4,3],false),(12297829382473034410,5,[1,3,2,4],false),(17361641481138401520,6,[1,0,4,3],false),(3689348814741910323,6,[0,2,4,3],false),(47851476196393130,4,[1,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,5,[0,2,1,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1),(2,0,2)]),(5,[]),(4,[(0,0,1)]),(6,[]),(0,[]),(4,[]),(4,[(2,0,2)]),(7,[]),(4,[(1,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[7,8,12,13,21,22,25,26,28,30],[3,4,5,6,9,10,14,17,20])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [128,256,4096,8192,2097152,4194304,33554432,67108864,268435456,1073741824]
def s26_QM : List Nat := [8,16,32,64,512,1024,16384,131072,1048576]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 13 13 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[2,5,3,9,11,6,8,0,1,4,7,14,12,13,10,15]]
def s26_d_5 : List (List Nat) := [[w8,w2,w4,w5,w38,w103],[w104,w8,w4,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 18 [1835216923737071751,151]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 2 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w8,w2,w4,w5,w38],[w104,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 2) (nx := s26_x_5) (decHints s26_P 88 [16175288779762717218,1247796212766146641,3042246627275382353,3237511992251554,1157734484603307536,4911784639887262128,4482148]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 3 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 3) (nx := s26_x_6) (decHints s26_P 22 [12710301923499778531,1764391325000448]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 6913408884303551680
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18446462603027742720,6,[2,3,1,0],true) := mkSlice (w := 16) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (281470681808895,6,[0,2,3,1],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (3689292520605548544,4,[2,3,0],true) := mkSlice (w := 16) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,4,[0,3,1,4],false),(18446462603027742720,6,[2,3,1,0],true),(3689348814741910323,6,[0,2,3,4],false),(2459565876494606882,4,[2,3,4],false),(361700864190383365,3,[1,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(281470681808895,6,[0,2,3,1],false),(18374966859414961920,4,[0,2,1,4],false),(3674993371882992384,3,[0,2,4],false),(14757170082422194176,4,[0,2,3],false),(3689292520605548544,4,[2,3,0],true),(1085102592571150095,4,[0,1,4,3],false),(264913582878960,3,[0,3,1],false),(3472328296227680304,3,[0,3,4],false),(71777214294589695,4,[0,1,4,2],false),(225176545447116,4,[0,2,3],false),(23925738098196565,3,[1,2,4],false)]
set_option maxRecDepth 16384 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)]),(1,[(1,2,3),(2,4,1)]),(2,[]),(3,[]),(4,[]),(5,[(1,0,3),(2,0,2)]),(6,[(0,2,3)]),(7,[(1,2,3)]),(5,[(1,0,3)]),(1,[(1,2,3)]),(8,[]),(9,[]),(5,[]),(2,[(2,1,2)]),(1,[(1,0,2)]),(5,[(1,0,1),(1,0,3)]),(2,[(0,1,2)]),(1,[]),(2,[(0,1,2),(3,4,3)]),(6,[]),(6,[(0,1,2),(3,4,3)]),(6,[(0,1,2),(1,1,2)]),(1,[(1,0,1),(0,0,1)]),(10,[]),(11,[]),(6,[(0,1,2)]),(1,[(0,0,1)]),(12,[]),(13,[]),(5,[(3,1,2)]),(14,[]),(5,[(2,0,2)]),(6,[(1,0,3)]),(1,[(2,1,3),(1,4,0)]),(1,[(2,1,3),(3,4,0)]),(5,[(1,1,2)]),(6,[(1,1,3)]),(5,[(1,0,1)]),(5,[(1,0,1),(2,4,2)]),(6,[(1,1,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(5,[(3,0,3)]),(15,[]),(6,[(0,1,2),(1,4,3)]),(16,[]),(1,[(2,0,1),(1,4,3)]),(6,[(2,1,2),(1,4,0)]),(1,[(2,0,1),(3,4,3)]),(6,[(2,1,2),(3,4,0)]),(6,[(1,0,1)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(6,[(3,0,1)]),(6,[(2,1,2)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[2]],[6,7,10,11,12,14,16,20,21,22,24,25,26,27,28,30],[0,2,3,4,5,8,9,13,15,17,18,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,1024,2048,4096,16384,65536,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,1073741824]
def s27_QM : List Nat := [1,4,8,16,32,256,512,8192,32768,131072,262144,536870912,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 55 55 8191 16 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,32772]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,10,2,11,12,24,19,28,17,4,16,13,8,0,26,25],[14,30,21,9,22,18,55,7,41,56,23,58,39,57,42,67],[74,40,60,15,65,66,68,69,1,62,71,75,76,82,84,59],[63,89,78,79,35,92,54,5,87,61,64,73,77,80,81,37],[43,88,83,20,70,72,29,85,86,90,46,47,52,53,6,27],[94,97,98,99,45,91,132,93,50,51,129,130,134,137,31,32],[103,33,34,36,38,104,44,48,49,102,101,105,106,108,109,111],[115,117,118,112,121,124,113,110,95,96,144]]
def s27_d_3 : List (List Nat) := [[w106,w2,w107,w37],[w2,w108,w107,w37],[w109,w2,w4,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 3 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w110,w2,w56,w1,w111],[w112,w2,w1,w5,w111],[w106,w2,w27,w1,w5],[w2,w27,w56,w37,w111],[w2,w113,w1,w5,w111],[w2,w4,w114,w56,w38],[w106,w2,w1,w13,w5],[w115,w32,w2,w1,w111],[w106,w2,w1,w107,w5],[w2,w56,w107,w37,w111],[w106,w2,w4,w56,w37],[w109,w2,w4,w56,w111],[w2,w1,w108,w107,w5],[w2,w4,w56,w108,w37],[w39,w2,w56,w107,w37],[w109,w39,w2,w4,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 3) (nx := s27_x_3) (decHints s27_P 12 [16999697414807018539,2943788]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w109,w2,w107,w37,w38],[w2,w56,w107,w37,w116],[w117,w2,w56,w107,w37],[w118,w2,w4,w56,w37],[w109,w2,w4,w37,w119],[w2,w4,w120,w56,w37],[w109,w121,w4,w1,w38],[w109,w122,w2,w4,w38],[w121,w4,w56,w37,w38],[w109,w121,w4,w56,w38],[w109,w121,w4,w37,w38],[w109,w123,w4,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 3) (nx := s27_x_3) (decHints s27_P 4 [10402745]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := (s27_d_4_0 ++ s27_d_4_1)
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append s27_l_4_0 s27_l_4_1)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 28 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w110,w2,w1,w5,w111],[w2,w27,w56,w1,w5,w111],[w2,w27,w1,w5,w37,w111],[w96,w2,w27,w1,w5,w111],[w96,w2,w4,w124,w1,w38],[w110,w2,w4,w56,w1,w38],[w112,w2,w4,w1,w5,w38],[w2,w4,w27,w56,w37,w38],[w2,w4,w114,w1,w5,w38],[w2,w4,w113,w1,w5,w38],[w2,w56,w1,w13,w5,w111],[w96,w2,w1,w13,w5,w111],[w115,w2,w1,w5,w111],[w2,w56,w1,w107,w5,w111],[w106,w2,w4,w56,w1,w5],[w106,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 28) (nx := s27_x_4) (decHints s27_P 96 [2291487970819908128,14752872843960978643,3209865253415289277,15925203323666307852,13893237810245341387,197830388575665175,3110618222903999116,14641961862258958283,7690400721090207026,12352718390214551567]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w2,w4,w56,w37,w111],[w2,w4,w56,w1,w108,w5],[w39,w2,w56,w1,w107,w5],[w39,w2,w4,w56,w37],[w2,w4,w56,w107,w37,w38],[w2,w56,w107,w37,w38],[w2,w56,w1,w107,w5,w116],[w117,w2,w56,w1,w107,w5],[w2,w1,w107,w5,w37,w38],[w17,w125,w2,w1,w5],[w17,w2,w56,w37,w38],[w2,w4,w56,w37,w38],[w118,w2,w4,w56,w1,w5],[w2,w4,w56,w37,w119],[w2,w4,w120,w56,w1,w5],[w125,w2,w4,w56,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 28) (nx := s27_x_4) (decHints s27_P 104 [1929705764316762380,5529417264637123739,1233080007211600931,1826132394513602831,6772007538680790097,1291043259005848079,12777012675960968465,13382822118264453049,12933066052128585049,6168659883313675146,16885]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w109,w2,w4,w1,w5,w38],[w109,w2,w4,w1,w38],[w122,w2,w4,w56,w37,w38],[w109,w2,w4,w56,w37,w38],[w109,w2,w4,w56,w38],[w109,w2,w4,w37,w38],[w96,w126,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 28) (nx := s27_x_4) (decHints s27_P 41 [9040790784807212352,1810715464404289933,15208468547824342417,194545132048722]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2))
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 39 = s27_d_5.length := rfl
def s27_d_6_0 : List (List Nat) := [[w2,w27,w1,w5,w111],[w2,w4,w127,w1,w5,w38],[w110,w2,w4,w1,w5,w38],[w2,w4,w27,w56,w1,w5,w38],[w2,w4,w27,w1,w5,w37,w38],[w96,w2,w4,w27,w1,w5,w38],[w2,w4,w128,w1,w5,w38],[w129,w2,w4,w1,w5,w38],[w2,w4,w1,w130,w5,w38],[w59,w2,w4,w1,w5,w38],[w11,w2,w4,w1,w5,w37,w38],[w96,w26,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 39) (nx := s27_x_5) (decHints s27_P 235 [16262548947982201378,7039332023908904450,13123221226247953179,4468736450153825768,4843374380776337685,22923873657889312,13536762754038196358,6823569496142347264,3425968742729060048,17005880070702649028,4630066607239987520,9828900186684923904,4661788719200616726,8164464314389233828,7723112618600432640,317651386139815799,7208877619306186014,13055382883959441032,12973134675440923382,6]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w2,w1,w13,w5,w111],[w2,w4,w56,w1,w13,w5,w38],[w96,w2,w4,w1,w13,w5,w38],[w2,w4,w131,w1,w5,w38],[w115,w2,w4,w1,w5,w38],[w2,w4,w1,w102,w5,w38],[w2,w132,w4,w1,w5,w38],[w2,w4,w56,w1,w5,w111],[w2,w4,w1,w5,w37,w111],[w96,w2,w4,w1,w5,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 39) (nx := s27_x_5) (decHints s27_P 281 [10088110446658891916,13385298463484020928,12877395203043015362,12877580426032655157,6560508956842353333,4632737483890653231,3331031199185578320,3679834900966830634,2453093120830603284,5484875903454962490,3617009543075295539,7531743371959853843,7064760451303867396,1946042032768038536,11743870719606113056,9836903611558349738,16408618683167882188,14639842299947455169,8196887957646029515,12792593560498151361,12912684464228794385,796252611586691616,1662350581186628524,475]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w39,w2,w4,w56,w1,w5],[w39,w2,w4,w1,w5,w37],[w96,w39,w2,w4,w1,w5],[w2,w4,w56,w1,w107,w5,w38],[w2,w56,w1,w107,w5,w38],[w2,w1,w107,w5,w38],[w17,w2,w56,w1,w5,w38],[w96,w2,w4,w56,w5,w38],[w96,w2,w4,w1,w5,w38],[w2,w4,w56,w1,w5,w119],[w125,w2,w4,w56,w1,w5],[w2,w4,w56,w1,w5,w37,w38],[w2,w4,w56,w1,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 39) (nx := s27_x_5) (decHints s27_P 292 [13135715583067384395,3036271617995703236,6997592561371515667,1378982332500548705,2285032215229612403,1311431240158544150,13563330734763913498,10757757063283286031,5995229448397018457,1221972856507792175,13371740012523656573,11533687220910513718,17829945577067656618,1666604606793168256,5967571462617764623,2612369264309522705,1202661797368828467,3836982991970193777,13104163263694747131,13904111606207657142,5835175937426803531,6247026087862948085,2048255029275332459,1258599352987252081,548163409486942069]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w2,w4,w56,w37,w38],[w122,w2,w4,w1,w5,w37,w38],[w96,w2,w4,w1,w37,w38],[w96,w133,w4,w1,w5,w38],[w133,w4,w1,w5,w38],[w96,w134,w4,w1,w5,w38],[w2,w4,w56,w1,w5,w38],[w2,w4,w1,w5,w37,w38],[w96,w25,w2,w4,w1,w5,w38],[w96,w25,w2,w4,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 39) (nx := s27_x_5) (decHints s27_P 183 [8893784173346660033,5985022018364087195,18306952694168400609,1115656021608213921,8147413117477525437,1226264526809271085,2166265639022433552,1106512292680294421,653568338855731039,16272334223213417185,11757248617134440785,7371135314405296922,1239107840316091671,15458712421208763671,17821123890157433341,33591254758806880]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := ((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ s27_d_6_3))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 s27_l_6_3))
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 45 = s27_d_6.length := rfl
def s27_d_7_0 : List (List Nat) := [[w2,w4,w27,w1,w5,w38],[w2,w4,w1,w36,w5,w38],[w11,w2,w4,w1,w5,w38],[w2,w4,w1,w13,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 45) (nx := s27_x_6) (decHints s27_P 226 [4624704434790875618,135877146834117150,68380830962024683,15043720435831145152,13309043689738467268,2179793073201472568,8738190403963986656,1062849597698308473,18311585464538629632,4909732972909633505,433259258427932676,208295760625010696,2257498968022713828,2238835605795643217,4827932497953103394,2331460548061040384,5502059690381681470,3700651814026986722,13284320600785106239,230681699205]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w10,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w111],[w39,w2,w4,w1,w5],[w2,w4,w56,w1,w5,w38],[w2,w4,w1,w5,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 45) (nx := s27_x_6) (decHints s27_P 263 [17524383711308668995,7170719494874280803,2319407205552509410,12836916406514492194,121626884002488875,3325977792230859240,2190412515900446152,13851950685146210946,17931030305332804611,5788410387926928035,12949175736731088281,3039139144332911795,12339763661268920079,4418329527005198955,4279739265878244367,1109817674595601679,2263970711872927446,12948892041822319807,1862739246916128020,13880643876435117041,1310009929461319361,17857266260892652051,3421277630990609760,17399313134051667826,14417742141127962048,24966]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w96,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 45) (nx := s27_x_6) (decHints s27_P 79 [15274241062646970689,17569985474747042628,15571436922935628259,1267087442163010411,5817736731767454124,13622014324532883723,4576210411804939661,8358202816846687]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2))
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 10 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 10) (nx := s27_x_7) (decHints s27_P 42 [14171775540956122034,14032131023545190468,14976121115828013100,28058224741]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 8606530072757700992
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (47851476196393130,4,[1,4,2],false) := mkSlice (w := 1) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(723401728380766730,4,[1,4,3],false),(57421771435671756,4,[0,4,2],false),(17294086455919964160,4,[0,1,4],false),(16557098929935,4,[0,1,3],false),(868082074056920076,4,[0,4,3],false),(1229782938247303441,3,[2,4,3],false),(47851476196393130,4,[1,4,2],false),(67555025218437360,4,[0,1,4],false),(71777214294589695,5,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(0,[(3,1,2),(3,0,2)]),(2,[(2,0,1)]),(3,[]),(0,[(3,1,2)]),(4,[(3,1,2)]),(1,[(0,0,2)]),(3,[(0,0,2)]),(2,[]),(5,[]),(6,[]),(0,[(3,0,2)]),(7,[(0,0,1)]),(0,[(0,1,2)]),(8,[(3,2,3)]),(8,[]),(4,[(0,0,2)]),(4,[]),(0,[(0,0,2)]),(3,[(0,1,2)]),(7,[]),(3,[(3,1,2)]),(4,[(0,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[],[0]],[7,8,11,15,20,21,22,24,25,26,28,29,30],[0,1,3,4,5,6,9,10,12,13,14,16,17,18,19,23,27])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [128,256,2048,32768,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s28_QM : List Nat := [1,2,8,16,32,64,512,1024,4096,8192,16384,65536,131072,262144,524288,8388608,134217728]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 25 25 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,10,17,1,12,5,11,19,2,6,22,4,29,7,9,26],[25,40,8,18,30,31,35,41,42,27,28,15,51,32,39,44],[49,33,34,37,43,36,57,78,87,48,47,13,52,58,60,59],[63,45,46,50,64,76,77,83,23,86,95,97,16,54,53,55],[61,62,65,66,70,74,82,88,96,100,38,68,14,56,112,133],[136,137,143,144,146,71,151,148,80,81,149,84,85,24,163,164],[165,90,139,91,93,94,171,98,159,99,140,119,121,67,79,3],[20,21,113,114,124,117,118,132,134,145,147,72,73,155,153,168],[157,154,174,175,176,120,122,135,152,156,158,160,75,167,173,172],[89,92,181,138,179,180,101,102,103,104,105,106,107,194,108,109],[110,166,197,111,198]]
def s28_d_3 : List (List Nat) := [[w104,w135,w0,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
def s28_d_4_0 : List (List Nat) := [[w0,w1,w5,w38,w136],[w104,w0,w13,w37,w38],[w104,w135,w0,w1,w5],[w137,w0,w4,w37,w38],[w138,w139,w4,w1,w38],[w140,w138,w2,w4,w1],[w2,w4,w141,w37,w38],[w104,w135,w2,w4,w37],[w139,w142,w37,w38],[w2,w143,w37,w38],[w140,w2,w142,w37],[w144,w4,w145,w37,w38],[w139,w146,w4,w37,w38],[w147,w140,w2,w4,w37],[w139,w4,w1,w148,w38],[w139,w4,w1,w149,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 1) (nx := s28_x_3) (decHints s28_P 35 [9818964861426271667,5814344154329646512,267885013713522869,85]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4_1 : List (List Nat) := [[w140,w2,w4,w1,w148],[w139,w150,w4,w37,w38],[w139,w4,w151,w38],[w140,w2,w4,w151]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 1) (nx := s28_x_3) (decHints s28_P 4 [70112]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_d_4 : List (List Nat) := (s28_d_4_0 ++ s28_d_4_1)
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append s28_l_4_0 s28_l_4_1)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 20 = s28_d_4.length := rfl
def s28_d_5_0 : List (List Nat) := [[w0,w2,w4,w152,w37,w38],[w0,w27,w1,w5,w38,w153],[w2,w4,w1,w37,w38,w153],[w25,w2,w4,w1,w38,w153],[w2,w4,w1,w5,w38,w153],[w154,w2,w4,w1,w37,w38],[w154,w25,w2,w4,w1,w38],[w155,w0,w27,w1,w5,w38],[w156,w0,w1,w5,w38],[w157,w0,w1,w5,w38],[w104,w0,w1,w13,w5,w38],[w0,w2,w13,w37,w38],[w137,w0,w4,w1,w5,w38],[w158,w0,w4,w1,w5,w38],[w0,w1,w5,w38,w159,w111],[w104,w0,w1,w5,w38,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 20) (nx := s28_x_4) (decHints s28_P 69 [7349893283935838688,4613480448704912902,17650129951940612,3766328736845138048,361137960319682796]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w104,w0,w4,w1,w37,w38],[w104,w25,w0,w4,w1,w38],[w138,w2,w4,w1,w5,w38],[w0,w2,w4,w1,w5,w160],[w140,w0,w2,w4,w1,w5],[w161,w2,w4,w1,w37,w38],[w138,w2,w4,w1,w37,w38],[w0,w139,w4,w1,w37,w38],[w0,w2,w4,w37,w38,w162],[w0,w2,w4,w1,w160,w37],[w140,w0,w2,w4,w1,w37],[w163,w2,w4,w1,w5,w38],[w164,w2,w4,w1,w5,w38],[w165,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w166],[w2,w4,w1,w141,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 20) (nx := s28_x_4) (decHints s28_P 60 [2237447910743300147,12693695653353361905,13098749756300265608,5850181517449036089,48282414703806476]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_2 : List (List Nat) := [[w104,w2,w4,w13,w37,w38],[w104,w135,w2,w4,w1,w5],[w137,w2,w4,w37,w38],[w2,w142,w37,w38],[w2,w167,w4,w37,w38],[w10,w139,w4,w37,w38],[w10,w2,w19,w37,w38],[w140,w10,w2,w4,w37],[w2,w4,w1,w5,w38,w168],[w18,w4,w1,w5,w38,w168],[w169,w2,w170,w1,w5,w38],[w171,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w172,w38],[w173,w4,w1,w5,w38,w159],[w174,w4,w1,w5,w38,w159],[w174,w2,w4,w1,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_2 : LevelN true s28_T 5 s28_d_5_2 := levelStep_fast (nl := 20) (nx := s28_x_4) (decHints s28_P 117 [3459554719822033347,15353052609240891667,16392035981725663505,17428948296503336533,1536028004683313953,265994952537771009,1383503340418228480,5968695792179232531,229143795231422801,4099]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_3 : List (List Nat) := [[w25,w174,w2,w4,w1,w38],[w104,w2,w4,w175,w37,w38],[w2,w4,w1,w5,w148,w38],[w104,w98,w2,w1,w5,w38],[w104,w140,w2,w4,w1,w5],[w176,w2,w4,w1,w37,w38],[w2,w4,w1,w148,w37,w38],[w104,w139,w4,w1,w37,w38],[w104,w2,w19,w1,w37,w38],[w104,w98,w2,w1,w37,w38],[w104,w140,w2,w4,w1,w37],[w2,w4,w1,w5,w38,w177],[w139,w4,w1,w5,w38,w177],[w2,w4,w37,w38,w178],[w176,w140,w2,w4,w1,w5],[w140,w179,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_3 : LevelN true s28_T 5 s28_d_5_3 := levelStep_fast (nl := 20) (nx := s28_x_4) (decHints s28_P 49 [4410079708349206576,1500104855285182752,3688729849319346439,18628634345489]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_4 : List (List Nat) := [[w180,w2,w4,w1,w37,w38],[w2,w4,w1,w37,w38,w177],[w161,w139,w4,w1,w37,w38],[w180,w2,w19,w1,w37,w38],[w139,w4,w1,w37,w38,w177],[w176,w139,w4,w1,w37,w38],[w181,w139,w4,w37,w38],[w2,w4,w151,w37,w38],[w181,w140,w2,w4,w37],[w179,w2,w4,w1,w37,w38],[w176,w140,w2,w4,w1,w37],[w140,w179,w2,w4,w1,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5_4 : LevelN true s28_T 5 s28_d_5_4 := levelStep_fast (nl := 20) (nx := s28_x_4) (decHints s28_P 79 [9838987502047768641,554184006791400305,13907117715200449552,1301541485530001417,1536490057610105106,5859452568642393420]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := ((s28_d_5_0 ++ s28_d_5_1) ++ (s28_d_5_2 ++ (s28_d_5_3 ++ s28_d_5_4)))
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append (LevelN_append s28_l_5_0 s28_l_5_1) (LevelN_append s28_l_5_2 (LevelN_append s28_l_5_3 s28_l_5_4)))
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 76 = s28_d_5.length := by decide +kernel
def s28_d_6_0 : List (List Nat) := [[w0,w2,w4,w1,w152,w5,w38],[w0,w2,w4,w1,w5,w182,w38],[w0,w2,w4,w1,w5,w38,w153],[w2,w4,w1,w5,w38,w153],[w154,w2,w4,w1,w5,w38],[w155,w0,w2,w4,w1,w5,w38],[w0,w27,w1,w5,w38],[w0,w2,w1,w13,w5,w38],[w47,w0,w4,w1,w5,w38],[w0,w2,w1,w5,w38,w111],[w104,w0,w4,w1,w5,w38],[w0,w2,w4,w1,w5,w37,w38],[w0,w2,w4,w1,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 266 [4761530763793924112,3904731607197564979,13741330213955974752,76629780553859343,3675424077624254738,2180551924168967760,560100315100898486,13474823101635224718,32637095716335664,2252074694860848,4563609874235399688,8084014568259680056,3690228424584218419,7761204525138200710,7066464602413230916,4856079991315667985,15123105532241734988,216178949340774679,13852140131282263808,415468333330329610,7309]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w25,w0,w2,w4,w1,w38],[w0,w2,w4,w1,w5,w38,w162],[w183,w0,w2,w4,w1,w5,w38],[w0,w2,w4,w1,w5,w38,w105],[w88,w0,w2,w4,w1,w5,w38],[w157,w2,w4,w1,w5,w38],[w0,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w184],[w104,w7,w4,w1,w5,w38],[w2,w4,w1,w185,w38],[w12,w2,w4,w1,w38],[w186,w2,w4,w1,w5,w38],[w104,w2,w4,w1,w13,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 218 [13064382885904269890,3462619264953899711,6666312632692120383,17372108923188154833,3892818783867266096,163292732955156550,16154939848506458880,13511168707675172,7147219430119178304,73025371287609446,306248281018802977,6044285904959636992,568049565125763102,7927212762568983778,216225929128911666,13548722979264135264,725]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_2 : List (List Nat) := [[w2,w4,w36,w37,w38],[w137,w2,w4,w1,w5,w38],[w2,w142,w1,w5,w38],[w14,w4,w1,w5,w38],[w2,w4,w1,w187,w38],[w2,w55,w4,w1,w38],[w10,w2,w4,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_2 : LevelN true s28_T 6 s28_d_6_2 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 127 [6044176909022015984,5556881189262148087,4764252273559748112,15279938723577069604,16365588670281162244,18303161453052690433,215611908744012548,2171266213394384867,2175766789870201312,441071511312397792,16383310257259405392,433395029]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_3 : List (List Nat) := [[w2,w4,w188,w5,w38],[w60,w2,w4,w5,w38],[w2,w4,w1,w5,w38,w189],[w18,w2,w4,w1,w5,w38],[w18,w4,w1,w5,w38],[w190,w2,w1,w5,w38],[w191,w2,w4,w1,w5,w23,w38],[w104,w2,w4,w1,w5,w23,w38],[w192,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_3 : LevelN true s28_T 6 s28_d_6_3 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 200 [2315483802383695924,2441828553856386082,2476418915779093010,2171262915458376224,2175309118739194339,9574778680643626,3762026379240284177,3752699587452998676,17762467698846864451,3755496602517758833,16455593675861341233,3828374419808460337,2307782492796912115,6774051701807855106,2378184774981518052,94]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_4 : List (List Nat) := [[w104,w2,w4,w1,w5,w38],[w194,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w159,w111],[w104,w2,w4,w1,w5,w38,w111],[w173,w2,w4,w1,w5,w38],[w174,w2,w4,w1,w5,w38],[w104,w2,w4,w1,w175,w5,w38],[w104,w2,w4,w1,w5,w195,w38],[w104,w2,w4,w1,w5,w37,w38],[w104,w2,w4,w1,w37,w38],[w104,w25,w2,w4,w1,w38],[w104,w2,w4,w1,w5,w38,w105],[w2,w196,w1,w5,w38],[w43,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_4 : LevelN true s28_T 6 s28_d_6_4 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 243 [6918166889883710981,2310634682587471952,17671067578644050449,4553192116752175248,229739683313102959,8300241522376442128,360382955380601655,11670621256571494417,2398746248519550198,15422209622993342977,17348414668705355082,10398204975648928,846677077065203915,4912535512091262495,12701242703887380562,18304357327056143629,3683460573140476931,5766053595590951728,3842448244128764387]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_5 : List (List Nat) := [[w43,w4,w1,w5,w38],[w25,w2,w4,w1,w38],[w139,w2,w4,w1,w5,w38],[w139,w4,w1,w5,w38],[w98,w2,w1,w5,w38],[w25,w2,w4,w37,w38],[w181,w2,w4,w5,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_5 : LevelN true s28_T 6 s28_d_6_5 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 213 [6477054026140504547,9088795242394768179,6922560522736901664,5921672759634822707,19226093347495983,8897811043531292676,17559535021273125126,12948993795458053650,1445673158489176935,15983806270772601620,16365539205998041808,17087223106736620065,4630830720263143970,144167981299937584,1256523950076207616,1536037883458093335,1]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_6 : List (List Nat) := [[w2,w4,w1,w5,w160],[w140,w2,w4,w1,w5,w38],[w140,w2,w4,w1,w5],[w139,w2,w4,w1,w37,w38],[w139,w4,w1,w37,w38],[w98,w2,w1,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_6 : LevelN true s28_T 6 s28_d_6_6 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 190 [1289540294381866060,438307208582784350,5764627323376842336,1528113034329411858,3441024571269010766,13361431194968961715,373573906065252754,17031705797364556033,1154943506509072560,4616472248898007040,1172335275270934785,3428070203629694993,4268873750492021690,18230870432187502475,1662165895100183777,17356261504204239731,21980466122055088]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_7 : List (List Nat) := [[w2,w4,w37,w38,w162],[w181,w2,w4,w37,w38],[w2,w4,w1,w160,w37],[w140,w2,w4,w1,w37,w38],[w140,w2,w4,w1,w37],[w2,w4,w1,w37,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_7 : LevelN true s28_T 6 s28_d_6_7 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 180 [1175528567498371164,1238791048790016256,15056343039135088147,1958913972110229760,904396758144931697,16541179256908071471,3386931311122152978,2454743646884553980,1519346489431810384,1157236956165253969,5755874781569291601,5972055618456040120,10240955952701084097,982970073014685,1153522066479321873,4067328]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_8 : List (List Nat) := [[w2,w4,w1,w5,w38,w178],[w25,w2,w4,w1,w38,w178],[w2,w4,w1,w197,w38],[w198,w2,w4,w1,w38],[w2,w4,w1,w199,w38],[w2,w4,w1,w200,w38],[w201,w2,w4,w1,w5,w38],[w2,w4,w5,w202,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_8 : LevelN true s28_T 6 s28_d_6_8 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 152 [77175623396819972,15069643853862674689,1233476400542196270,16509651081796653072,16302485293582396929,503842286506140167,4472602345349206497,2441828570987636192,3701978556562334210,1153029119862251014,16311547339808440400,16222565289750060593,3]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_9 : List (List Nat) := [[w203,w2,w4,w5,w38],[w204,w2,w4,w1,w5,w38],[w205,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6_9 : LevelN true s28_T 6 s28_d_6_9 := levelStep_fast (nl := 76) (nx := s28_x_5) (decHints s28_P 74 [135774302028047840,3703104456472257054,1468210871651012870,76670278339486180,4991186056473879618,65]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_d_6 : List (List Nat) := (((s28_d_6_0 ++ s28_d_6_1) ++ (s28_d_6_2 ++ (s28_d_6_3 ++ s28_d_6_4))) ++ ((s28_d_6_5 ++ s28_d_6_6) ++ (s28_d_6_7 ++ (s28_d_6_8 ++ s28_d_6_9))))
set_option maxRecDepth 16384 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append (LevelN_append (LevelN_append s28_l_6_0 s28_l_6_1) (LevelN_append s28_l_6_2 (LevelN_append s28_l_6_3 s28_l_6_4))) (LevelN_append (LevelN_append s28_l_6_5 s28_l_6_6) (LevelN_append s28_l_6_7 (LevelN_append s28_l_6_8 s28_l_6_9))))
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 87 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := [[w0,w2,w4,w1,w5,w38],[w2,w4,w27,w1,w5,w38],[w3,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 185 [12844267654913852211,12805699578655675924,17765922751316057,13120094447520137324,4842566576595808267,633530058566779748,15802203564253704436,16442082600963191552,5773685091685375537,343172854584033280,3621425319144264494,16154939849398512947,4644111717459050561,517971265402979124,224218083380]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := [[w8,w2,w4,w1,w5,w38],[w2,w4,w1,w36,w5,w38],[w47,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 122 [13907152897155544032,5764695487268658703,16149437747027814880,2236597966976663879,16165142500372327941,5773685091685375043,5031495131582464,4538852721287216,4689379700592607248,1379890386549]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_2 : List (List Nat) := [[w10,w2,w4,w1,w5,w38],[w32,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_2 : LevelN true s28_T 7 s28_d_7_2 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 158 [216209009641976544,8210658073433342494,3472345545350074368,2458461685937078398,2508819603667493412,4981583530771476510,3323696107586061315,2458457293376717828,170575906330386986,2234423294594785282,4260226040754806540,4757136022209445199,553782366274]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_3 : List (List Nat) := [[w34,w2,w4,w1,w5,w38],[w35,w2,w4,w1,w5,w38],[w191,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w38,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_3 : LevelN true s28_T 7 s28_d_7_3 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 226 [4917935480043029026,289431129890762241,1369164938966213166,297259717630247968,2603678865580892417,2590662709457592882,3977210764114285090,2460973234467824158,3842980010182973207,2594096565318907189,4818957566721922325,15277705273285804096,5787217902966821993,5251298183479317588,16200275101752554782,2305878323509583922,127040]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_4 : List (List Nat) := [[w104,w2,w4,w1,w5,w38],[w39,w2,w4,w1,w5,w38],[w2,w4,w56,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_4 : LevelN true s28_T 7 s28_d_7_4 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 174 [1678087579985237,1590156751663405583,2163927259853881380,4641188466079892484,13667586397489620751,16380774869065845824,4255868607490318081,3615882733423767582,16365608131819070291,16149400174273573723,135703933252280865,2171262932844945950,2387520033485103587,8481496031568162]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_5 : List (List Nat) := [[w2,w4,w1,w5,w37,w38],[w2,w4,w1,w37,w38],[w96,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_5 : LevelN true s28_T 7 s28_d_7_5 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 211 [4614540351686848684,76562495311908897,3464165361380974352,5040006208075010978,2536357128725270835,76598773590130720,2169082545147223055,13913923150772524533,7347656877385189128,1156246803025299759,8149931573458770015,1215071490684705327,18171760679446442237,9613030221283810,2873384524534833393,3828959083830837760,2305860610023236149,289]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_6 : List (List Nat) := [[w25,w2,w4,w1,w5,w38],[w25,w2,w4,w1,w38],[w2,w4,w206,w1,w5,w38],[w2,w4,w1,w5,w38,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_6 : LevelN true s28_T 7 s28_d_7_6 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 215 [3612504973824360994,4631145361497268514,18087121434845920,2458457573085552691,1306624503336256018,18284951153538109986,3315510309162447584,239521255445810181,1674783821062340865,963506446559995249,2163238554424439326,1158234826836955477,1224980266960834640,220978837933334032,16213046624045224209,287379751]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_7 : List (List Nat) := [[w181,w2,w4,w1,w5,w38],[w183,w2,w4,w1,w5,w38],[w2,w4,w1,w80,w5,w38],[w2,w4,w1,w5,w38,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_7 : LevelN true s28_T 7 s28_d_7_7 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 224 [17365917410976086240,3449774908616335605,1135170989397053808,2162028696839749133,16223919901227685617,3316627003567956257,5899998155147378945,1513228166779441182,16446622609634092062,2176331750167420465,16304985592267149858,2390885101493953105,4774168837294776914,1226200592766944548,3922412225745203460,1301841777828001521,16222619109698900030,8738]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_8 : List (List Nat) := [[w207,w2,w4,w1,w5,w38],[w88,w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_8 : LevelN true s28_T 7 s28_d_7_8 := levelStep_fast (nl := 87) (nx := s28_x_6) (decHints s28_P 121 [3612504973824360994,2730328036001059362,2458457293829825566,1248590124378563114,8003427677231973380,5598574743456190489,3550319903284216131,1301841787020849713,22046384686]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_d_7 : List (List Nat) := (((s28_d_7_0 ++ s28_d_7_1) ++ (s28_d_7_2 ++ s28_d_7_3)) ++ ((s28_d_7_4 ++ s28_d_7_5) ++ (s28_d_7_6 ++ (s28_d_7_7 ++ s28_d_7_8))))
set_option maxRecDepth 16384 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append (LevelN_append (LevelN_append s28_l_7_0 s28_l_7_1) (LevelN_append s28_l_7_2 s28_l_7_3)) (LevelN_append (LevelN_append s28_l_7_4 s28_l_7_5) (LevelN_append s28_l_7_6 (LevelN_append s28_l_7_7 s28_l_7_8))))
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 29 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 29) (nx := s28_x_7) (decHints s28_P 42 [15686529748868746075,17363851331584312003,1103657563244445727,4333580011664291286,18193818245463264107,861042637626604]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 8614665359293509760
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (71777214294589695,5,[2,0,1,4],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (187647121205930,4,[1,3,2],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(71777214294589695,5,[2,0,1,4],false),(12297829382473034410,5,[1,3,2,4],false),(4919131752989213764,3,[2,3,4],false),(225176545447116,4,[0,3,2],false),(723401728380766730,4,[1,3,4],false),(3689348814741910323,4,[0,2,4,3],false),(187647121205930,4,[1,3,2],false),(264913582878960,4,[0,1,3],false),(17361376567555522560,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[]),(5,[]),(6,[]),(7,[]),(0,[(1,0,3)]),(8,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[7,13,14,16,18,19,25,26,28],[0,3,4,5,6,8,9,15,17,20,27])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,8192,16384,65536,262144,524288,33554432,67108864,268435456]
def s29_QM : List Nat := [1,8,16,32,64,256,512,32768,131072,1048576,134217728]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 11 11 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,4,1,8,5,6,7,0,2,13,14,11,12,9,15,16],[17,10]]
def s29_d_5 : List (List Nat) := [[w2,w4,w1,w5,w182,w38],[w0,w2,w1,w5,w182,w38],[w34,w0,w1,w5,w38],[w24,w2,w4,w1,w5,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 18 [8646948740961306407,481]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 4 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w2,w4,w1,w5,w38],[w0,w2,w1,w5,w38],[w3,w2,w1,w5,w38],[w34,w2,w4,w1,w5,w38],[w24,w2,w4,w1,w5,w38],[w2,w4,w1,w5,w162],[w183,w2,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 4) (nx := s29_x_5) (decHints s29_P 177 [2441026912687039008,8074973958000214050,1977609239485669456,2491302110323695733,7350157239402962464,1153451049007194144,6927132252397782240,2674595167052857862,18106620369241218,1165890991849279648,1373932344897569456,1360113339349336081,33079307407840]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 7 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 7) (nx := s29_x_6) (decHints s29_P 41 [3036588475060198155,1360151975882204704,318354452479411219]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 9187291564928389376
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18374966859414961920,7,[4,2,1,0],true) := mkSlice (w := 8) s30_B s18_B s18_L (by decide +kernel)
def s30_Z : List SliceD := [(18374966859414961920,7,[4,2,1,0],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[8,14,15,16,19,21,22,25],[0,6,7,9,10,23])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [256,16384,32768,65536,524288,2097152,4194304,33554432]
def s30_QM : List Nat := [1,64,128,512,1024,8388608]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 63 8 6 64 4467856773185 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_7 : List (List Nat) := [[w2,w4,w1,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [110560]) s30_cfg (LevelN_nil true s30_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def stop_T : Nat := 4334992718138236296
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,33,37),(3,0,8),(4,8,24),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297641735351828480,4,[2,5,1],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (57421771435671756,4,[4,2,5,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829379609722880,4,[4,1,2],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,5,1,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,2,5,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,1,2,3],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (93823560602965,6,[5,1,2,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,2,0,3],false) := mkSlice (w := 34) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (71777214277877760,6,[4,1,2,0],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (56294136361779,5,[0,5,2,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17294086455919964160,6,[1,5,0,4],true) := mkSlice (w := 12) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,2,0,3],false) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395256390660915,7,[4,2,0,3,1],false) := mkEqSlice (src := 1) (dst := 5) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (65535,3,[0,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71776119077928960,5,[2,5,1,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (264913582878960,6,[0,1,5,3],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914691236517205,9,[4,5,2,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,1,0,3],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3472328296227680304,4,[4,0,3,5],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47851476196393130,5,[4,2,5,1],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374966859414961920,8,[1,2,5,0,4],true) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (67555025218437360,6,[4,1,5,0],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,1,5,3],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,2,5,1],false) := mkSlice (w := 9) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,0,3],false) := mkSlice (w := 6) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14106333703424951235,7,[4,5,0,3,1],false) := mkEqSlice (src := 1) (dst := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (252645135,4,[4,0,3,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1095216660735,5,[2,5,0,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (281470681808895,8,[5,0,2,3,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17361641481138401520,9,[4,0,1,5,3],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (6124988953138320640,7,[1,2,5,4],true) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (281470681743360,5,[0,3,1,2],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,1,5],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361393124654452495,9,[2,5,0,3,1],false) := mkEqSlice (src := 2) (dst := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (18446462598732906495,8,[4,2,0,1,3],false) := mkEqSlice (src := 4) (dst := 5) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (14757226376558555955,8,[5,2,0,1,3],false) := mkEqSlice (src := 1) (dst := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (11068046444225730969,8,[4,5,2,3,0],false) := mkEqSlice (src := 0) (dst := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17361641477348724495,9,[4,0,1,2,3],false) := mkEqSlice (src := 2) (dst := 5) stop_B s27_B s27_L (by decide +kernel)
def stop_Z : List SliceD := [(12297641735351828480,4,[2,5,1],false),(57421771435671756,4,[4,2,5,0],false),(12297829379609722880,4,[4,1,2],false),(6148820867675914240,5,[2,5,1,3],false),(4919131752989213764,4,[4,2,5,3],false),(6148914689804861440,6,[4,1,2,3],false),(93823560602965,6,[5,1,2,3],false),(14757395255531667456,4,[4,2,0,3],false),(71777214277877760,6,[4,1,2,0],false),(56294136361779,5,[0,5,2,3],false),(17294086455919964160,6,[1,5,0,4],true),(18446462598732840960,5,[1,2,0,3],false),(14757395256390660915,7,[4,2,0,3,1],false),(65535,3,[0,1,3],false),(71776119077928960,5,[2,5,1,0],false),(264913582878960,6,[0,1,5,3],false),(6148914691236517205,9,[4,5,2,1,3],false),(17361641477096079360,4,[4,1,0,3],false),(3472328296227680304,4,[4,0,3,5],false),(47851476196393130,5,[4,2,5,1],false),(18374966859414961920,8,[1,2,5,0,4],true),(67555025218437360,6,[4,1,5,0],false),(5787213827046133840,6,[4,1,5,3],false),(12249977906276641280,5,[4,2,5,1],false),(13889313184910721216,4,[4,5,0,3],false),(14106333703424951235,7,[4,5,0,3,1],false),(252645135,4,[4,0,3,1],false),(1095216660735,5,[2,5,0,1],false),(281470681808895,8,[5,0,2,3,1],false),(17361641481138401520,9,[4,0,1,5,3],false),(6124988953138320640,7,[1,2,5,4],true),(281470681743360,5,[0,3,1,2],false),(11574427654092267680,4,[4,1,5],false),(17361393124654452495,9,[2,5,0,3,1],false),(18446462598732906495,8,[4,2,0,1,3],false),(14757226376558555955,8,[5,2,0,1,3],false),(11068046444225730969,8,[4,5,2,3,0],false),(17361641477348724495,9,[4,0,1,2,3],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,1,2)]),(2,[]),(3,[(0,0,1)]),(4,[(0,1,2)]),(5,[(0,0,2),(3,4,1)]),(6,[(0,0,2),(2,0,1)]),(7,[]),(8,[(3,0,1)]),(9,[(0,1,2)]),(9,[(2,1,2)]),(5,[(3,0,1)]),(10,[(3,0,1),(1,4,3)]),(5,[(0,1,3),(3,0,1)]),(11,[]),(12,[(3,1,4)]),(13,[]),(14,[(0,0,1)]),(15,[(1,0,3),(1,0,2)]),(2,[(0,0,1)]),(16,[(0,1,2),(2,1,3)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(5,[(0,1,2),(3,4,3)]),(16,[(0,1,2)]),(17,[(1,2,3)]),(18,[]),(19,[(0,1,2)]),(20,[(0,1,2)]),(8,[]),(21,[(0,1,2),(3,4,3)]),(22,[(0,1,2),(3,4,3)]),(7,[(1,2,3)]),(19,[(3,0,3),(0,1,2)]),(23,[(0,1,2),(3,0,3)]),(8,[(0,1,2),(1,1,2)]),(24,[]),(25,[(3,1,4),(1,5,0)]),(17,[]),(26,[]),(5,[]),(22,[(2,2,3)]),(22,[(0,2,3)]),(27,[(0,0,1)]),(6,[(0,0,2),(1,0,1)]),(14,[(0,0,1),(0,4,3)]),(14,[(0,0,1),(3,4,3)]),(5,[(3,1,2)]),(23,[(0,1,2)]),(21,[(0,1,2)]),(28,[(0,0,2),(1,0,4)]),(28,[(0,0,2)]),(29,[]),(11,[(1,2,3)]),(29,[(1,2,3),(3,2,3)]),(5,[(0,0,1)]),(8,[(0,0,1)]),(29,[(1,2,3)]),(28,[(0,0,2),(2,0,4)]),(12,[(0,1,4)]),(21,[(0,0,1)]),(15,[(1,0,2)]),(15,[(1,0,3)]),(15,[(3,0,3)]),(30,[(3,0,2),(0,1,2)]),(8,[(2,1,2)]),(10,[(3,0,1)]),(21,[(3,1,2)]),(5,[(0,1,2),(1,1,2)]),(19,[(3,0,2),(0,1,2)]),(16,[(0,1,2),(1,1,3)]),(24,[(1,2,3)]),(8,[(0,1,2),(3,4,3)]),(22,[(0,1,2)]),(22,[(0,1,2),(1,1,2)]),(30,[(2,2,3),(0,1,2)]),(8,[(0,1,2)]),(29,[(0,2,3),(1,2,3)]),(25,[(3,1,4)]),(21,[(2,1,2)]),(20,[(0,1,2),(1,0,2)]),(20,[(0,1,2),(3,0,2)]),(20,[(0,1,2),(2,2,4)]),(31,[]),(8,[(1,1,2),(0,4,3)]),(5,[(1,1,2),(0,4,3)]),(32,[]),(21,[(2,1,2),(1,4,0)]),(5,[(2,1,2),(1,4,0)]),(22,[(2,1,2),(1,4,0)]),(6,[(0,0,2)]),(22,[]),(6,[(0,0,2),(0,0,3)]),(28,[(0,0,2),(1,3,4)]),(33,[(0,0,1)]),(10,[(0,0,1)]),(22,[(3,1,2)]),(8,[(3,1,2)]),(8,[(0,0,1),(3,4,2)]),(22,[(2,1,2)]),(29,[(1,1,4),(2,2,3)]),(29,[(2,2,3)]),(34,[(0,0,1)]),(33,[(2,1,4),(0,0,1)]),(35,[(0,0,1),(2,0,3)]),(29,[(3,0,2),(2,0,3)]),(5,[(1,1,2)]),(29,[(2,2,3),(3,2,3)]),(29,[(0,2,3),(2,2,3)]),(29,[(3,2,3),(1,5,0)]),(29,[(2,0,3)]),(28,[(2,0,4),(1,5,1)]),(28,[]),(29,[(3,2,3),(3,5,0)]),(20,[(3,0,2),(3,5,4)]),(4,[]),(28,[(1,1,3),(2,0,4)]),(28,[(3,1,3),(2,0,4)]),(29,[(0,2,3),(1,5,1)]),(36,[(0,1,2)]),(29,[(1,1,3),(3,2,3)]),(29,[(1,1,4),(3,2,3)]),(29,[(3,1,4),(3,2,3)]),(29,[(1,0,1),(3,2,3)]),(29,[(0,2,3),(2,1,3)]),(8,[(1,1,2)]),(29,[(0,2,3),(1,3,4)]),(20,[(0,1,2),(1,2,4)]),(29,[(1,2,3),(0,1,3)]),(29,[(1,2,3),(2,5,1)]),(29,[(1,2,3),(1,1,4)]),(29,[(3,1,4),(1,2,3)]),(29,[(1,2,3),(0,3,4)]),(29,[(1,2,3),(3,0,3)]),(29,[(1,2,3),(0,0,3)]),(29,[(1,2,3),(2,5,0)]),(29,[(1,2,3),(1,5,4)]),(29,[(2,2,3),(1,5,1)]),(29,[(2,2,3),(3,1,3)]),(29,[(2,2,3),(1,5,0)]),(29,[(2,2,3),(3,5,0)]),(29,[(3,1,4),(2,2,3)]),(29,[(2,1,2),(1,5,3)]),(28,[(2,0,1),(0,0,2)]),(29,[(1,2,4),(2,5,3)]),(29,[(2,2,3),(0,0,3)]),(28,[(0,0,2),(0,0,3)]),(29,[(2,0,2),(1,5,3)]),(29,[(3,2,3),(1,5,1)]),(29,[(1,1,2),(0,5,3)]),(33,[(3,2,4),(0,0,1)]),(29,[(1,1,3),(0,2,3)]),(33,[(0,0,1),(1,2,3)]),(29,[(1,1,4),(0,2,3)]),(33,[(3,2,3),(0,0,1)]),(29,[(3,1,4),(0,2,3)]),(29,[(1,0,1),(0,2,3)]),(33,[(2,1,2),(0,0,1)]),(33,[(3,3,4),(0,0,1)]),(5,[(1,0,2)]),(34,[(2,0,3),(0,0,1)]),(20,[(1,2,3),(0,1,2)]),(16,[(0,1,2),(0,1,4)]),(30,[(0,0,2)]),(19,[]),(1,[]),(21,[(0,1,3)]),(8,[(0,1,3)]),(14,[]),(28,[(0,0,3),(1,5,1)]),(21,[(3,1,3)]),(8,[(3,1,3)]),(16,[(2,1,3),(0,5,4)]),(21,[(3,0,1)]),(16,[(0,3,4)]),(29,[(0,2,4),(1,5,1)]),(20,[(1,0,3)]),(28,[(0,3,4),(1,5,1)]),(16,[(0,3,4),(1,5,0)]),(16,[]),(29,[(0,2,4),(1,5,0)]),(28,[(0,3,4)]),(20,[]),(16,[(3,3,4),(1,5,0)]),(28,[(2,3,4)]),(29,[(3,2,4),(1,5,0)]),(16,[(1,0,3),(2,1,3)]),(20,[(1,0,4),(0,1,2)]),(9,[]),(16,[(1,0,3),(0,1,2)]),(29,[(1,0,2)]),(35,[]),(29,[(1,0,2),(3,0,3)]),(16,[(3,0,1),(1,0,3)]),(16,[(1,0,3),(0,5,1)]),(29,[(1,0,2),(0,5,3)]),(16,[(3,0,3),(3,5,1)]),(29,[(3,0,2),(3,5,3)]),(20,[(2,0,4),(3,5,2)]),(16,[(2,1,3),(3,0,3)]),(29,[(3,0,2),(3,2,3)]),(20,[(2,0,4),(0,1,2)]),(16,[(0,1,2),(3,0,3)]),(29,[(3,0,4),(3,0,2)]),(16,[(3,0,3),(3,0,4)]),(35,[(1,3,4)]),(20,[(2,0,4)]),(29,[(1,0,3),(3,0,2)]),(35,[(2,0,3)]),(16,[(0,1,3),(1,5,0)]),(29,[(3,2,3),(0,2,3)]),(16,[(0,1,3),(2,1,3)]),(20,[(0,0,2),(3,0,2)]),(12,[]),(29,[(0,2,3)]),(29,[(3,2,3)]),(16,[(2,1,3),(1,5,0)]),(20,[(3,0,2),(1,5,4)]),(28,[(2,0,4)]),(29,[(1,0,3)]),(29,[(1,3,4)]),(16,[(0,1,2),(3,0,1)]),(16,[(3,0,4),(1,5,3)]),(28,[(1,3,4)]),(29,[(3,0,4),(1,5,2)]),(20,[(3,0,4)]),(16,[(3,0,4),(3,5,3)]),(29,[(3,0,4),(3,5,2)]),(29,[(0,3,4),(1,5,1)]),(16,[(0,1,4)]),(16,[(0,1,4),(1,5,3)]),(28,[(0,0,3),(1,5,4)]),(29,[(0,3,4),(1,5,2)]),(29,[(0,3,4),(3,5,2)]),(16,[(0,1,4),(3,5,3)]),(16,[(0,1,4),(1,5,0)]),(29,[(0,3,4),(1,5,0)]),(28,[(0,0,3)]),(27,[]),(29,[(3,3,4),(1,5,2)]),(29,[(3,3,4),(3,5,2)]),(29,[(3,3,4),(1,5,0)]),(29,[(1,0,3),(0,5,2)]),(29,[(1,0,3),(2,5,2)]),(16,[(3,0,1),(1,5,3)]),(29,[(3,0,3),(1,5,2)]),(16,[(3,0,1),(3,5,3)]),(29,[(3,0,3),(3,5,2)]),(29,[(0,2,4)]),(16,[(3,3,4)]),(29,[(3,2,4)]),(16,[(1,0,3)]),(20,[(1,0,4)]),(34,[]),(16,[(3,0,3)]),(29,[(3,0,2)]),(16,[(0,1,3)]),(20,[(0,0,2)]),(37,[]),(16,[(2,1,3)]),(20,[(3,0,2)]),(16,[(3,0,4)]),(29,[(3,0,4)]),(29,[(0,3,4)]),(29,[(3,3,4)]),(16,[(3,0,1)]),(29,[(3,0,3)]),(20,[(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,8,11,12,14,15,19,23,26,30,31,35,37,38,39,42,44,46,47,51,53,58,59,60,61],[0,5,6,9,13,18,21,22,24,28,32,33,34,36,40,41,49,50,52,54,55,56,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,256,2048,4096,16384,32768,524288,8388608,67108864,1073741824,2147483648,34359738368,137438953472,274877906944,549755813888,4398046511104,17592186044416,70368744177664,140737488355328,2251799813685248,9007199254740992,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,32,64,512,8192,262144,2097152,4194304,16777216,268435456,4294967296,8589934592,17179869184,68719476736,1099511627776,2199023255552,562949953421312,1125899906842624,4503599627370496,18014398509481984,36028797018963968,72057594037927936,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 268 268 16777215 25 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,14,9,7,38,39,40,27,11,3,51,112,21,182,4,8],[24,1,2,47,49,17,52,28,16,0,6,22,50,83,54,20],[26,179,25,77,58,188,59,57,168,106,15,56,48,109,68,94],[70,101,12,23,43,66,67,79,55,32,65,215,36,64,76,213],[80,164,214,218,35,81,102,216,115,125,190,286,42,90,113,53],[19,189,191,202,271,278,97,174,275,281,82,276,280,282,306,322],[133,268,270,272,273,274,277,279,283,288,293,304,305,307,287,289],[290,297,298,303,351,427,491,95,105,107,259,5,10,296,310,317],[319,321,330,331,108,249,251,269,292,295,301,302,309,312,313,314],[44,327,350,352,372,383,411,428,471,114,139,196,219,221,254,256],[265,266,284,285,291,30,299,300,315,318,320,323,328,329,332,60],[62,63,335,375,382,407,410,417,418,419,425,432,433,492,497,93],[520,119,146,165,18,294,308,316,324,325,61,334,336,337,338,344],[345,346,347,348,349,354,69,358,361,362,366,370,376,384,385,389],[390,393,398,399,400,404,405,424,429,430,431,435,437,470,498,506],[135,194,217,228,229,311,326,341,343,353,355,356,359,360,363,365],[367,72,368,369,373,378,379,380,381,386,387]]
def stop_d_3 : List (List Nat) := [[w208,w4,w209,w210],[w208,w4,w209,w211],[w208,w4,w209,w212],[w213,w214,w33,w210]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w215,w2,w214,w5,w216],[w208,w2,w4,w209,w217],[w2,w4,w218,w209,w217],[w219,w4,w209,w33,w217],[w190,w209,w220,w5,w217],[w221,w222,w223,w209,w33],[w208,w222,w4,w209,w38],[w208,w224,w214,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w218,w224,w214,w38,w225],[w4,w224,w209,w5,w210],[w226,w224,w214,w5,w38],[w226,w4,w209,w227,w38],[w213,w214,w227,w38,w228],[w229,w4,w224,w209,w5],[w208,w4,w209,w230,w38],[w26,w213,w231,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 3 [7072747]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w213,w231,w5,w38,w228],[w232,w2,w213,w231,w38],[w213,w214,w230,w33,w38],[w233,w213,w4,w230,w38],[w234,w4,w209,w33,w38],[w235,w208,w4,w209,w159],[w235,w213,w214,w33,w159],[w236,w4,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 4 [159083371]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w208,w226,w4,w209,w38],[w208,w213,w214,w38,w228],[w234,w208,w4,w209,w38],[w237,w208,w4,w209,w38],[w238,w208,w4,w209,w38],[w213,w4,w209,w33,w210],[w226,w213,w214,w33,w38],[w239,w4,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 7 [2261650025627317807,37369]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w226,w4,w209,w33,w210],[w226,w240,w4,w209,w33],[w226,w170,w209,w33,w38],[w190,w226,w209,w33,w38],[w241,w213,w33,w38,w228],[w213,w231,w33,w38,w228],[w238,w213,w214,w33,w38],[w233,w190,w213,w38,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 4 [113163961]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w213,w4,w209,w33,w212],[w208,w242,w4,w209,w38],[w208,w2,w4,w209,w243],[w208,w244,w4,w209,w38],[w208,w2,w4,w209,w245],[w208,w246,w4,w209,w38],[w242,w213,w214,w33,w38],[w2,w213,w214,w33,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 3 [62337003]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w247,w2,w213,w231,w38],[w246,w213,w214,w33,w38],[w2,w4,w218,w209,w243],[w26,w2,w213,w214,w243],[w2,w4,w209,w248,w210],[w2,w213,w214,w5,w210],[w229,w2,w213,w214,w5],[w234,w4,w209,w249,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 4 [2569005931]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w234,w4,w209,w5,w211],[w237,w209,w231,w33,w38],[w237,w209,w250,w33,w38],[w221,w4,w209,w33,w212],[w221,w237,w209,w33,w212],[w221,w237,w251,w209,w33],[w4,w252,w209,w230,w38],[w4,w253,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 5 [1078119649177]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w170,w254,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 65 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w190,w2,w209,w5,w38,w255],[w215,w2,w4,w209,w5,w216],[w222,w4,w209,w5,w33,w217],[w2,w4,w209,w256,w5,w217],[w2,w4,w224,w209,w5,w217],[w4,w224,w209,w5,w217],[w2,w213,w4,w209,w33,w217],[w26,w2,w213,w4,w209,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 21 [13741804001782620915,17563000519967985454,15987329906]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w2,w4,w209,w248,w217],[w2,w219,w4,w209,w5,w217],[w257,w4,w209,w220,w33,w217],[w2,w258,w4,w209,w5,w217],[w257,w2,w170,w209,w5,w217],[w2,w4,w209,w259,w33,w217],[w2,w258,w4,w209,w33,w217],[w221,w257,w2,w209,w33,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 20 [10516606056039377899,13298769236440337277,245428]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w257,w2,w170,w209,w33,w217],[w26,w2,w4,w209,w259,w217],[w221,w257,w26,w2,w209,w217],[w215,w2,w4,w209,w5,w217],[w221,w215,w2,w209,w5,w217],[w221,w257,w2,w209,w5,w216],[w2,w260,w4,w209,w5,w217],[w4,w27,w209,w220,w5,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 9 [1358957872330891243,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w261,w2,w4,w209,w5,w217],[w4,w209,w220,w5,w33,w217],[w2,w170,w209,w5,w217],[w190,w2,w209,w5,w217],[w233,w2,w4,w209,w5,w217],[w221,w2,w4,w209,w33,w217],[w221,w26,w2,w4,w209,w217],[w2,w262,w4,w209,w5,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 28 [12836583541083669745,16999746652052008638,358323115240483709,235]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w263,w2,w4,w209,w5,w217],[w264,w2,w4,w209,w5,w217],[w2,w4,w209,w5,w265],[w2,w266,w4,w209,w5,w217],[w222,w223,w4,w209,w5,w33],[w222,w223,w4,w209,w1,w33],[w222,w223,w4,w209,w33],[w221,w2,w222,w223,w209,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 20 [13813502742837583544,3403431845555663075,39447122425]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w2,w258,w223,w4,w209,w33],[w257,w223,w4,w209,w220,w33],[w221,w257,w2,w223,w209,w33],[w257,w2,w170,w223,w209,w33],[w221,w257,w26,w2,w223,w209],[w2,w258,w223,w4,w209,w5],[w2,w260,w223,w4,w209,w5],[w267,w257,w2,w4,w209,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [1291215848859039851]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w222,w213,w4,w209,w33,w38],[w257,w208,w2,w4,w209,w38],[w257,w2,w209,w231,w5,w38],[w257,w209,w214,w33,w38,w159],[w257,w2,w209,w231,w33,w38],[w2,w222,w4,w209,w5,w268],[w269,w2,w4,w209,w5,w268],[w257,w2,w4,w209,w33,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 14 [5738416856209509499,2791791937173180]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w257,w26,w2,w4,w209,w268],[w221,w222,w4,w209,w33,w38],[w221,w2,w4,w209,w5,w270],[w221,w257,w27,w209,w33,w38],[w271,w221,w257,w2,w209,w5],[w257,w215,w2,w209,w5,w268],[w221,w215,w2,w209,w5,w216],[w221,w215,w2,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 12 [2328098016817627577,62764591]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w221,w215,w26,w2,w209,w38],[w257,w215,w2,w209,w5,w216],[w221,w257,w262,w209,w33,w38],[w221,w257,w2,w209,w33,w268],[w221,w257,w26,w2,w209,w268],[w221,w257,w2,w209,w272,w33],[w221,w257,w26,w2,w209,w272],[w221,w257,w222,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 4 [2466230843]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w257,w2,w209,w250,w5,w38],[w273,w257,w2,w209,w33,w38],[w257,w2,w209,w250,w33,w38],[w221,w257,w209,w33,w38,w159],[w208,w4,w224,w209,w38,w225],[w274,w4,w224,w209,w33,w38],[w213,w224,w214,w33,w38,w225],[w4,w218,w224,w209,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [8994249987279626235,47]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w274,w26,w4,w224,w209,w38],[w26,w213,w224,w214,w38,w225],[w226,w4,w224,w209,w5,w38],[w213,w224,w214,w5,w38,w228],[w213,w4,w209,w227,w38,w228],[w2,w4,w224,w209,w5,w243],[w2,w213,w214,w227,w38,w225],[w4,w224,w209,w5,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 18 [2288666574710648811,1074973810396828410,368537163083691]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w274,w4,w224,w209,w227,w38],[w275,w274,w4,w224,w209,w38],[w241,w224,w214,w5,w38,w225],[w213,w224,w214,w227,w38,w225],[w275,w213,w224,w214,w38,w225],[w232,w213,w224,w214,w5,w38],[w276,w4,w224,w209,w5,w38],[w277,w4,w224,w209,w5,w278]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 11 [17379340340513467259,2071863042]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w279,w241,w214,w5,w38,w225],[w208,w4,w27,w209,w38,w225],[w208,w4,w209,w220,w38,w225],[w274,w4,w209,w220,w33,w38],[w208,w2,w4,w209,w280,w38],[w2,w213,w231,w5,w38,w225],[w2,w213,w214,w280,w33,w38],[w233,w2,w213,w4,w280,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 13 [18243839069879373148,57196556255260534]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w213,w4,w209,w230,w33,w38],[w208,w4,w209,w38,w159,w225],[w274,w4,w209,w33,w38,w159],[w213,w214,w33,w38,w159,w225],[w235,w213,w4,w209,w33,w159],[w281,w4,w209,w33,w38,w228],[w208,w213,w4,w209,w38,w228],[w208,w4,w209,w33,w38,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 26 [3742525525390667643,17849952524553475135,8905578907956902723,12029729292640517455]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w208,w4,w209,w38,w228],[w226,w213,w4,w209,w33,w38],[w226,w4,w209,w33,w38],[w213,w214,w33,w38,w228],[w213,w170,w209,w33,w38,w228],[w190,w213,w209,w33,w38,w228],[w237,w213,w4,w209,w33,w38],[w213,w4,w282,w33,w38,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 58 [17369818955470273167,3421719723804429709,18315864463133103356,17854467188520153014,17505825436254879493,2250457842898683711,14393609391816820400,916747241249830839,16319596351355]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w233,w213,w4,w33,w38,w228],[w238,w213,w4,w209,w33,w38],[w221,w274,w2,w209,w33,w38],[w208,w274,w2,w4,w209,w38],[w208,w2,w213,w214,w38,w225],[w208,w2,w4,w209,w283,w38],[w284,w208,w2,w4,w209,w38],[w235,w208,w2,w4,w209,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 20 [17850574798585822076,2248687505144527140,3887274620481434365,1087]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w242,w213,w4,w209,w33,w38],[w2,w213,w4,w209,w33,w243],[w274,w2,w213,w214,w33,w38],[w241,w2,w4,w33,w38,w225],[w241,w2,w209,w33,w38,w225],[w274,w2,w209,w214,w33,w38],[w241,w2,w213,w33,w38,w225],[w241,w2,w214,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 17 [13396878419535010651,14906192688061560062,2084242423]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w2,w213,w231,w33,w38,w225],[w285,w2,w213,w33,w38,w225],[w2,w213,w214,w283,w33,w38],[w235,w2,w213,w214,w33,w38],[w2,w213,w286,w33,w38,w225],[w233,w190,w2,w213,w38,w225],[w2,w213,w287,w33,w38,w225],[w233,w2,w213,w4,w283,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 14 [5693103861918858543,17851937143039742964,52019]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w246,w213,w4,w209,w33,w38],[w274,w2,w4,w218,w209,w38],[w2,w213,w218,w214,w38,w225],[w221,w274,w26,w2,w209,w38],[w26,w2,w213,w4,w209,w243],[w274,w26,w2,w213,w214,w38],[w241,w26,w2,w4,w38,w225],[w241,w26,w2,w209,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 13 [3451714785471084923,382617925727282928]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w274,w26,w2,w209,w214,w38],[w288,w26,w213,w214,w38,w225],[w241,w26,w2,w213,w38,w225],[w241,w26,w2,w214,w38,w225],[w235,w26,w2,w213,w214,w38],[w235,w2,w213,w214,w5,w159],[w226,w2,w4,w209,w248,w38],[w2,w213,w214,w248,w38,w228]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 5 [5343832517721915]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w2,w213,w4,w209,w5,w210],[w226,w2,w213,w214,w5,w38],[w226,w2,w4,w209,w5,w210],[w226,w2,w240,w4,w209,w5],[w241,w2,w213,w5,w38,w228],[w238,w2,w213,w214,w5,w38],[w2,w213,w4,w209,w5,w212],[w241,w289,w2,w4,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 21 [17748593733672082223,17650107189336612708,18126849003373129791,55255565]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w241,w289,w2,w214,w5,w38],[w232,w2,w213,w214,w248,w38],[w290,w2,w213,w214,w5,w225],[w274,w291,w2,w4,w209,w38],[w291,w2,w213,w214,w38,w225],[w2,w4,w209,w248,w243],[w241,w2,w214,w248,w38,w225],[w290,w2,w213,w214,w248,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [415032091847298795]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w274,w2,w292,w4,w209,w38],[w2,w292,w213,w214,w38,w225],[w241,w293,w2,w214,w38,w225],[w2,w242,w213,w214,w5,w38],[w2,w213,w214,w5,w243],[w241,w2,w4,w5,w294,w225],[w241,w2,w209,w5,w294,w225],[w2,w213,w214,w5,w294,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 13 [8008040009360714619,146313204989]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w241,w2,w213,w5,w294,w225],[w232,w241,w2,w213,w5,w38],[w241,w2,w214,w5,w294,w225],[w241,w2,w295,w214,w5,w225],[w296,w241,w2,w5,w38,w225],[w235,w241,w2,w214,w5,w38],[w2,w213,w214,w5,w230,w38],[w213,w214,w5,w230,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 14 [13072544492160360671,7353509702486]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w2,w213,w276,w214,w5,w38],[w2,w213,w214,w5,w38,w297],[w2,w246,w213,w214,w5,w38],[w234,w2,w4,w209,w5,w38],[w234,w4,w209,w5,w230,w38],[w234,w4,w209,w5,w38],[w298,w213,w4,w5,w230,w38],[w229,w2,w213,w4,w209,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 25 [12033107001303379819,17329753501799787270,9051706890005614502,274347]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w2,w299,w276,w4,w209,w5],[w229,w2,w276,w4,w209,w5],[w300,w2,w213,w4,w209,w5],[w4,w209,w214,w230,w33,w38],[w235,w4,w209,w214,w33,w159],[w237,w209,w214,w33,w38],[w4,w209,w231,w33,w38,w228],[w238,w4,w209,w214,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 35 [2248624252608444369,4268281578971707312,12951947062135175936,13339907349894394815,1080506160054]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w2,w301,w209,w214,w33,w38],[w246,w4,w209,w214,w33,w38],[w26,w2,w301,w209,w214,w38],[w4,w209,w302,w5,w230,w38],[w303,w2,w4,w209,w5,w268],[w262,w4,w209,w272,w33,w225],[w2,w4,w209,w259,w33,w268],[w26,w2,w4,w209,w259,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [66283418635532667]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w2,w4,w209,w5,w304,w268],[w221,w4,w209,w5,w230,w268],[w2,w4,w282,w5,w268,w225],[w2,w4,w209,w5,w283,w268],[w2,w4,w209,w5,w305,w268],[w2,w4,w209,w272,w5,w304],[w221,w4,w209,w272,w5,w230],[w221,w4,w209,w230,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [14545132695323388891,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w4,w209,w250,w33,w38,w228],[w235,w221,w4,w209,w33,w159],[w221,w237,w4,w209,w33,w38],[w221,w237,w209,w33,w38],[w221,w4,w282,w33,w38,w228],[w238,w221,w4,w209,w33,w38],[w221,w2,w301,w209,w33,w38],[w221,w233,w2,w4,w283,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 34 [13814714160733354943,4259134467165109937,13814730077004332091,10763341420052813823,33532919737]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w221,w246,w4,w209,w33,w38],[w221,w26,w2,w301,w209,w38],[w221,w2,w4,w209,w5,w212],[w221,w237,w2,w209,w5,w212],[w221,w237,w2,w251,w209,w5],[w4,w209,w306,w5,w230,w38],[w221,w4,w282,w5,w230,w38],[w221,w298,w4,w5,w230,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 17 [357577695266838907,1004618303181664639,3792566226]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w300,w221,w2,w4,w209,w5],[w221,w2,w307,w308,w209,w5],[w300,w221,w2,w308,w209,w5],[w309,w4,w310,w209,w33,w225],[w309,w4,w301,w209,w33,w38],[w2,w4,w301,w209,w33,w311],[w26,w2,w4,w301,w209,w311],[w2,w4,w310,w301,w209,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 6 [261595116277839]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w26,w2,w4,w310,w301,w209],[w4,w301,w209,w220,w33,w38],[w2,w4,w252,w209,w280,w38],[w2,w170,w209,w5,w311,w225],[w312,w4,w209,w230,w33,w38],[w4,w252,w209,w33,w38,w228],[w2,w4,w252,w209,w283,w38],[w4,w301,w209,w33,w38,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 14 [13208912043122839387,8905674151818492378]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w235,w312,w4,w209,w33,w159],[w4,w254,w209,w33,w38],[w312,w170,w209,w33,w38,w228],[w238,w312,w4,w209,w33,w38],[w312,w246,w4,w209,w33,w38],[w2,w4,w253,w209,w5,w38],[w4,w253,w209,w5,w230,w38],[w4,w209,w313,w5,w230,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 33 [17854454445991508475,16976718489062206775,1133103630969189247,534806292559]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w4,w209,w314,w5,w230,w38],[w298,w315,w4,w209,w5,w38],[w316,w4,w209,w5,w230,w38],[w317,w2,w307,w4,w209,w5],[w300,w317,w2,w4,w209,w5],[w2,w318,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 65) (nx := stop_x_4) (decHints stop_P 8 [5623107797116]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16))))) ++ ((((stop_d_5_17 ++ stop_d_5_18) ++ (stop_d_5_19 ++ stop_d_5_20)) ++ ((stop_d_5_21 ++ stop_d_5_22) ++ (stop_d_5_23 ++ stop_d_5_24))) ++ (((stop_d_5_25 ++ stop_d_5_26) ++ (stop_d_5_27 ++ stop_d_5_28)) ++ ((stop_d_5_29 ++ stop_d_5_30) ++ (stop_d_5_31 ++ (stop_d_5_32 ++ stop_d_5_33))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_17 stop_l_5_18) (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append (LevelN_append stop_l_5_21 stop_l_5_22) (LevelN_append stop_l_5_23 stop_l_5_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_25 stop_l_5_26) (LevelN_append stop_l_5_27 stop_l_5_28)) (LevelN_append (LevelN_append stop_l_5_29 stop_l_5_30) (LevelN_append stop_l_5_31 (LevelN_append stop_l_5_32 stop_l_5_33))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 270 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w319,w2,w4,w209,w33,w38,w225],[w319,w26,w2,w4,w209,w38,w225],[w319,w289,w2,w4,w209,w5,w38],[w235,w319,w2,w4,w209,w5],[w2,w4,w27,w209,w5,w38,w255],[w2,w4,w209,w220,w5,w38,w255],[w2,w4,w209,w5,w33,w38,w255],[w2,w4,w209,w33,w38,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 91 [7609686572686465915,79554687384296471,9129724441598765456,13127755055468622113,10284228689744889012,8929366511344780472,11509231403422103480,2566873224440731]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w26,w2,w4,w209,w38,w255],[w2,w4,w209,w214,w5,w38,w255],[w2,w4,w209,w5,w23,w38,w255],[w2,w4,w209,w5,w320,w38,w255],[w257,w2,w321,w4,w209,w5,w38],[w257,w2,w4,w209,w322,w5,w38],[w323,w2,w222,w4,w209,w5,w38],[w323,w269,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 58 [10932409480439445579,2962957035734892795,1297904285667828028,12808935619370987947,15933371299757539867,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w323,w257,w2,w4,w209,w33,w38],[w323,w257,w26,w2,w4,w209,w38],[w323,w257,w2,w209,w214,w5,w38],[w324,w2,w4,w322,w5,w38,w225],[w2,w4,w209,w322,w33,w38,w225],[w26,w2,w4,w209,w322,w38,w225],[w289,w2,w4,w209,w322,w5,w38],[w325,w2,w4,w322,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 19 [13262329015031331805,13504519137660352446,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w326,w2,w4,w209,w5,w38,w225],[w2,w327,w4,w209,w5,w217],[w4,w224,w209,w5,w38,w328],[w215,w2,w4,w209,w5,w38],[w329,w312,w2,w4,w209,w5,w38],[w329,w2,w4,w209,w214,w5,w38],[w2,w222,w4,w209,w5,w38,w217],[w2,w4,w209,w5,w330,w38,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 84 [2531331413041699850,13236556643716768547,12804333760889516471,14190842541842214945,2027460143122948369,5542554633195232273,36361541390631]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w257,w2,w4,w209,w33,w38,w217],[w257,w26,w2,w4,w209,w38,w217],[w2,w222,w4,w209,w5,w217],[w2,w213,w4,w209,w5,w217],[w2,w4,w209,w5,w330,w217],[w257,w2,w4,w209,w220,w5,w217],[w257,w2,w4,w209,w5,w33,w217],[w257,w2,w4,w209,w33,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 146 [5511143841917548779,16965895803606382907,4292479865978730632,17447254764029465778,15130457747630518914,13020504861016470050,5702168232347832612,2387812393444227025,15326654097108194481,12894810632433506759,3797581035058952735,9491390293887611773,13416007656602331371,17887166576440819379,18243866054147934369,15222]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w257,w26,w2,w4,w209,w217],[w221,w257,w2,w4,w209,w5,w217],[w221,w257,w2,w209,w5,w217],[w257,w2,w4,w209,w5,w320,w217],[w2,w4,w209,w214,w5,w38,w217],[w331,w2,w4,w209,w5,w217],[w221,w2,w4,w209,w5,w217,w225],[w2,w4,w27,w209,w5,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 112 [2250540820055203403,3742525630835569597,4896534701344041409,3840165294192600539,1235353136266474365,12908401960880190466,1237842870234401588,5979861187142163889,10283609699561644840,3941576825573720888,12569]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w7,w2,w4,w209,w5,w217],[w2,w4,w209,w220,w5,w217],[w324,w2,w4,w209,w5,w217],[w2,w4,w209,w5,w33,w217],[w2,w4,w209,w33,w217],[w26,w2,w4,w209,w217],[w2,w4,w209,w214,w5,w217],[w221,w2,w4,w209,w5,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 214 [5414367144101159474,16759856302719090962,3645814445331470417,1822688451294234674,13077691941031937425,17900569500282589588,5442964657993345266,15214189748526218555,6329047853684221175,9876844007696925263,10990105704138706616,17200291784557787272,9563497789589588115,13204338405500558923,2369934882539866259,3797136860190522556,2486751095584306027,11250292183135670834,3292784585489137564,335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w2,w4,w209,w5,w23,w217],[w24,w2,w4,w209,w5,w217],[w2,w4,w209,w5,w320,w217],[w325,w2,w4,w209,w5,w217],[w332,w2,w4,w209,w5,w217],[w222,w223,w4,w1,w5,w33,w225],[w222,w223,w4,w1,w33,w225],[w2,w222,w223,w4,w209,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 154 [3689093661472607035,12335971185442179965,2461259743127344255,5439675522351542891,17651996748451983906,16480161197768985469,12357221292606929584,9620806642613031007,12761711184853017394,12370063588418959322,12370063338480241048,2139578249354220875,17311832625686883243,18105016825428303169,17523314771713193247,1039310475566929]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w2,w222,w223,w4,w209,w5],[w2,w333,w223,w4,w1,w33,w225],[w257,w2,w223,w4,w209,w1,w33],[w257,w2,w223,w4,w209,w33],[w26,w2,w333,w223,w4,w1,w225],[w257,w26,w2,w223,w4,w209,w1],[w257,w26,w2,w223,w4,w209],[w257,w2,w223,w4,w209,w220,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 74 [284770467321740083,13803305512717234991,10340615643199878067,10356092468582212537,18138515452404382523,17561421381334142523,12948894012407463732,7490528212322333622,17940179684599491387,5619]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w257,w2,w223,w4,w209,w5,w33],[w221,w257,w2,w223,w209,w5],[w257,w2,w223,w4,w209,w5,w320],[w2,w222,w213,w4,w209,w5,w38],[w257,w2,w4,w224,w209,w5,w38],[w257,w4,w224,w209,w5,w38],[w257,w2,w213,w4,w209,w33,w38],[w257,w26,w2,w213,w4,w209,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 79 [3633056842419765311,17532272909554426450,9038482968490484261,8609694041300045644,2842364005525761868,13236732591633430364,12737525248577816823,12691422062120223991,61916359]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w257,w2,w209,w214,w5,w33,w38],[w257,w2,w209,w214,w33,w38],[w257,w26,w2,w209,w214,w38],[w257,w2,w209,w214,w5,w38,w159],[w296,w257,w2,w209,w214,w5,w38],[w257,w2,w209,w214,w5,w38,w105],[w257,w215,w2,w4,w209,w5,w38],[w257,w2,w262,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 48 [4268005201707691883,12737223523838081916,7726834457109067507,14001609118415851067,13958902788724503541,41662196]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w257,w2,w4,w209,w5,w268],[w221,w2,w222,w4,w209,w5,w38],[w221,w269,w2,w4,w209,w5,w38],[w221,w257,w2,w27,w209,w5,w38],[w221,w257,w2,w4,w209,w33,w38],[w221,w257,w26,w2,w4,w209,w38],[w221,w257,w2,w209,w5,w23,w38],[w221,w257,w215,w2,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 55 [1926051635772192335,5508203943572271646,17416801843921505307,5511028693847235394,893390855455355007,2610807951225461563,4552628891633566079,36]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w221,w215,w2,w209,w5,w38],[w257,w215,w2,w209,w5,w38],[w221,w257,w2,w262,w209,w5,w38],[w221,w257,w2,w209,w5,w334,w38],[w221,w257,w2,w209,w5,w268],[w221,w257,w2,w209,w272,w5],[w221,w257,w2,w222,w209,w5,w38],[w221,w257,w2,w209,w5,w330,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 48 [9579847940902756786,15284636616044454783,2603783312658602971,12887931727446688754,4555939263542338607,3481074]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w221,w257,w2,w209,w5,w33,w38],[w221,w257,w2,w209,w33,w38],[w221,w257,w26,w2,w209,w38],[w221,w257,w2,w209,w5,w38,w159],[w221,w257,w2,w209,w5,w38,w105],[w2,w222,w4,w209,w5,w38,w335],[w257,w2,w4,w209,w33,w38,w335],[w257,w26,w2,w4,w209,w38,w335]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 50 [716556469419711986,9179776386841918220,5751924395788413431,9154934034302814147,140630947190256051,14897274227719656031,11046339894265450868,155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w213,w4,w224,w209,w33,w38,w225],[w26,w213,w4,w224,w209,w38,w225],[w213,w4,w224,w209,w5,w38,w228],[w274,w2,w4,w224,w209,w5,w38],[w2,w213,w224,w214,w5,w38,w225],[w2,w213,w4,w209,w227,w38,w225],[w235,w2,w4,w224,w209,w5,w38],[w4,w224,w209,w248,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 67 [17417283817606970203,2115453743085091705,1971300679200765431,17571878995037388479,5264613361634090857,12248340560408016821,1187590890713716599,15158091952403493418,2235729]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w293,w4,w224,w209,w38,w225],[w274,w4,w224,w209,w5,w38],[w213,w224,w214,w5,w38,w225],[w213,w4,w224,w209,w227,w38,w225],[w275,w213,w4,w224,w209,w38,w225],[w232,w213,w4,w224,w209,w5,w38],[w4,w224,w209,w214,w5,w38,w225],[w277,w4,w224,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 68 [16311013617178213243,2520874873895678385,11467240343526756133,2707774772337782316,14936735785974101340,7052511096483028208,5970074486838340853,17160855824225730]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w4,w224,w209,w5,w38,w278],[w235,w4,w224,w209,w5,w38],[w279,w293,w4,w209,w38,w225],[w279,w274,w4,w209,w5,w38],[w279,w213,w214,w5,w38,w225],[w213,w4,w27,w209,w33,w38,w225],[w213,w4,w209,w220,w33,w38,w225],[w208,w2,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 105 [5940727085784347106,14012706265511697371,3143366833711724405,17679111297192030757,15145072431285936806,5920304584167109829,2157879333111014354,874328716204974790,10023866478349307771,12707780994506137467,39825371200024661]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w2,w213,w214,w5,w33,w38,w225],[w190,w2,w213,w209,w5,w38,w225],[w233,w2,w213,w4,w5,w38,w225],[w2,w213,w4,w209,w280,w33,w38],[w213,w4,w209,w33,w38,w159,w225],[w213,w4,w209,w33,w38,w228],[w221,w2,w213,w209,w33,w38,w225],[w312,w2,w213,w4,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 77 [6039519827558725903,3971608310575839044,790328730625597287,13238889231221486047,8942771139665927679,8900794506044763404,13375617018728468238,11959254769041399039,18360924145806470524,6853234045631979516,12645049316058182073,248763829]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w2,w281,w4,w209,w33,w38,w225],[w208,w2,w213,w4,w209,w38,w225],[w208,w2,w4,w209,w33,w38,w225],[w208,w2,w4,w209,w38,w225],[w274,w2,w213,w4,w209,w33,w38],[w2,w213,w4,w214,w33,w38,w225],[w2,w213,w209,w214,w33,w38,w225],[w2,w213,w214,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 87 [11514487695940122032,9808267700658305236,15469791013262512219,17931787661220972760,1048666880964791628,16073592557277863119,17707170632780609752,16117638635609643037,13308116274136151937,17406939891323356083,17570732115142616077,8981857452305186704,18059215831565459261,13524216170289268765,756390596387402675]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w2,w213,w170,w209,w33,w38,w225],[w190,w2,w213,w209,w33,w38,w225],[w2,w213,w4,w282,w33,w38,w225],[w233,w2,w213,w4,w33,w38,w225],[w2,w213,w4,w209,w283,w33,w38],[w235,w2,w213,w4,w209,w33,w38],[w2,w213,w4,w218,w209,w38,w225],[w221,w26,w2,w213,w209,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 49 [12648673991728476027,13371714706171688891,16103670481936973047,7474673117789205633,10511237689005357407,17760965187715708406,18050422476841646874,16797860988115357561,66871835995]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w312,w26,w2,w213,w4,w38,w225],[w274,w26,w2,w213,w4,w209,w38],[w26,w2,w213,w4,w214,w38,w225],[w26,w2,w213,w209,w214,w38,w225],[w26,w2,w213,w214,w38,w225],[w235,w26,w2,w213,w4,w209,w38],[w2,w213,w214,w5,w38,w159,w225],[w235,w2,w213,w4,w209,w5,w159]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 57 [15644925258582670683,18194534926604869565,16089705597628005335,10447948573542775360,6493614328952875883,9185687335090470205,18013214283176063964,9208453559886066701,1004777068649838584,1065146756020]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w2,w213,w4,w209,w248,w38,w228],[w226,w2,w213,w4,w209,w5,w38],[w226,w2,w4,w209,w5,w38],[w2,w213,w214,w5,w38,w228],[w237,w2,w213,w4,w209,w5,w38],[w238,w2,w213,w4,w209,w5,w38],[w289,w2,w213,w4,w214,w5,w38],[w289,w2,w213,w214,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 100 [4587512089306861341,17644243210018878906,13050054972430854685,12614897768209952769,17600544229001589183,4442230451318570387,12650886502856738109,12817035148103730253,8213211247874624626,17523945933545229046,15810849168208249867,384127440975549781]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w2,w213,w214,w5,w248,w38,w225],[w232,w2,w213,w4,w209,w248,w38],[w290,w2,w213,w4,w209,w5,w225],[w291,w2,w213,w4,w209,w38,w225],[w274,w2,w4,w209,w248,w38],[w2,w213,w214,w248,w38,w225],[w290,w2,w213,w4,w209,w248,w225],[w2,w292,w213,w4,w209,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 77 [15300612355939850511,13598932555651936730,1115487597949221594,2472995928873311730,3004427779352271819,17449990764621593298,12817004450702024617,2157888486020550442,15758674663923512763,15903071809516019194,15057615003128]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w293,w274,w2,w4,w209,w38],[w293,w2,w213,w214,w38,w225],[w2,w242,w213,w4,w209,w5,w38],[w2,w213,w4,w209,w5,w243],[w274,w2,w213,w214,w5,w38],[w241,w2,w4,w209,w5,w38,w225],[w2,w4,w209,w214,w248,w38,w225],[w241,w2,w4,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 125 [2674583457269669632,1121675247610045099,2157885093000735529,9358228727772893931,13776425358395028924,16129674993106665262,11177362332141625505,2158681834939722530,4350391336750424588,2360413031527844898,725695003585130270,17458681497284526732,9190431517852179485,154085543110557501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w241,w2,w209,w5,w38,w225],[w288,w2,w213,w214,w5,w38,w225],[w241,w2,w213,w214,w5,w38,w225],[w241,w2,w213,w5,w38,w225],[w241,w2,w214,w5,w38,w225],[w336,w2,w213,w214,w5,w38,w225],[w296,w2,w213,w214,w5,w38,w225],[w2,w213,w214,w5,w38,w105,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 80 [9194931303290625828,16085491469485688142,14553595654680036769,14893931368726421983,2720777539976191023,2668653954311200242,2157754581754706990,14862124252529811308,16089006173912430792,4930067514926253233,10096495476400046559,1108]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w2,w213,w214,w280,w5,w38],[w232,w2,w213,w214,w5,w38],[w2,w213,w214,w5,w38,w278],[w235,w2,w213,w214,w5,w38],[w271,w2,w213,w4,w209,w5,w225],[w337,w2,w213,w4,w209,w5,w225],[w2,w213,w4,w209,w5,w230,w38],[w213,w4,w209,w5,w230,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 142 [7763112803212320597,7734568882675953515,16088051302323752076,11479044190558768321,2014336217104241629,2606937934429045867,13969957440563979310,17447585656984445534,3008931367342616487,15329330768299303966,8536092447056928058,16139808111314188639,2133387622977723073,15122902243772242843,6250357168925384176,15122904709458543071,1807858]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w2,w213,w4,w209,w5,w338,w38],[w2,w213,w276,w4,w209,w5,w38],[w2,w276,w4,w209,w5,w38],[w2,w213,w4,w308,w209,w5,w38],[w2,w213,w4,w209,w5,w38,w297],[w339,w2,w4,w209,w5,w38],[w2,w246,w213,w4,w209,w5,w38],[w235,w2,w4,w209,w340,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 73 [125712923154772919,13601397803224513236,5556862066661130721,1100117751031995889,1351377990737195786,15798066405766717228,17759133846027837713,13253000750635141405,661435]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w288,w26,w4,w209,w214,w38,w225],[w235,w288,w2,w4,w209,w5,w38],[w2,w4,w209,w231,w5,w38,w225],[w2,w4,w209,w214,w280,w33,w38],[w2,w4,w209,w214,w5,w283,w38],[w4,w209,w214,w33,w38,w159,w225],[w4,w209,w214,w33,w38,w228],[w221,w2,w4,w214,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 81 [8152561732945043291,1005517535713393569,5827464798488022853,6246581677835286133,13238888921997229004,14904602295531009503,4286437883880711671,17359055261764910139,18129798287022861597,6850528928050723708,4277080153579308733,15228]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w312,w2,w209,w214,w33,w38,w225],[w2,w4,w209,w231,w33,w38,w225],[w285,w2,w4,w209,w33,w38,w225],[w2,w4,w209,w214,w283,w33,w38],[w235,w2,w4,w209,w214,w33,w38],[w221,w26,w2,w4,w214,w38,w225],[w312,w26,w2,w209,w214,w38,w225],[w235,w26,w2,w4,w209,w214,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 49 [16094466269614398269,15057498036590474320,12644992506800705015,1110451757188101051,17760960236880787893,4277080421956554013,7616641203418381627,4221349755]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w235,w2,w4,w209,w214,w5,w159],[w341,w2,w4,w209,w214,w5,w38],[w2,w342,w4,w209,w214,w5,w38],[w235,w40,w2,w4,w209,w214,w5],[w237,w2,w209,w214,w5,w38],[w238,w2,w4,w209,w214,w5,w38],[w221,w289,w2,w4,w214,w5,w38],[w343,w2,w4,w209,w214,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 52 [14718317705268541942,3459682211626534331,4295622564995430211,2159301495244211259,3148082502482104253,161]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w344,w2,w4,w209,w5,w38,w225],[w2,w4,w209,w214,w5,w38,w345],[w2,w4,w209,w214,w5,w346,w38],[w2,w4,w209,w214,w5,w230,w38],[w4,w209,w214,w5,w230,w38],[w2,w4,w209,w214,w5,w38,w347],[w2,w308,w209,w214,w5,w38],[w2,w4,w209,w214,w5,w38,w297]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 71 [7763293969522644234,13004920039316780903,15473197025083907926,2157342328928847548,6875778010720204797,4844530975024985789,991318601342661376,68427551]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w331,w2,w209,w214,w5,w38],[w2,w246,w4,w209,w214,w5,w38],[w2,w262,w4,w209,w5,w268,w225],[w2,w262,w4,w209,w272,w5,w225],[w221,w262,w4,w209,w33,w38,w225],[w235,w2,w262,w4,w209,w5,w38],[w2,w4,w209,w5,w334,w268,w225],[w2,w4,w209,w272,w5,w334,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 46 [4909551670090989604,2158488461768004628,4747320733950143468,1006468625423096795,1007143517536848997,5091701]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w221,w2,w4,w209,w33,w268,w225],[w221,w26,w2,w4,w209,w268,w225],[w221,w289,w2,w4,w209,w5,w268],[w221,w2,w4,w209,w280,w5,w268],[w2,w4,w27,w209,w5,w268,w225],[w324,w2,w4,w209,w5,w268,w225],[w2,w4,w209,w5,w33,w268,w225],[w2,w4,w209,w33,w268,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 53 [17853080221851302379,11474641852932553591,2161077880371875313,3395351150811917134,7934766535356517876,16978202800460315316,4754005423661099929,12979256538446082175,630462]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w26,w2,w4,w209,w268,w225],[w289,w2,w4,w209,w5,w268],[w312,w2,w4,w209,w5,w268,w225],[w2,w4,w209,w5,w23,w268,w225],[w325,w2,w4,w209,w5,w268,w225],[w221,w2,w4,w209,w272,w33,w225],[w221,w26,w2,w4,w209,w272,w225],[w221,w289,w2,w4,w209,w272,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 48 [10341687485020158379,17373085610185919997,1273299732431602957,1792959396618279236,6195258869195165919,17762009984011847039,498425657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w221,w2,w4,w209,w272,w280,w5],[w221,w4,w27,w209,w33,w38,w225],[w2,w4,w209,w250,w5,w38,w225],[w221,w2,w4,w282,w5,w38,w225],[w221,w2,w4,w209,w280,w33,w38],[w221,w2,w4,w209,w5,w283,w38],[w273,w2,w4,w209,w33,w38,w225],[w2,w4,w209,w250,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 44 [12806796841959955953,893396425866289662,8461733667942978015,5833485303048851702,18128590273247059445,17478194987072772080,18834717]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w221,w4,w209,w33,w38,w159,w225],[w221,w4,w209,w33,w38,w228],[w221,w312,w2,w4,w33,w38,w225],[w221,w312,w2,w209,w33,w38,w225],[w221,w2,w4,w282,w33,w38,w225],[w221,w233,w2,w4,w33,w38,w225],[w221,w2,w4,w209,w283,w33,w38],[w235,w221,w2,w4,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 81 [18284429725679468473,8867161173826264605,13243375216516829051,17350047195902779903,868206187613304077,17428928487494705631,10307627614122526656,8952023218323688179,8920240108211268475,1110053684588097003,16119504915573445109,10843347517980406769,232906747]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w221,w312,w26,w2,w4,w38,w225],[w221,w312,w26,w2,w209,w38,w225],[w235,w221,w26,w2,w4,w209,w38],[w235,w221,w2,w4,w209,w5,w159],[w341,w221,w2,w4,w209,w5,w38],[w221,w237,w2,w4,w209,w5,w38],[w221,w237,w2,w209,w5,w38],[w238,w221,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 48 [6194122806490029439,18294149430772562841,8006836848676245845,4612890472016175583,10312671339965315908,1351291887291464972,3735473]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w221,w312,w289,w2,w4,w5,w38],[w221,w2,w4,w209,w5,w311,w225],[w271,w221,w2,w4,w209,w5,w225],[w221,w2,w4,w209,w5,w305,w38],[w221,w2,w4,w209,w5,w38,w345],[w221,w2,w4,w209,w5,w304,w38],[w221,w2,w4,w209,w5,w230,w38],[w221,w4,w209,w5,w230,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 61 [15065824277718307007,12815993424007141370,8547302080394495261,6691011617801500519,8151247993092926363,16912672327238360567,6248381222623256048,14645634648613309820,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w221,w2,w4,w209,w5,w338,w38],[w221,w2,w4,w209,w5,w38,w347],[w221,w2,w4,w308,w209,w5,w38],[w221,w2,w308,w209,w5,w38],[w221,w2,w4,w209,w5,w38,w297],[w221,w331,w2,w209,w5,w38],[w221,w2,w246,w4,w209,w5,w38],[w2,w309,w4,w209,w5,w311,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 54 [13914956394271714203,4899991278624825154,13974421145275796492,2382725425122126866,16139521676168708827,1365161201]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w2,w309,w4,w310,w209,w5,w225],[w2,w309,w4,w301,w209,w5,w38],[w312,w309,w4,w209,w33,w38,w225],[w235,w2,w309,w4,w209,w5,w38],[w2,w4,w209,w5,w348,w311,w225],[w2,w4,w310,w209,w5,w348,w225],[w2,w4,w301,w209,w5,w311],[w312,w2,w4,w209,w33,w311,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 43 [6557291597730410975,12682945787441624503,7740305358628303224,3689014201842267443,16139668172988683477,971010]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w312,w26,w2,w4,w209,w311,w225],[w2,w4,w310,w301,w209,w5],[w312,w2,w4,w310,w209,w33,w225],[w312,w26,w2,w4,w310,w209,w225],[w312,w2,w4,w301,w209,w33,w38],[w312,w26,w2,w4,w301,w209,w38],[w2,w4,w209,w220,w5,w311,w225],[w312,w4,w209,w220,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 43 [16082404800469327867,16084242840367084546,16113548526073397233,13605901737359438850,2161396880470191605,16951599514876074989,13043232807918351637,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w2,w4,w252,w209,w5,w38,w225],[w312,w2,w170,w209,w5,w38,w225],[w312,w2,w4,w209,w280,w33,w38],[w349,w2,w4,w209,w33,w38,w225],[w2,w4,w252,w209,w33,w38,w225],[w312,w4,w209,w33,w38,w159,w225],[w312,w4,w209,w33,w38,w228],[w312,w2,w170,w209,w33,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 71 [14340269767681662043,15759787106237199989,13752937711863355641,11542146144507453189,207077819492581305,13240250572110022844,17122327265088122359,17136247128521318395,13312321652474572156,17922274345238269427,16153844789911744557]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w312,w190,w2,w209,w33,w38,w225],[w312,w2,w4,w209,w283,w33,w38],[w235,w312,w2,w4,w209,w33,w38],[w235,w312,w26,w2,w4,w209,w38],[w235,w312,w2,w4,w209,w5,w159],[w2,w4,w254,w209,w5,w38],[w238,w312,w2,w4,w209,w5,w38],[w2,w4,w209,w5,w320,w311,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 57 [14656893365475048395,5827635516039543871,10843261824803756284,1274441315274383355,16118938008278982651,1153021853311745282,15829009395677732785,6833]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w2,w4,w310,w209,w5,w320,w225],[w337,w312,w2,w4,w209,w5,w225],[w312,w2,w4,w209,w5,w230,w38],[w312,w4,w209,w5,w230,w38],[w350,w2,w4,w209,w5,w38],[w312,w2,w4,w209,w5,w38,w297],[w2,w4,w351,w209,w5,w38],[w312,w2,w246,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 87 [17376591551012408826,12759506366916687555,12725781027966482906,17831633339599150038,15810747046218637613,8698016298674580381,1461621149730376519,3694148962604990764,16139521681276350944,18]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w2,w352,w4,w209,w33,w38,w225],[w353,w2,w4,w209,w33,w38,w225],[w26,w2,w352,w4,w209,w38,w225],[w353,w26,w2,w4,w209,w38,w225],[w354,w4,w209,w5,w230,w38],[w315,w4,w209,w5,w230,w38],[w298,w4,w209,w5,w230,w38],[w355,w2,w4,w209,w5,w338,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 127 [17335964353629477755,8762608207499334669,7358042940843941719,9059758924398002294,17777809685003201399,33326657090306349,15976151250277676907,8436050754706831033,17777591327801872251,5766690418166554925,15974583501119946167,1359941891250789881,18311881789053302725,15760200738107023885,1481]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w317,w2,w4,w308,w209,w5,w38],[w2,w307,w4,w308,w209,w5],[w300,w2,w4,w308,w209,w5],[w300,w2,w4,w209,w5],[w2,w4,w356,w209,w220,w5,w38],[w324,w2,w4,w356,w209,w5,w38],[w2,w4,w356,w209,w5,w33,w38],[w2,w4,w356,w209,w33,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 89 [4040537492899972100,4232805165731745339,9814332133474381299,3656699417154498840,10223510573773492959,12956607583220197427,17422032986017319732,12939173713407325709,13375329950612814750,1062484890261077658,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w26,w2,w4,w356,w209,w38],[w2,w4,w356,w209,w5,w320,w38],[w325,w2,w4,w356,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 270) (nx := stop_x_5) (decHints stop_P 18 [14788447438371817899,225520440810752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13)) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))) ++ ((stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19)) ++ (stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22))))) ++ ((((stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25)) ++ (stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28))) ++ ((stop_d_6_29 ++ (stop_d_6_30 ++ stop_d_6_31)) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34)))) ++ (((stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37)) ++ (stop_d_6_38 ++ (stop_d_6_39 ++ stop_d_6_40))) ++ ((stop_d_6_41 ++ (stop_d_6_42 ++ stop_d_6_43)) ++ (stop_d_6_44 ++ (stop_d_6_45 ++ stop_d_6_46))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13)) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))) (LevelN_append (LevelN_append stop_l_6_17 (LevelN_append stop_l_6_18 stop_l_6_19)) (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25)) (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28))) (LevelN_append (LevelN_append stop_l_6_29 (LevelN_append stop_l_6_30 stop_l_6_31)) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37)) (LevelN_append stop_l_6_38 (LevelN_append stop_l_6_39 stop_l_6_40))) (LevelN_append (LevelN_append stop_l_6_41 (LevelN_append stop_l_6_42 stop_l_6_43)) (LevelN_append stop_l_6_44 (LevelN_append stop_l_6_45 stop_l_6_46))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 371 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w257,w2,w4,w209,w5,w38,w111],[w319,w2,w4,w209,w5,w38,w225],[w235,w2,w4,w209,w5,w111],[w2,w4,w209,w5,w38,w255],[w323,w257,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 242 [2458431803533038395,1246436321481785792,148936688852345394,3073378758182375937,13520402128551325713,2039957989547442177,12772508856213448495,16258463588348276250,10583879765685440771,1291049483344425522,9813098401512365870,13317700655122034562,3397735132052914932,1856293709375546667,3320478674212360449,3321899209362968988,13961688469930574096,16280830738510582210,3391493785127357937,16234152140862509810,1234020526758260513,1188114]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w2,w4,w209,w322,w5,w38,w225],[w323,w2,w4,w209,w214,w5,w38,w225],[w323,w312,w2,w4,w209,w5,w38,w225],[w323,w2,w4,w209,w5,w278],[w2,w327,w4,w1,w5,w217,w225],[w257,w2,w327,w4,w209,w5,w38],[w2,w327,w209,w214,w5,w38,w225],[w221,w2,w327,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 223 [4899405627259565044,16280860840744342513,917802024317678609,13527603817859490074,11601820965509206298,2723012615016242204,11392716373054070291,3639719382335302415,12791927132698849842,4043692266357723620,3797461602699151491,2247038911662506465,3461229622027380254,1799652703859441,13993265829387183042,5238744700464484046,6395113570067268547,2461430642190505284,4774415990987473408,602915959275071]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w235,w2,w327,w4,w209,w5,w38],[w2,w213,w4,w209,w5,w38,w328],[w221,w2,w4,w209,w5,w38,w328],[w312,w2,w4,w209,w5,w38,w328],[w329,w2,w4,w209,w5,w38],[w257,w2,w4,w209,w5,w38,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 278 [1301858742956106006,370737754741301728,149201918132886046,12852470532219712976,5833585523450585569,16497162743650713634,12806353993360525506,13988845787905401273,2026920143948680972,2361025353478860060,2651877382636708898,156715341563082194,2031423812298405135,2576655522309356572,10069482504956658628,1216465654753939339,425148168646287809,17441909269443117152,2022610746099429987,16144872576760537102,14824654910405213123,1855822502629981227,14938377228101196817,14824668758861791513,16112772928554283289,74803185397602144,72207]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w257,w2,w4,w209,w5,w217,w225],[w257,w2,w4,w209,w5,w217],[w2,w4,w209,w5,w38,w217],[w331,w2,w4,w1,w5,w217,w225],[w2,w4,w209,w5,w217,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 246 [5419153422090863491,6017117553614207507,3594236515264572947,1231942014537284796,4053165706149874627,11262302809619414204,3424285201477613582,14821655031311770611,7724996300816497723,1534419875696548291,9908632959505972657,11253960838059956617,12874432072628990689,12686922835434773524,1856294056908995252,1856294057070878510,9021018158233878800,9815646048254997331,1395853165916532243,9430962999960746014,17501327571603971893,3255559254735774194,1655087895458785]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w2,w4,w209,w5,w217],[w2,w222,w223,w4,w1,w5,w225],[w257,w2,w223,w4,w1,w33,w225],[w257,w26,w2,w223,w4,w1,w225],[w257,w2,w223,w4,w209,w5,w225],[w257,w2,w223,w4,w209,w5],[w257,w2,w209,w214,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 293 [16643128258261997304,1262783931471582456,10325553313024541689,17632541495326927101,12789960918473007035,15993986519006884116,18291175444623349043,5922550984597001553,16023778821739246367,15984260091862978896,15357121850506280893,940553517512122301,6905177086359043343,18292794741783220734,6853930929734108941,716316229883651582,18424754794063691741,974308999886610257,1088171812052602637,11461113292967170269,18103858130109198546,2365248738591621601,4161944338574663122,5996190807034172197,14684492136032238531,3683869942270374137,11250233502903055036,4266349154507367068,17776753911409800117,11252739119933219385,17776590790813989938,10127526577994818845,14900373994116743228,288263620344955838,5791046462268]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w221,w257,w2,w4,w209,w5,w38,w225],[w221,w257,w2,w209,w5,w38,w225],[w235,w257,w2,w4,w209,w5,w38],[w257,w2,w213,w4,w209,w5,w38],[w257,w2,w4,w209,w214,w5,w38],[w257,w2,w209,w214,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 279 [5041447988030456091,4883057882402323522,2689287777691894820,2685363914966884546,7001427991638119716,2394808969235338433,11664364081894024160,13921001798390890977,2430732397832826889,9507869139848158242,5486727533348998178,271029556782000626,2454778465561321714,14108866975923092668,13532257005803938028,3691600682187437747,13599781137114418235,15796010015430343746,1234163263472861683,14685044194091973682,4306492584051344323,4275116420137991356,7726938878786616132,16425994789858817887,7730064084713106428,13168172827974520244,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w221,w257,w2,w4,w209,w5,w38],[w221,w257,w2,w209,w5,w38],[w257,w2,w4,w209,w5,w38,w335],[w2,w213,w4,w224,w209,w5,w38,w225],[w2,w4,w224,w209,w5,w38,w225],[w213,w4,w224,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 274 [2648956559699192306,932563992527780898,2471525487738470945,9160708454567730285,15704842590191821344,18243694161501864994,17459607352695910882,15158256789566309113,788350726752236079,6012832521952424133,4669317080200098557,16140070507903913044,4775298987001325169,15823148745255219749,4367398838792896961,1246578982278378209,1232230451408291035,14925406428866809874,11959059613686422780,1977733015865586351,8895086139031007778,1016443211431222043,11464857493867389367,12748766613696000436,8135103678803714055,17415902562339387163,17425030752075129580,12633408704095920892,16102653392385144100,2787541002277615745,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w4,w224,w209,w5,w38,w225],[w279,w213,w4,w209,w5,w38,w225],[w2,w213,w4,w27,w209,w5,w38,w225],[w2,w213,w4,w209,w220,w5,w38,w225],[w2,w213,w4,w209,w5,w33,w38,w225],[w2,w213,w4,w209,w33,w38,w225],[w26,w2,w213,w4,w209,w38,w225],[w2,w213,w4,w209,w5,w38,w159,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 258 [2100131538520879730,6169740900083884658,16101067370905694647,5897313196820474753,8133332761699539751,12850769866502118694,2431242170016472561,12835851691289065103,12640744482218766888,16328632954070445607,2158832953509131713,8917605622617017369,1006305525963546459,3527179818703631495,4115723521857731760,17767227589827145645,8920770724586920871,17415861621441108827,9880320403725560093,13254570588902460955,12947788584277729036,2161325261790769388,17415597742412659705,13258174918656235277,17417005114318519135,4674589207344308073,3530680387288887737,17303105341497602075,14923621964347142192,11813189993079617469,15780535714979798796,648430295123549979,12806468909398358591,12041931740428048625,12817164335272218913,85658610]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w2,w213,w4,w209,w5,w38,w228],[w289,w2,w213,w4,w209,w5,w38],[w221,w2,w213,w209,w5,w38,w225],[w312,w2,w213,w4,w5,w38,w225],[w2,w213,w4,w209,w5,w248,w38,w225],[w2,w213,w4,w209,w248,w38,w225],[w293,w2,w213,w4,w209,w38,w225],[w274,w2,w213,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 272 [1971199341599071067,4908390988326833947,3526566811864598707,2157701134596307712,2157702816995427179,17415905407040282507,1971199339797388061,1989337711162121077,13092445390697248027,2112341404256443217,12330290291813668125,10100362771967974901,2604569597033308812,2469543769190691874,2937967880961765948,2466897433353762290,3529892062517404523,17499613718590126800,1152061811633548061,16139526622064807714,3323710342317626545,2171229660267683317,15789045438460615772,14637559916806659874,17477705022353611675,17667099216804115066,11177412839785778205,3148609148919161499,13969925919386393630,12619566295291994663,3332420573012811560,18145601865682592316,155587352056712221]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w2,w213,w4,w209,w214,w5,w38,w225],[w2,w213,w4,w214,w5,w38,w225],[w2,w213,w209,w214,w5,w38,w225],[w2,w213,w214,w5,w38,w225],[w2,w213,w4,w209,w5,w23,w38,w225],[w2,w213,w4,w209,w5,w320,w38,w225],[w2,w213,w4,w209,w5,w38,w105,w225],[w2,w213,w4,w209,w280,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 246 [13970056221769236959,14018787050421805306,16086488192310780456,13988950229385358001,2489518892534407971,6134525809702087619,6035761362578134085,5918789587610377716,2685362437465842772,4917132200783835823,17572623168258818527,4982057274196397968,13970090306470130143,12816999150297816574,2720701463538703868,16089407896481035550,1048251098059653585,5949523190474131650,17592569902626296287,15045155203334492715,17424908050970589919,2157880276455312160,13596944214181776541,6296513028141275612,15122977241567815015,15473477284252989883,17056539205358630155,2158750185026488752,10127640967322711373,10710334683573]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w232,w2,w213,w4,w209,w5,w38],[w2,w213,w4,w209,w5,w38,w278],[w235,w2,w213,w4,w209,w5,w38],[w7,w2,w4,w209,w214,w5,w38,w225],[w324,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w209,w340,w5,w38,w225],[w288,w2,w4,w209,w214,w5,w38,w225],[w288,w2,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 253 [16135586015923342875,11176780947325566929,13147888694292701663,12816972630553664353,3657224988407164093,9358235617145462260,2345005559892304492,11673368678631436511,4764278379725787674,2430168902291825343,11610740128101818139,17074872118790373922,1801298177808670194,3395698665830883519,15417275774932262914,12842938696267354594,6725290474514793939,8698552835223566197,11608604994051535924,16088964239963719611,4963493761369093089,13201659578191561183,1270239167752848821,8391174910138910586,13206656289791769467,16135403420861199283,1505]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w2,w4,w209,w214,w5,w33,w38,w225],[w2,w4,w209,w214,w33,w38,w225],[w26,w2,w4,w209,w214,w38,w225],[w2,w4,w209,w214,w5,w38,w159,w225],[w40,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w209,w214,w5,w38,w228],[w289,w2,w4,w209,w214,w5,w38],[w221,w2,w4,w214,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 277 [621403281765234103,345593470233136075,15316212362846003099,13238269212965195470,16275974963217151941,17040686533797924553,12866700566068722815,14528590662073067768,16005228762083865584,14968170478724697035,16093601720231265214,14848103117967249377,14246775347105369870,8885072064591410622,4102937568712060140,17022265102381396927,13745972183886251871,11185534115590945183,16275856994057841819,4692664677210725881,6853902828570644317,15108928515211565642,6590371934794284469,17206813677991151431,4920380812922143552,12690369823816933187,7715216192381927711,8992777185298341700,7740398843109166173,14365204853556371436,13815669222864191182,131114888751057748,13532311428989129179,4105945634109049890,14010131376792292340,575059669]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w312,w2,w209,w214,w5,w38,w225],[w24,w2,w4,w209,w214,w5,w38,w225],[w2,w44,w4,w209,w214,w5,w38,w225],[w325,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w357,w209,w214,w5,w38,w225],[w358,w2,w4,w209,w214,w5,w38,w225],[w336,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w209,w359,w214,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 84 [10102484071046760643,2178691448314171276,12712296930704966763,14563993303897134329,11170427363252843969,4980032665768025938,4631139271068618226,13046730993066696555,15788675069843976774,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w296,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w209,w214,w5,w38,w105,w225],[w88,w2,w4,w209,w214,w5,w38,w225],[w2,w4,w209,w214,w280,w5,w38],[w232,w2,w4,w209,w214,w5,w38],[w2,w4,w209,w214,w5,w360,w38,w225],[w2,w4,w209,w214,w5,w38,w278],[w235,w2,w4,w209,w214,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 197 [1756171986410725194,12748551252921925396,16077280780379535836,12893557194876472500,17780195795949493005,13166240385337065517,3943981978899046230,1138289533717494995,917802741496462533,14317227848336347611,17600100612628755534,3471702141805037581,6709787535818057572,14684915328801344324,11653940116040258240,17023869126810349392,4847055486310334274,8133289950757257951,4611761477045101583,13532213326862088436,4741738354002]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w235,w2,w4,w209,w214,w5,w38],[w221,w2,w262,w4,w209,w5,w38,w225],[w2,w262,w4,w209,w5,w38,w225],[w221,w2,w4,w209,w5,w334,w38,w225],[w221,w2,w4,w209,w5,w268,w225],[w2,w4,w209,w5,w268,w225],[w221,w2,w4,w209,w272,w5,w225],[w221,w2,w4,w27,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 252 [14757226562603778783,13164791146088284609,17717688029136512070,16091112927190257437,2464407235367086065,4688610115890311236,206984313244094378,6411297240013352438,8883101979902479860,6567855409703122871,910037241713154887,6980574959004745735,914952201297162435,18074369928881373919,2461540465110207836,1308896760244133668,207095411672826385,17591662823682006861,17447594780142623868,17947176517270831405,1359994260654334253,1359845354138201620,934182097937162022,2260576203564774571,18097436785081690942,11325148845310100002,16125153807995509794,2499829796866750738,17448569797578203714,17299134426373210413,14974800793400466721,827201]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w221,w324,w2,w4,w209,w5,w38,w225],[w221,w2,w4,w209,w5,w33,w38,w225],[w221,w2,w4,w209,w33,w38,w225],[w221,w26,w2,w4,w209,w38,w225],[w221,w2,w4,w209,w5,w38,w159,w225],[w221,w2,w4,w209,w5,w38,w228],[w221,w289,w2,w4,w209,w5,w38],[w221,w312,w2,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 257 [6980392358094495724,14684867069628233555,12466560945880961759,3311536805783797245,13082775777850625026,4547430514703778023,2512951190408265419,17956183739997224883,211939992768813,1359882638177099999,4768748852507820237,13254305656277503500,13891109918467816255,16105485768374103280,14565449388677527842,6561709269537648832,17021620573875960699,16110522518632325115,17293836429532576274,15046485058381469709,13992107415566344396,16072460798228505311,11664936496893056625,2512928387683561746,12696455830491334644,4634151532521437045,4899921079578136852,887822653288513759,17587451496951464974,8300942549791810349,6590921357601365260,15118843760004651895,1518521344367516417,884104165846618847,3310357712127581343,3665732137544074243,4385205512266964820,4558814142709030716,1486]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w221,w312,w2,w4,w5,w38,w225],[w221,w312,w2,w209,w5,w38,w225],[w221,w2,w4,w209,w5,w23,w38,w225],[w325,w221,w2,w4,w209,w5,w38,w225],[w358,w221,w2,w4,w209,w5,w38,w225],[w221,w2,w4,w209,w5,w38,w105,w225],[w221,w2,w4,w209,w280,w5,w38],[w232,w221,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 180 [4882962899097485250,16096478566977122242,7781144989196565538,2180803025532437027,8227506214472602914,379520925098123999,16070127086629752779,3665757670702968976,5826392577449791303,5893542376295570933,18073118803250254933,13381715625516392218,15352578685959866038,3313999290145180892,8718331242897650160,14829706158097969887,3311671209863684831,15217084679345524163,882775934597611725,15196538421518720836,4907593697543335420,3182990579056032944,1128533004]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w221,w2,w4,w209,w5,w38,w278],[w235,w221,w2,w4,w209,w5,w38,w225],[w235,w221,w2,w4,w209,w5,w38],[w312,w2,w309,w4,w209,w5,w38,w225],[w2,w309,w4,w209,w5,w38,w225],[w361,w2,w4,w209,w5,w38,w225],[w312,w2,w4,w209,w5,w348,w38,w225],[w312,w2,w4,w209,w5,w311,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 243 [3027260093741015238,1005463801764126993,3324819949029690425,12980725719038701044,1464320801077268939,16079027087328002588,7083279129232154674,2235244613774934751,12839193686681231407,2473007200184705759,17528818283640246820,13070622549948187693,8626499369676797784,10041773131764829051,13407674362803411803,1007619631949437816,8608422740627000137,1030614084861565811,8902338353514117799,3858309431390074747,14121391634359644363,3716371489474964331,4241048016790614867,14136231070024347123,3705332552760570707,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w312,w2,w4,w310,w209,w5,w225],[w312,w2,w4,w301,w209,w5,w38],[w312,w7,w2,w4,w209,w5,w38,w225],[w312,w2,w4,w209,w220,w5,w38,w225],[w312,w2,w4,w209,w5,w33,w38,w225],[w312,w2,w4,w209,w33,w38,w225],[w312,w26,w2,w4,w209,w38,w225],[w312,w2,w4,w209,w5,w38,w159,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 214 [5610134109503630835,3311053731934368546,3626510603339882452,16108028689497928530,13313705688037012802,12914551060751238603,4414336717333736957,14106331019527663093,4311006712951036981,4290624390709636179,1004899911402108763,411864460023750521,17605379959725018059,12824879290308856077,10040975836270908127,13094410425821486939,8443670663460038901,12983314467908471755,2304686520441310713,13752182226936999410,3313276635057565176,17922279582213245845,17808041489347022773,13462306830124299565,1032133055060717048,17705822451002307087,14136235944220552251,2304704112629452281,12825003653653147122,16085727979279990155,10069269813583019042,18425582023043374987,10017744969992751373,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w312,w2,w4,w209,w5,w38,w228],[w312,w289,w2,w4,w209,w5,w38],[w24,w312,w2,w4,w209,w5,w38,w225],[w312,w2,w4,w209,w5,w320,w38,w225],[w312,w2,w4,w209,w5,w38,w105,w225],[w312,w2,w4,w209,w280,w5,w38],[w232,w312,w2,w4,w209,w5,w38],[w312,w2,w4,w209,w5,w38,w278]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 242 [224337425896011611,3312594531705229619,2201034459805879062,13658016951921492803,1034573862813010827,6176045562129135477,1004677672330180076,3524277268649824729,1048025396127022140,17778168502091439957,3311007515696883981,18281772309501108022,15905785490372843053,12747076419292873721,13164022522800990985,12802351339624190188,3313477671005519286,16626118100797734262,13310595223206507344,4087219396630068189,13358485449919531915,917802054964377448,4867136844140187955,1004340394113676867,17920854469956469751,10030433646831969837,39222585581221203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w235,w312,w2,w4,w209,w5,w38],[w2,w4,w27,w209,w5,w38,w335,w225],[w7,w2,w4,w209,w5,w38,w335,w225],[w2,w4,w209,w5,w33,w38,w335,w225],[w2,w4,w209,w33,w38,w335,w225],[w26,w2,w4,w209,w38,w335,w225],[w362,w2,w4,w209,w5,w38,w225],[w289,w2,w4,w209,w5,w38,w335]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 281 [3700660231438706081,3311988008277589052,428387469788276084,3314177496379887962,5995739357076709365,1662350646146366901,14311790745297185243,914316160371751605,2142783011843451851,13374206134805306121,16976237128104777653,17986359724179692011,2300191162765399597,13741642825730857362,2203420863639571356,651240297166050335,2276986719454301867,16138136864856137618,18013159987475185552,1004840524010913639,8295940274056595879,15398031198814643634,13004450687794656468,2143063738881742775,13803778124462256603,7760512983808783437,2139732596510923076,2139227542711786929,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w2,w4,w209,w5,w23,w38,w335,w225],[w24,w2,w4,w209,w5,w38,w335,w225],[w2,w352,w4,w209,w5,w38,w225],[w353,w2,w4,w209,w5,w38,w225],[w4,w209,w5,w230,w38],[w2,w4,w209,w5,w338,w38],[w2,w4,w209,w5,w38,w347]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 240 [12730301467966823194,11171950397240319161,16586190504256190299,917802198675561905,4882218655714432218,8480578999817474322,917802121259193783,13920626523952270618,4961593924001345016,3322163229793394195,17294631522400248031,8277367657202692909,11361363176159311728,8187789313679875840,44380324907920887,4285939881642991839,22781911989729079,16103384883647706032,4167765054334123217,1103645792854344619,13391123032359107781,3578975896021359290,16212968556176439673,15840054827550759798,1288202589595177440,57999654430579471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w2,w4,w308,w209,w5,w38],[w2,w4,w209,w5,w38,w297],[w331,w2,w4,w209,w5,w38],[w2,w4,w356,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 205 [1707953881091046,16370006314710979039,16082656376806912735,16088878739141640145,1249517942310187152,2162703285275274737,432449338693390636,17357400054643745024,16183172820939780141,16221405943859785233,17571158625751746,16154287840037952304,7620672971123061027,16083023966411030654,11250519846328148994,11250519778735812881,10534801199853526801,3312827632436097907,12365603506783910295,3616972219232318175,2048342661787300402,126131696208392363,12386919866683075356,24092]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w354,w4,w1,w5,w230,w38,w225],[w315,w4,w1,w5,w230,w38,w225],[w2,w307,w4,w308,w1,w5,w225],[w300,w2,w4,w308,w1,w5,w225],[w300,w2,w4,w1,w5,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 371) (nx := stop_x_6) (decHints stop_P 163 [7366215466466522487,12366146772496572662,9869486916544863659,17326156431760990431,6301072125237094925,436680288140368795,15900953515981244656,5766184282734759851,1007294348289603727,11592170942737080250,2375574727591403770,1477143144930442107,3782799932368650030,16083620017982289023,1767719481596130674,3797516560463115441,1617600480540496715,1221004976197207294,16479200127987955667,7932935571236773649]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ (stop_d_7_21 ++ (stop_d_7_22 ++ stop_d_7_23)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append stop_l_7_21 (LevelN_append stop_l_7_22 stop_l_7_23)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 171 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w71,w1,w5,w38,w225],[w2,w4,w1,w5,w38,w363,w225],[w2,w4,w1,w5,w38,w193,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 170 [11592099374058044447,12744906544458086847,1008188123380645888,16112643590126166043,1949478099765694368,11592087327230385372,1004866757942167999,12118790212495659,1231385819756015839,17481603625247437164,3320754772379716365,17392339571883159851,1500185849002810125,4602726098218574011,11211624271731285904,34636746707754907,13912019577226604048,13380439812988788502,16081810975758350777,193948433861253296,13480630186065191262,17979398821166304]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w257,w2,w4,w1,w5,w38,w111,w225],[w2,w4,w209,w5,w38,w111,w225],[w235,w2,w4,w1,w5,w111,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 235 [17580068402258185715,2166436701865374480,1225261332752806067,1007311938797636353,1302403493429071019,17370651773375680273,775711642176459106,7059781613545197569,2208487489090314745,17501377316181317041,16866519580790633057,16121494661552352786,1230839088113433520,80679899559686477,12258264586667433137,1157427172041903777,16081816743682182929,1011903645354954944,13897986133148222265,16275071795904634000,12946787633163144690,15900835967199861818,8282414443760036828,72357065197159393]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w2,w4,w1,w5,w38,w364,w225],[w2,w4,w1,w5,w38,w255,w225],[w323,w257,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 233 [13825020336270549810,1231385821567631590,3617008641566753132,14042517276745335521,1500509962282000218,84179220572475835,10236876639773266609,8035970326670608120,500709928583300848,17501277260908402369,1005628368693884166,1202867863460490348,16089987193967282960,1277637815245166016,4474641883059919793,16225079754997555531,12766879282059021810,13942033875911626256,1160256368482032660,8939073243155857425,13897928527645110552,13022651864146900152,13897846813738409488,1234321763861270007,1246108975993982449,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w323,w2,w4,w209,w5,w38,w225],[w323,w207,w2,w4,w1,w5,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 168 [1921448320004199857,14632218077502304589,1157427172825111729,9808702034586181393,9364312393563211807,11741590058676429226,12296149265946956274,13897910000881347233,17413908661966474745,12258264585963741651,1347333925623574298,13897877625112879403,13897965593835540763,1012006023157726748,1007025780944770017,13897909763738302908,14681980715559609534,16479200031761239546,32273]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w323,w2,w4,w1,w5,w225,w278],[w2,w4,w1,w5,w38,w365,w225],[w257,w2,w327,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 178 [2288073999648862689,9719206165076574974,17861615541794030508,2288073878648458509,2369088985195483183,10507143748022932019,14042747742561820636,3616986550994997526,1202745742787162674,1926922486035843856,13480630186065191340,13682264490961340641,14466406436199009040,12403787687706878040,5764713102027572812,4468434617497762876,202907199021391621,5243422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w257,w2,w327,w4,w1,w5,w38],[w2,w327,w4,w1,w5,w38,w328],[w2,w327,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 205 [30399327486414326,18180202596646899648,2753577543336438816,17568787360647620150,2786712018181569805,3246521121531240448,157727304211104304,12394563416278958562,437236193559176736,2441105531642364494,2938812341030748689,16189317033096154252,7378503679894229282,437236193559045723,13487070806768879150,17339454612983251187,221506250811424929,2441129066844197406,248480510247441]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w235,w2,w327,w4,w1,w5,w38,w225],[w2,w4,w209,w5,w38,w328],[w329,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 176 [12758991523074367841,13919536912761162528,27306259627509016,795784601784943077,2165702578489274629,14988081816053547009,15203239950778499557,342304431491909487,8060887873933614126,13910236892540005400,13482564854014394642,810087938632189137,2017619231715144416,16149446408206926097,1280676149110837697,287676699129086401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w2,w4,w1,w5,w38,w366,w225],[w2,w4,w1,w5,w366,w225],[w257,w2,w4,w1,w5,w38,w217,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 174 [1598239175744685542,17722260495156711788,1351890417559336434,3176691450315321644,12775898166236201697,855123934187351563,1585273667487576800,1351607786767769697,1143962757622530753,12818037391549534080,1445408935104183284,12397030746304548625,1497463444139393265,13839733389580550385,3259499277702205722,74325960799879665,4300085775]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w257,w2,w4,w1,w5,w217,w225],[w2,w4,w1,w5,w38,w217,w225],[w2,w4,w1,w5,w217,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 255 [9818128439562008828,15361211175624753425,4683681761731067842,3510572616757758795,9428497970760971279,1783694526787620741,3797428618625859825,1243260889336854463,3247469943436550081,3265902607368188629,2167552023212265803,15889500125430071544,9291736929081723919,15123581166819546817,1733627186994524642,1157619722273427246,3319945996136172318,15112695865591255341,2144524085862088466,792912890649717520,3282015322676203697,13903941088601670360,5412813834635243800,6048642228505278399,15326544292870167343,15068287437956632850,1490995756857077986,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w257,w2,w223,w4,w1,w5,w225],[w257,w2,w4,w209,w5,w38,w225],[w257,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 241 [15280710181098348028,951060031023939037,3602812766225693709,18223239812720898549,1124963862489125903,17518820870097325528,17356268850528703793,2277884849208636900,4161565508968929731,14067770847504840019,3599838405740727610,5989562533786104309,12890645413634462495,12955642331548286981,17380501070912360283,729313356893917590,13912956256361930316,8031030105904008196,2234649202322032379,13691999068679343626,17293891069350699164,1684124518584064,16352605001868179983,7204012347408839743,6858502849253367372,68450182022267888,9436782416431653104,17455842247737143452,45300570295924237]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w235,w257,w2,w4,w1,w5,w38,w225],[w2,w213,w4,w209,w5,w38,w225],[w2,w4,w209,w214,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 295 [13817238343535079697,14033518542881297936,8549887785384978,795819786157031909,5693957326183138821,6897532974170971663,6567925775280846065,5040005287943235826,3526807309180319003,5700179585110320207,17684902306441703861,13600183713984941890,15177694694702304044,67571294364912932,7274004933019956831,12889918901658469109,1104366316809233137,15284638854660086563,6304787806287110927,17527660789305569714,5025668990597655609,7286257670955487711,6484638020988157932,9940830286223155180,17473711426154135236,4539896241159795828,11741988084641947897,4576769157517553459,11479129499540653047,1085029138970951498,11458506922668110862,14752610009427678380,1133706219484348620,16860931483866443006,14937421678260768580,1560256324]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w221,w2,w4,w209,w5,w38,w225],[w312,w2,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 226 [12738026001506563506,201665776052490021,16080701693887295663,15756352512667358065,7884966013239774134,4666305800932867003,907226773799602164,17585466704701083645,8499529391006598348,18240615479291279743,18117820578740237026,2660770848188428051,15312765540440931572,4827114380781944111,10046115155481690591,2158271085336977243,4824987511612476360,18209121847464703759,15225911105847701681,17802618223347826100,16107996108737973104,12318349795090018961,13155541777756397451,16108122045769366968,6888248204940236945,15796817555934358266,1096828198969397747,14822994932974452560,16095226388163703011,10040169667042524305,4382513103278559]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w2,w4,w209,w5,w38,w335,w225],[w2,w4,w209,w280,w5,w38],[w232,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 192 [11363788882988113401,16882339115849743743,1558772230304914193,18067795525949841198,17411231353049938461,2590380856454603255,17379009233555403947,14632226735880315158,1086751029390613169,13527424640395951019,189396377430029942,17827323206495504959,17297360657045167881,544842832892190917,10304249897673558960,16202529655335074487,14775733000300847206,14627795356125688544,6553809996890595328,16153304844651565535,128895226561]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w2,w4,w209,w5,w38,w278],[w235,w2,w4,w209,w5,w38,w225],[w235,w2,w4,w209,w5,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 191 [7124728283050018278,16797854322331021727,644824675257328096,16577170420904403424,1563049655511591392,12807017581358689297,27028083342969515,11481414903511259808,12295295503616712191,1919062258888008176,17387847160010050218,10354040985441431472,12371875993151541009,8026099956384993024,2809998787821596514,3024917184123137798,18383429323142657487,18383423931139399921,45047724503638257,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w2,w4,w367,w1,w5,w38,w225],[w2,w368,w4,w1,w5,w38,w225],[w4,w1,w5,w230,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 192 [15050808734054626220,13623368042155043902,1067598306756917689,1221848002811170560,18234499362350930843,1221003478744035601,16085654710009258207,17343409455547220192,1004631542817939272,17622477592767179550,18305356640285752589,7830684489667232258,12889547508417718514,207410774724704697,13518587980861739520,3098670324199574450,2499826618873873072,1314494474623508491,17298291126400057886,12816996087442938763,14528857640363057394,11208322442647698893,17337693751119296703,18077620380308336779,26465313010522637]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w2,w4,w1,w5,w338,w38,w225],[w369,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 156 [17994621661763288335,14776028931968401504,1108163751014960950,11173696621508414925,278158715950859163,17562802206282944382,14535333573891427853,6776896031022844349,13249835698589007915,12889349415539425584,7562213354501185026,12879058722969644204,3099233010282526155,193667020894548480,13393950666683198254,3061998155790777,415064685468831170,16153789206903251518,15]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w2,w4,w1,w5,w38,w347,w225],[w2,w4,w308,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 151 [6987820502689079545,1640120604631817984,14847789492511796241,1004617232541522843,17153633605817393630,12775918423781610976,12613703904936414491,3151959744146292237,7380324890748584112,6995779096940537542,3187989553081283808,11240437048957338385,12682415886552505275,12732997618557266690,808028754793140496,12759476061855723520,67007189505597193]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w2,w370,w4,w1,w5,w38,w225],[w2,w4,w1,w5,w38,w297,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 134 [27030284006745798,3150754758017814880,12694239978715045051,12682148790812745730,2585167520260434690,6921997584940532241,1639700457847128158,11177668132659620881,1351890357162401691,1500509419757297964,17302563620962750907,13537867758921572602,47289740032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w2,w371,w4,w1,w5,w38,w225],[w331,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 153 [27032483030001350,3149646450297016672,12694239987304979643,12682148790812745730,2441052315273136896,71496916791206369,17356644267282294470,17356610162147397875,17369029175988125699,3238034918265171,27030282188816560,3535098173507113312,940672954670891488,17356610734553292849,18302786132722518467,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w2,w4,w356,w1,w5,w38,w225],[w2,w372,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 171) (nx := stop_x_7) (decHints stop_P 233 [7796508774305117100,16073612120317890348,17649852470295119088,13961459857377713360,3535098173289840914,3184539584113066972,14678180124042642193,3110908928505691058,12901436348170968067,16073626074143002640,16081259229244093936,2021601734680561136,1279334744742173713,2504683280632301250,8002322342817750444,999076798114357005,3179944917571399903,13500714303483547948,3110864187324484530,72106044255425202,805019537385763522,2238866442057164226,3182937917903474967,13983999858631990285,941548240094958274,1949795653791060178]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ stop_d_8_16) ++ (stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 stop_l_8_16) (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 53 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w2,w22,w4,w1,w5,w38,w225],[w35,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 142 [13865464151903504064,13555724494215180294,1020942734134805218,3138742792881942528,49540441741918896,10308169698187992926,16131010248968257067,13326396618054698416,424099092190137849,16336455807332805678,13470511726767833088,792641432873609986,13425120105019536864,16187342020980703970,13470512344890019313,18288494323805596418,12614004087283813133,2163384458216725659]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w2,w4,w1,w5,w38,w111,w225],[w323,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 193 [17735092826795210271,5743486041851305968,7057669186169627131,18108891598584869228,16130801985691521377,2242242707471596784,17226147564437561527,17365615232125362353,3454537712207207345,991320504209043736,1004616914124673713,10588772751005912015,13969899897881731825,7818802140934009334,18136483693417532939,3103751726078943089,104129297864765660,14420304971177259265,9363951006510973434,808112219118564207,8003320884376071947,15924462188754107075,8210309226452402399,15275576819503074827,17356624525059420383,864425034814436095,17009516477738000158,965229873931]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w2,w327,w4,w1,w5,w38,w225],[w2,w4,w1,w5,w38,w225,w328]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 181 [8046925812823684806,508740485421231972,7237113554217137263,14343807514299074220,17295809871873625016,841047417983537181,2237071245457829804,1120424824000160510,17302455980591800071,1120272811985731794,17802602268856880903,72584290433237110,15446650662481420460,1689727607266661,7782227590154408285,198460482479115360,2219199294177414447,2157448788172541120,10235468895335723040,12682148842916806699,212736]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w373,w2,w4,w1,w5,w38,w225],[w257,w2,w4,w1,w5,w38,w225],[w2,w4,w209,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 233 [508625746773018304,2159141819999042334,49539780629757984,3108448292037360,1585273666414648928,1237396991136358497,15066461464018739244,17581841204641857030,67554459558081551,1081140660204191759,194797362317488128,18252973794824765680,12175499043282358258,17638083108586588939,68895144375438579,17640387555323016176,13839385753705991411,134897011169227715,2270078299297812228,1097752688076006142,17298110668540481280,17564055040039997184,16158948380710400000,17325318862421393649,14684847845286834035,139742407564996512,6890731502654448880,17350975939675923664,3387057706945675395,9203]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w207,w2,w4,w1,w5,w38,w225],[w2,w4,w1,w280,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 156 [30399318990980800,842173224539175152,2173843526060470459,1005712152499975648,11212780057586163660,16149357420818530783,13115009449299287537,12817257329672106466,16144102970968027618,17726978159375594163,7784963891642758811,30406720076422128,17429102042485370411,1972384736964637,1004833437462235839,13496740392755584222,2157754992234077680,17325380685738580848,6845665132378513539,194411858584338435,30]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w232,w2,w4,w1,w5,w38,w225],[w2,w4,w1,w5,w38,w225,w278]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 154 [5039528446884447936,13478072682492129280,12694275287660224256,16334749365890452226,2163435775787228768,3134538299049771487,13970924570426813470,17741727662715154,16581694050666425134,7795170069562023941,12817277623462182912,16160308406996103648,799091931264116466,17300283162323064560,13524515289864085533,16191197125123375584,965026188035]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w235,w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 53) (nx := stop_x_8) (decHints stop_P 102 [14330187869513238209,16072767992307851030,14677718459524017964,12682894299608671986,17750645834684173056,17322373960940582482,27268667620920150,16070654722409719542,10588156996863523585,5976386588105444875,3415688324512941679,13145817055695479795,792880588989858272,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w5,w38,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 33 [12877531993545703020,3389963635358680306,3417875677740765944,2246085594590604208,17343695365005832890,225]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14111751355571315319
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 9) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127583__k13

theorem PEqualNP.Outside.V_meta_127583__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111751355571315319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14111751355571315319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127583__k13.upper, PEqualNP.Outside.V_meta_127583__k13.lower⟩
