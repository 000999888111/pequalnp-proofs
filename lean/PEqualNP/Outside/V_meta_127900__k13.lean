import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127900__k13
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


def w0 : Nat := 0xaaaa

def w1 : Nat := 0xcccc

def w2 : Nat := 0xf0f0

def w3 : Nat := 0xf0f0f0f0

def w4 : Nat := 0xffff0000

def w5 : Nat := 0x888800008888

def w6 : Nat := 0xaaaa0000aaaa

def w7 : Nat := 0xcccc0000cccc

def w8 : Nat := 0xf0f00000f0f0

def w9 : Nat := 0xff000000ff00

def w10 : Nat := 0xffff00000000

def w11 : Nat := 0xa000a000a000a

def w12 : Nat := 0x88008800880088

def w13 : Nat := 0xaa00aa00aa00aa

def w14 : Nat := 0xcc00cc00cc00cc

def w15 : Nat := 0xee00ee00ee00ee

def w16 : Nat := 0xf000f000f000f0

def w17 : Nat := 0xfa00fa00fa00fa

def w18 : Nat := 0xfc00fc00fc00fc

def w19 : Nat := 0xff000000ff0000

def w20 : Nat := 0x202020202020202

def w21 : Nat := 0x2aa02aa02aa02aa

def w22 : Nat := 0x300030003000300

def w23 : Nat := 0x500050005000500

def w24 : Nat := 0x50a050a050a050a

def w25 : Nat := 0xa000a000a000a00

def w26 : Nat := 0xa0a0a0a0a0a0a0a

def w27 : Nat := 0xaaa0aaa0aaa0aaa

def w28 : Nat := 0xb0a0b0a0b0a0b0a

def w29 : Nat := 0xc0c0c0c0c0c0c0c

def w30 : Nat := 0xccc0ccc0ccc0ccc

def w31 : Nat := 0xd0c0d0c0d0c0d0c

def w32 : Nat := 0xe0e0e0e0e0e0e0e

def w33 : Nat := 0xf000f000f000f00

def w34 : Nat := 0xf080f080f080f08

def w35 : Nat := 0xf0a0f0a0f0a0f0a

def w36 : Nat := 0xf0c0f0c0f0c0f0c

def w37 : Nat := 0xf0e0f0e0f0e0f0e

def w38 : Nat := 0xff00ff00ff00ff0

def w39 : Nat := 0x2222222222222222

def w40 : Nat := 0x2222aaaa2222aaaa

def w41 : Nat := 0x2a2a2a2a2a2a2a2a

def w42 : Nat := 0x3030303030303030

def w43 : Nat := 0x3232323232323232

def w44 : Nat := 0x3300330033003300

def w45 : Nat := 0x3322332233223322

def w46 : Nat := 0x3330333033303330

def w47 : Nat := 0x4444444444444444

def w48 : Nat := 0x4444cccc4444cccc

def w49 : Nat := 0x44cc44cc44cc44cc

def w50 : Nat := 0x4c4c4c4c4c4c4c4c

def w51 : Nat := 0x5050505050505050

def w52 : Nat := 0x50f050f050f050f0

def w53 : Nat := 0x5454545454545454

def w54 : Nat := 0x5500550055005500

def w55 : Nat := 0x5544554455445544

def w56 : Nat := 0x5550555055505550

def w57 : Nat := 0x55aa55aa55aa55aa

def w58 : Nat := 0x7777000077770000

def w59 : Nat := 0x7777777777770000

def w60 : Nat := 0x8888000088880000

def w61 : Nat := 0x8888888888888888

def w62 : Nat := 0x8888cccc8888cccc

def w63 : Nat := 0x88aa88aa88aa88aa

def w64 : Nat := 0xa0a0a0a0a0a0a0a0

def w65 : Nat := 0xa0a0aaaaa0a0aaaa

def w66 : Nat := 0xa0aaa0aaa0aaa0aa

def w67 : Nat := 0xa2a2a2a2a2a2a2a2

def w68 : Nat := 0xa8a8a8a8a8a8a8a8

def w69 : Nat := 0xaa00aa00aa00aa00

def w70 : Nat := 0xaa88aa88aa88aa88

def w71 : Nat := 0xaaa0aaa0aaa0aaa0

def w72 : Nat := 0xaaa8aaa8aaa8aaa8

def w73 : Nat := 0xaaaa0000aaaa0000

def w74 : Nat := 0xaaaa2222aaaa2222

def w75 : Nat := 0xaaaaa0a0aaaaa0a0

def w76 : Nat := 0xaaaaaaaaaaaa0000

def w77 : Nat := 0xaaaaaaaaaaaaaaaa

def w78 : Nat := 0xab00ab00ab00ab00

def w79 : Nat := 0xafaaafaaafaaafaa

def w80 : Nat := 0xb0b0b0b0b0b0b0b0

def w81 : Nat := 0xc0c0c0c0c0c0c0c0

def w82 : Nat := 0xc0c0ccccc0c0cccc

def w83 : Nat := 0xc4c4c4c4c4c4c4c4

def w84 : Nat := 0xcc88cc88cc88cc88

def w85 : Nat := 0xccc0ccc0ccc0ccc0

def w86 : Nat := 0xcccc0000cccc0000

def w87 : Nat := 0xcccc4444cccc4444

def w88 : Nat := 0xccccc0c0ccccc0c0

def w89 : Nat := 0xcccccccccccc0000

def w90 : Nat := 0xcccccccccccccccc

def w91 : Nat := 0xcceecceecceeccee

def w92 : Nat := 0xcececececececece

def w93 : Nat := 0xcfcccfcccfcccfcc

def w94 : Nat := 0xdcdcdcdcdcdcdcdc

def w95 : Nat := 0xdd00dd00dd00dd00

def w96 : Nat := 0xddccddccddccddcc

def w97 : Nat := 0xe0e0e0e0e0e0e0e0

def w98 : Nat := 0xeaeaeaeaeaeaeaea

def w99 : Nat := 0xecececececececec

def w100 : Nat := 0xee00ee00ee00ee00

def w101 : Nat := 0xeecceecceecceecc

def w102 : Nat := 0xeeeeeeeeeeeeeeee

def w103 : Nat := 0xf000f000f000f000

def w104 : Nat := 0xf000f0f0f000f0f0

def w105 : Nat := 0xf0a0f0a0f0a0f0a0

def w106 : Nat := 0xf0f00000f0f00000

def w107 : Nat := 0xf0f0f0f0f0f00000

def w108 : Nat := 0xf0f0f0f0f0f0f0f0

def w109 : Nat := 0xf0f0fffff0f00000

def w110 : Nat := 0xf0f2f0f2f0f2f0f2

def w111 : Nat := 0xf0faf0faf0faf0fa

def w112 : Nat := 0xf2f0f2f0f2f0f2f0

def w113 : Nat := 0xf2f2f2f2f2f2f2f2

def w114 : Nat := 0xf8f8f8f8f8f8f8f8

def w115 : Nat := 0xfaaafaaafaaafaaa

def w116 : Nat := 0xfaf0faf0faf0faf0

def w117 : Nat := 0xfafafafafafafafa

def w118 : Nat := 0xfc00fc00fc00fc00

def w119 : Nat := 0xfcccfcccfcccfccc

def w120 : Nat := 0xfcfcfcfcfcfcfcfc

def w121 : Nat := 0xfeaafeaafeaafeaa

def w122 : Nat := 0xfef0fef0fef0fef0

def w123 : Nat := 0xfefefefefefefefe

def w124 : Nat := 0xff00ff00ff00ff00

def w125 : Nat := 0xff0aff0aff0aff0a

def w126 : Nat := 0xff0eff0eff0eff0e

def w127 : Nat := 0xff0fff00ff0fff00

def w128 : Nat := 0xff22ff22ff22ff22

def w129 : Nat := 0xff54ff54ff54ff54

def w130 : Nat := 0xff88ff00ff88ff00

def w131 : Nat := 0xff88ff88ff88ff88

def w132 : Nat := 0xffaaffaaffaaffaa

def w133 : Nat := 0xffccffccffccffcc

def w134 : Nat := 0xffeeffeeffeeffee

def w135 : Nat := 0xfff0fff0fff0fff0

def w136 : Nat := 0xfffcfffcfffcfffc

def w137 : Nat := 0xffff0000ffff0000

def w138 : Nat := 0xffff8888ffff8888

def w139 : Nat := 0xffffa0a0ffffa0a0

def w140 : Nat := 0xffffc0c0ffffc0c0

def w141 : Nat := 0xfffff000fffff000

def w142 : Nat := 0xfffff0f0fffff0f0

def w143 : Nat := 0xffffff00ffffff00

def w144 : Nat := 0xffffffff00000000

def w145 : Nat := 0xffffffff00ff0000

def w146 : Nat := 0xffffffff77770000

def w147 : Nat := 0xffffffff88880000

def w148 : Nat := 0xffffffffaaaa0000

def w149 : Nat := 0xffffffffcccc0000

def w150 : Nat := 0xfffffffff000f000

def w151 : Nat := 0xfffffffff0f00000

def w152 : Nat := 0xfffffffff0f0f0f0

def w153 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,32]
def n3_QM : List Nat := [1,2,4,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w61,w64],[w26,w39]]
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
def n3_d2_0 : List (List Nat) := [[w61,w77,w108],[w26,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 32 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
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

def n6_T : Nat := 0x3e3e3e3e3e3e3e3e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32]
def n6_QM : List Nat := [1,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w90,w113]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w90,w102,w108],[w26,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 64 [1]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n9_T : Nat := 0xeea0eea0eea0eea
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n9_B n6_B n6_L (by decide +kernel)
def n9_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800]
def n9_QM : List Nat := [1,4,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n12_T : Nat := 0xffe0ffe0ffe0ffe
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n12_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)

def n16_T : Nat := 0x2c2c2c2c2c2c2c2c
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32]
def n16_QM : List Nat := [1,2,16,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 31 3 5 32 0x421 0x7fff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w90,w97],[w94,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 2 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w90,w102,w108],[w39,w90,w108],[w64,w90,w108],[w51,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 2) (nx := n16_x1) (hintWords 2 64 [2]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 4 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 4) (nx := n16_x2) (hintWords 4 32 [0xe4]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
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

def n18_T : Nat := 0x2e2e2e2e2e2e2e2e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,32]
def n18_QM : List Nat := [1,16,64,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d2_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 1) rfl rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 1 = n18_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 3 :=
  lowSearch n18_B n18_l2 (by decide +kernel)

def n19_T : Nat := 0x1e1e1e1e1e1e1e1e
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,16]
def n19_QM : List Nat := [1,32,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 15 4 4 16 0x1111 0xffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w102,w108]]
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
def n19_d2_0 : List (List Nat) := [[w77,w102,w108],[w102,w108],[w39,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [0]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 3 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 3) (nx := n19_x2) (hintWords 8 21 [0x5458]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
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

def n20_T : Nat := 0x6a6a6a6a6a6a6a6a
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,32,64]
def n20_QM : List Nat := [1,4,16,0x80]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w77,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w77,w81,w90],[w77,w81],[w29,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 3 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 3) (nx := n20_x2) (hintWords 8 21 [0x5458]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x606060606060606
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4]
def n21_QM : List Nat := [1,8,16,32,64,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 63 2 6 64 65 0xfff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d1_0 : List (List Nat) := [[w117,w120],[w26,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1_0 : LevelN true n21_T 1 n21_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_d1 : List (List Nat) := n21_d1_0
theorem n21_l1 : LevelN true n21_T 1 n21_d1 := n21_l1_0
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 2 = n21_d1.length := by decide +kernel
def n21_d2_0 : List (List Nat) := [[w77,w108,w120],[w26,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 2) (nx := n21_x1) (hintWords 2 64 [2]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 2 = n21_d2.length := by decide +kernel
def n21_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 2) (nx := n21_x2) (hintWords 4 32 [0xc6]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0x6fa06fa06fa06fa
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n22_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s4 : SliceProp true n22_R n22_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n22_B n21_B n21_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
  · exact n22_s4
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(0,[]),(3,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400]
def n22_QM : List Nat := [1,4,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d5_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x50240925b71b090,0x1249209]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 1 = n22_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 :=
  lowSearch n22_B n22_l5 (by decide +kernel)

def n23_T : Nat := 0x1a1a1a1a1a1a1a1a
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,16]
def n23_QM : List Nat := [1,4,32,64,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 31 3 5 32 0x421 0x7fff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w77,w80],[w98,w108]]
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
def n23_d2_0 : List (List Nat) := [[w77,w102,w108],[w47,w77,w108],[w77,w81,w108],[w42,w77,w108]]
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
def n23_d3_0 : List (List Nat) := [[w77,w90,w108]]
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

def n25_T : Nat := 0x256025602560256
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n25_B n23_B n23_L (by decide +kernel)
def n25_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,16,64,0x200]
def n25_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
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

def n26_T : Nat := 0x7e007e007e007e0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n26_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n26_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n26_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n26_B n23_B n23_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[2,0,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[0]],[5,6,7,8,9,10],[0,1,2,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [32,64,0x80,0x100,0x200,0x400]
def n26_QM : List Nat := [1,2,4,8,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w16,w33,w77,w90],[w108,w115,w119,w124],[w27,w108,w119,w124],[w27,w30,w108,w124],[w38,w77,w90,w108],[w38,w77,w90,w124],[w71,w85,w108,w124],[w46,w71,w108,w124],[w46,w56,w108,w124],[w16,w38,w77,w90],[w33,w38,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 11 = n26_d3.length := by decide +kernel
def n26_d4_0 : List (List Nat) := [[w77,w90,w103,w108,w124],[w77,w90,w108,w124,w135],[w16,w77,w90,w108,w124],[w33,w77,w90,w108,w124],[w77,w103,w108,w119,w124],[w27,w90,w103,w108,w124],[w16,w77,w90,w103,w124],[w33,w77,w90,w103,w108],[w77,w90,w103,w108,w135],[w77,w90,w103,w124,w135],[w71,w90,w108,w124,w135],[w46,w77,w108,w124,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 11) (nx := n26_x3) (hintWords 16 16 [0x7603654413023120,0xcb3ba0984040]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4_1 : List (List Nat) := [[w16,w77,w90,w108,w135],[w33,w77,w90,w124,w135],[w16,w33,w77,w90,w108],[w16,w33,w77,w90,w124],[w16,w33,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_1 : LevelN true n26_T 4 n26_d4_1 :=
  levelStep_fast (nl := 11) (nx := n26_x3) (hintWords 16 16 [0xed984040]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := (n26_d4_0 ++ n26_d4_1)
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := (LevelN_append n26_l4_0 n26_l4_1)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 17 = n26_d4.length := by decide +kernel
def n26_d5_0 : List (List Nat) := [[w77,w90,w103,w108,w124],[w77,w90,w108,w124,w135],[w16,w77,w90,w108,w124],[w33,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 17) (nx := n26_x4) (hintWords 64 10 [0x43002242019002,0x1cb18a043683048,0x20023822ca34c,0x4f0430437c3020,0x240644745034c,0x15010a0c1043080,0xc20000944d240a,0x4912c42c5443041,0x513]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 4 = n26_d5.length := by decide +kernel
def n26_d6_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 :=
  levelStep_fast (nl := 4) (nx := n26_x5) (hintWords 8 21 [0x42cb2cb082082042,0x1f5]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6 : List (List Nat) := n26_d6_0
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := n26_l6_0
def n26_x6 := toC16 n26_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len6 : 1 = n26_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 7 :=
  lowSearch n26_B n26_l6 (by decide +kernel)

def n27_T : Nat := 0xe8e8e8e8e8e8e8e8
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,32,64,0x80]
def n27_QM : List Nat := [1,2,4,16]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 4 4 16 0x1111 0xffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xeae8eae8eae8eae8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n28_B n27_B n27_L (by decide +kernel)
def n28_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,16,0x100,0x400,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n30_T : Nat := 0x1e001e001e001e
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n21_B n21_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16]
def n30_QM : List Nat := [1,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)

def n32_T : Nat := 0x6e6e6e6e6e6e6e6e
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64]
def n32_QM : List Nat := [1,16,0x80]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 7 5 3 8 0x1249 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w67,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 1 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w64,w77,w90],[w26,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 1) (nx := n32_x1) (hintWords 2 64 [1]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 2) (nx := n32_x2) (hintWords 4 32 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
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

def n33_T : Nat := 0x6fe06fe06fe06fe
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n33_B n21_B n21_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400]
def n33_QM : List Nat := [1,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w77,w90,w102,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
def n33_d5_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 1) (nx := n33_x4) (hintWords 8 21 [0x2010099640201461,0xd3]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0xacacacacacacacac
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,0x80]
def n34_QM : List Nat := [1,2,16,64]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 15 4 4 16 0x1111 0xffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d2_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 1) rfl rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 1 = n34_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 3 :=
  lowSearch n34_B n34_l2 (by decide +kernel)

def n35_T : Nat := 0xeee2eee2eee2eee2
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n35_B n34_B n34_L (by decide +kernel)
def n35_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n35_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0xbcbcbcbcbcbcbcbc
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,16,32,0x80]
def n36_QM : List Nat := [1,2,64]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 7 5 3 8 0x1249 0x7fff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w50,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1_0 : LevelN true n36_T 1 n36_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_d1 : List (List Nat) := n36_d1_0
theorem n36_l1 : LevelN true n36_T 1 n36_d1 := n36_l1_0
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 1 = n36_d1.length := by decide +kernel
def n36_d2_0 : List (List Nat) := [[w61,w90,w108],[w47,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 1) (nx := n36_x1) (hintWords 2 64 [1]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 2 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 2) (nx := n36_x2) (hintWords 4 32 [0xe4]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x7e607e607e607e6
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x5555,3,[1,3,2],false) :=
  mkSlice (w := 0) n37_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n37_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n37_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n37_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n37_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0x5555,3,[1,3,2],false),(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,3,[3,0,2],true),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,0,1)]),(5,[(3,0,1)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,32,64,0x80,0x100,0x200,0x400]
def n37_QM : List Nat := [1,8,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w102,w108,w114,w124],[w34,w77,w90,w124],[w15,w61,w108,w124],[w77,w90,w108,w126],[w35,w77,w90,w125]]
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
def n37_d4_0 : List (List Nat) := [[w77,w90,w108,w114,w124],[w77,w90,w108,w124,w131],[w61,w102,w108,w124],[w61,w77,w108,w124,w133],[w26,w90,w102,w108,w124],[w32,w77,w90,w108,w124],[w15,w77,w90,w108,w124],[w77,w90,w108,w113,w124],[w77,w90,w108,w124,w128],[w39,w90,w108,w117,w124],[w13,w47,w90,w108,w124],[w13,w90,w108,w117,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 5) (nx := n37_x3) (hintWords 16 16 [0xa5b01a10810948]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_1 : List (List Nat) := [[w17,w77,w90,w108,w124],[w77,w90,w108,w124,w125],[w77,w90,w108,w125],[w26,w90,w108,w124,w132],[w35,w77,w90,w108,w124],[w35,w77,w90,w124],[w77,w90,w108,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_1 : LevelN true n37_T 4 n37_d4_1 :=
  levelStep_fast (nl := 5) (nx := n37_x3) (hintWords 16 16 [0x6c60465c616]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := (n37_d4_0 ++ n37_d4_1)
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := (LevelN_append n37_l4_0 n37_l4_1)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 19 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w61,w77,w90,w108,w124],[w77,w90,w102,w108,w124],[w39,w77,w90,w108,w124],[w77,w90,w108,w117,w124],[w26,w77,w90,w108,w124],[w77,w90,w108,w124,w132],[w13,w77,w90,w108,w124],[w77,w90,w108,w124,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 19) (nx := n37_x4) (hintWords 64 10 [0x240100200040000,0x2c078000a080140,0x301041040282002,0x4504d0447c3000,0x1003c004000004e,0x11080000140400,0x41040100441943,0x450000c10424c1,0x400800c0000054,0xc145000595000,0x5e1c4017100000,0x420410401405c1,0x6010440441860c1,0x800c0000000641,0x13480040100680,0xc2040040140000,0x1041441441040c2]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 8 = n37_d5.length := by decide +kernel
def n37_d6_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 :=
  levelStep_fast (nl := 8) (nx := n37_x5) (hintWords 32 12 [0x2b9a52316492928,0x291e42daa525264]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)

def n40_T : Nat := 0x2cec2cec2cec2cec
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n18_B n18_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n40_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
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

def n43_T : Nat := 0x2eee2eee2eee2eee
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n18_B n18_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n43_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)

def n44_T : Nat := 0x1efe1efe1efe1efe
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n32_B n32_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n44_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0x6aea6aea6aea6aea
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n32_B n32_L (by decide +kernel)
def n45_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n45_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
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

def n49_T : Nat := 0x78a078a078a078a
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n49_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n49_B n32_B n32_L (by decide +kernel)
def n49_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n49_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w61,w77,w114,w124],[w13,w61,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 2 = n49_d3.length := by decide +kernel
def n49_d4_0 : List (List Nat) := [[w61,w77,w108,w124],[w69,w77,w90,w108,w124],[w13,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 2) (nx := n49_x3) (hintWords 8 21 [0x5a10501]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 3 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 3) (nx := n49_x4) (hintWords 8 21 [0x125b6c61430c1221,0x36d9]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)

def n51_T : Nat := 0x8777a0008777a
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n51_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n51_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xffff,5,[2,3,0,1],false) :=
  mkSlice (w := 0) n51_B n44_B n44_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaaaaaa,4,[4,1,2,3],true),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xffff,5,[2,3,0,1],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(2,[]),(2,[(0,0,3)]),(2,[(2,0,3)]),(3,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,3,4,5,6,8,9,10,12,13,14,19],[0,2,7,11,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x80000]
def n51_QM : List Nat := [1,4,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 7 7 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d6_0 : List (List Nat) := [[w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x12461851030c1211,0x6d9b6db6d9249249,0x6db6]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
def n51_d6 : List (List Nat) := n51_d6_0
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := n51_l6_0
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 1 = n51_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 7 :=
  lowSearch n51_B n51_l6 (by decide +kernel)

def n52_T : Nat := 0x8aa08aa08aa08aa0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n36_B n36_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n52_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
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

def n53_T : Nat := 0xe888e888e888e888
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n53_B n27_B n27_L (by decide +kernel)
def n53_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [8,0x80,0x800,0x2000,0x4000,0x8000]
def n53_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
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

def n63_T : Nat := 0x662066206620662
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n63_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xcccc,4,[2,3,0],false) :=
  mkSlice (w := 2) n63_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n63_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n63_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n63_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n63_B n21_B n21_L (by decide +kernel)
def n63_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(0,[]),(2,[]),(4,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[1,5,6,9,10],[0,2,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,32,64,0x200,0x400]
def n63_QM : List Nat := [1,4,8,16,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d5_0 : List (List Nat) := [[w47,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x3a9584c0c0]) n63_cfg (LevelN_nil true n63_T 4) rfl rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 1 = n63_d5.length := by decide +kernel
def n63_d6_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 1) (nx := n63_x5) (hintWords 8 21 [0x4085044a9584cc03,81]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 1 = n63_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 7 :=
  lowSearch n63_B n63_l6 (by decide +kernel)

def n64_T : Nat := 0x3e003e003e003e
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n64_B n21_B n21_L (by decide +kernel)
def n64_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n64_s0
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,4,8,16,32]
def n64_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 :=
  lowSearch n64_B n64_l4 (by decide +kernel)

def n65_T : Nat := 0xefa0efa0efa0efa
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n65_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n65_B n6_B n6_L (by decide +kernel)
def n65_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n65_s0
  · exact n65_s1
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n65_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n65_cfg (LevelN_nil true n65_T 3) rfl rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 1 = n65_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 5 :=
  lowSearch n65_B n65_l4 (by decide +kernel)

def n66_T : Nat := 0x3e3e2e003e3e2e
def n66_R : List Nat := [0,1,2,3,4]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n66_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0xf0f0f0f0,5,[0,3,4,1],false) :=
  mkSlice (w := 4) n66_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n66_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s4 : SliceProp true n66_R n66_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n66_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s5 : SliceProp true n66_R n66_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n66_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s6 : SliceProp true n66_R n66_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n66_B n64_B n64_L (by decide +kernel)
def n66_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,3,4,1],false),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[0,3,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
  · exact n66_s4
  · exact n66_s5
  · exact n66_s6
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(4,[]),(6,[]),(0,[]),(3,[]),(5,[]),(0,[(3,0,1)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,2,3,5,9,10,11,12,13,17,18,19,20,21],[0,4,6,7,8,14,15,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,4,8,32,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n66_QM : List Nat := [1,16,64,0x80,0x100,0x4000,0x8000,0x10000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d7_0 : List (List Nat) := [[w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_0 : LevelN true n66_T 7 n66_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x12337aa561304920,0x26a967146e6c5487]) n66_cfg (LevelN_nil true n66_T 6) rfl rfl (by decide +kernel)
def n66_d7 : List (List Nat) := n66_d7_0
theorem n66_l7 : LevelN true n66_T 7 n66_d7 := n66_l7_0
def n66_x7 := toC16 n66_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len7 : 1 = n66_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 8 :=
  lowSearch n66_B n66_l7 (by decide +kernel)

def n77_T : Nat := 0x2e002e002e002e
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
def n77_Z : List SliceD := []
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by simp [n77_Z]
def n77_C : List (Nat × List (Nat × Nat × Nat)) := []
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [2,4,8,32]
def n77_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d3_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l3_0 : LevelN true n77_T 3 n77_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n77_cfg (LevelN_nil true n77_T 2) rfl rfl (by decide +kernel)
def n77_d3 : List (List Nat) := n77_d3_0
theorem n77_l3 : LevelN true n77_T 3 n77_d3 := n77_l3_0
def n77_x3 := toC16 n77_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len3 : 1 = n77_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 4 :=
  lowSearch n77_B n77_l3 (by decide +kernel)

def n78_T : Nat := 0x2a3f2a002a3f2a
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0xcccccccc,4,[0,3,4,2],false) :=
  mkSlice (w := 2) n78_B n77_B n77_L (by decide +kernel)
def n78_Z : List SliceD := [(0xcccccccc,4,[0,3,4,2],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n78_s0
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[1,3,5,8,9,10,11,12,13,17,19,21],[0,2,4,6,7,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x200000]
def n78_QM : List Nat := [1,4,16,64,0x80,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d4_0 : List (List Nat) := [[w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_0 : LevelN true n78_T 4 n78_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n78_cfg (LevelN_nil true n78_T 3) rfl rfl (by decide +kernel)
def n78_d4 : List (List Nat) := n78_d4_0
theorem n78_l4 : LevelN true n78_T 4 n78_d4 := n78_l4_0
def n78_x4 := toC16 n78_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len4 : 1 = n78_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 5 :=
  lowSearch n78_B n78_l4 (by decide +kernel)

def n79_T : Nat := 0x22a022a022a022a
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n79_B n27_B n27_L (by decide +kernel)
def n79_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n79_s0
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[1,3,5,9],[0,2,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [2,8,32,0x200]
def n79_QM : List Nat := [1,4,16,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n79_cfg (LevelN_nil true n79_T 3) rfl rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 1 = n79_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 5 :=
  lowSearch n79_B n79_l4 (by decide +kernel)

def n80_T : Nat := 0x12a012a012a012a
def n80_R : List Nat := [0,1,2,3]
def n80_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n80_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n80_B n23_B n23_L (by decide +kernel)
def n80_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n80_s0
  · exact n80_s1
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(3,1,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2)]),(1,[(3,1,2)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[[],[1]],[1,3,5,8],[0,2,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [2,8,32,0x100]
def n80_QM : List Nat := [1,4,16,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 10 10 4095 4 12 4096 0x1001001001 0xffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d2_0 : List (List Nat) := [[w13,w24,w90],[w13,w31,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l2_0 : LevelN true n80_T 2 n80_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n80_cfg (LevelN_nil true n80_T 1) rfl rfl (by decide +kernel)
def n80_d2 : List (List Nat) := n80_d2_0
theorem n80_l2 : LevelN true n80_T 2 n80_d2 := n80_l2_0
def n80_x2 := toC16 n80_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len2 : 2 = n80_d2.length := by decide +kernel
def n80_d3_0 : List (List Nat) := [[w77,w90,w116,w124],[w35,w77,w90,w124],[w13,w54,w90,w108],[w35,w90,w102,w124],[w13,w90,w117,w135],[w13,w23,w90,w108],[w77,w90,w122,w124],[w37,w77,w90,w124],[w90,w113,w124,w132],[w13,w90,w113,w124],[w77,w90,w112,w124],[w77,w90,w110,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_0 : LevelN true n80_T 3 n80_d3_0 :=
  levelStep_fast (nl := 2) (nx := n80_x2) (hintWords 2 64 []) n80_cfg n80_l2 n80_len2 rfl (by decide +kernel)
def n80_d3_1 : List (List Nat) := [[w13,w90,w95,w108],[w26,w39,w120,w124],[w26,w45,w108,w124],[w13,w26,w33,w90],[w13,w90,w116,w124],[w77,w101,w116,w124],[w49,w77,w116,w124],[w90,w116,w124,w132],[w77,w90,w116,w133],[w33,w77,w101,w108],[w49,w52,w77,w124],[w57,w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_1 : LevelN true n80_T 3 n80_d3_1 :=
  levelStep_fast (nl := 2) (nx := n80_x2) (hintWords 2 64 [0]) n80_cfg n80_l2 n80_len2 rfl (by decide +kernel)
def n80_d3_2 : List (List Nat) := [[w35,w69,w77,w90],[w57,w90,w108,w124],[w36,w69,w77,w90],[w13,w35,w77,w90],[w77,w84,w105,w124],[w35,w77,w84,w124],[w35,w45,w77,w124],[w13,w57,w90,w108],[w54,w57,w90,w108],[w13,w90,w96,w108],[w13,w55,w90,w108],[w13,w36,w77,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_2 : LevelN true n80_T 3 n80_d3_2 :=
  levelStep_fast (nl := 2) (nx := n80_x2) (hintWords 16 16 [0xbac]) n80_cfg n80_l2 n80_len2 rfl (by decide +kernel)
def n80_d3_3 : List (List Nat) := [[w31,w77,w90,w124],[w77,w90,w108,w129],[w77,w78,w90,w108],[w77,w120,w133,w135],[w90,w108,w121,w124],[w21,w90,w108,w124],[w28,w77,w90,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_3 : LevelN true n80_T 3 n80_d3_3 :=
  levelStep_fast (nl := 2) (nx := n80_x2) (hintWords 16 16 [0x705b]) n80_cfg n80_l2 n80_len2 rfl (by decide +kernel)
def n80_d3 : List (List Nat) := ((n80_d3_0 ++ n80_d3_1) ++ (n80_d3_2 ++ n80_d3_3))
theorem n80_l3 : LevelN true n80_T 3 n80_d3 := (LevelN_append (LevelN_append n80_l3_0 n80_l3_1) (LevelN_append n80_l3_2 n80_l3_3))
def n80_x3 := toC16 n80_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len3 : 43 = n80_d3.length := by decide +kernel
def n80_d4_0 : List (List Nat) := [[w69,w77,w90,w108,w124],[w77,w90,w108,w124,w132],[w13,w77,w90,w108,w124],[w54,w77,w90,w108,w124],[w26,w77,w90,w117,w124],[w90,w102,w108,w117,w124],[w26,w90,w102,w108,w124],[w90,w102,w108,w124,w132],[w13,w90,w102,w108,w124],[w77,w90,w117,w124,w135],[w77,w90,w108,w123,w124],[w32,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_0 : LevelN true n80_T 4 n80_d4_0 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 64 10 [0x30c2c1d8004a035,0xeb93400c0002002,0x308a08e]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_1 : List (List Nat) := [[w77,w90,w100,w108,w124],[w77,w90,w108,w124,w134],[w15,w77,w90,w108,w124],[w23,w77,w90,w108,w124],[w26,w77,w92,w108,w124],[w77,w90,w92,w108,w124],[w77,w90,w113,w124],[w20,w77,w90,w108,w124],[w26,w77,w83,w108,w124],[w25,w77,w90,w108,w124],[w77,w90,w108,w124,w125],[w11,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_1 : LevelN true n80_T 4 n80_d4_1 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 128 9 [0x1e440b60241a80,0xa00fc103040c992,0x200b]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_2 : List (List Nat) := [[w77,w90,w95,w108,w124],[w26,w39,w90,w108,w124],[w26,w90,w108,w124,w132],[w13,w26,w90,w108,w124],[w26,w77,w90,w120,w124],[w26,w33,w77,w90,w124],[w13,w69,w90,w108,w124],[w69,w77,w90,w116,w124],[w77,w90,w101,w108,w124],[w77,w90,w116,w124],[w49,w69,w77,w108,w124],[w54,w69,w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_2 : LevelN true n80_T 4 n80_d4_2 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 128 9 [0x3e0204c3d2e00b00,0x32105970000cc1,0x1a3a04e1b3430d45,0x3002038d651e]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_3 : List (List Nat) := [[w69,w77,w90,w108,w132],[w69,w90,w108,w124,w132],[w69,w77,w90,w108,w133],[w33,w69,w77,w90,w108],[w13,w77,w90,w108,w132],[w54,w90,w108,w124,w132],[w77,w84,w108,w124,w132],[w35,w77,w90,w108,w124],[w35,w77,w90,w124,w132],[w35,w77,w90,w124],[w77,w90,w91,w108,w124],[w13,w54,w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_3 : LevelN true n80_T 4 n80_d4_3 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 128 9 [0x243c0119d908a6a1,0x3618012d01800f81,0x2286352a84e053a6,0x10a5]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_4 : List (List Nat) := [[w13,w54,w90,w108,w124],[w13,w54,w90,w108],[w13,w77,w90,w108,w133],[w13,w33,w77,w90,w108],[w77,w90,w96,w108,w124],[w68,w77,w90,w108,w124],[w53,w77,w90,w108,w124],[w77,w90,w120,w124,w135],[w77,w90,w108,w118,w124],[w77,w90,w108,w124,w136],[w18,w77,w90,w108,w124],[w22,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_4 : LevelN true n80_T 4 n80_d4_4 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 128 9 [0x39003eb3a56a94a3,0x2b80ab323d6ac,0x866c8000621982f,0x40824001]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_5 : List (List Nat) := [[w70,w77,w90,w108,w124],[w55,w77,w90,w108,w124],[w33,w77,w90,w124,w135],[w77,w90,w108,w133,w135],[w33,w77,w90,w108,w133],[w77,w85,w108,w124,w135],[w36,w77,w90,w108,w124],[w36,w77,w90,w124,w133],[w36,w77,w90,w124],[w77,w79,w90,w108,w124],[w63,w77,w90,w108,w124],[w77,w90,w93,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_5 : LevelN true n80_T 4 n80_d4_5 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 128 9 [0x1080188400b0035,0x1177c02d4820209,4]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4_6 : List (List Nat) := [[w33,w44,w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_6 : LevelN true n80_T 4 n80_d4_6 :=
  levelStep_fast (nl := 43) (nx := n80_x3) (hintWords 8 21 [32]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4 : List (List Nat) := ((n80_d4_0 ++ (n80_d4_1 ++ n80_d4_2)) ++ ((n80_d4_3 ++ n80_d4_4) ++ (n80_d4_5 ++ n80_d4_6)))
theorem n80_l4 : LevelN true n80_T 4 n80_d4 := (LevelN_append (LevelN_append n80_l4_0 (LevelN_append n80_l4_1 n80_l4_2)) (LevelN_append (LevelN_append n80_l4_3 n80_l4_4) (LevelN_append n80_l4_5 n80_l4_6)))
def n80_x4 := toC16 n80_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len4 : 73 = n80_d4.length := by decide +kernel
def n80_d5_0 : List (List Nat) := [[w77,w90,w102,w108,w124],[w26,w77,w90,w108,w124],[w69,w77,w90,w108,w124],[w77,w90,w108,w124,w132],[w13,w77,w90,w108,w124],[w54,w77,w90,w108,w124],[w77,w90,w108,w120,w124],[w77,w90,w108,w124,w133],[w33,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l5_0 : LevelN true n80_T 5 n80_d5_0 :=
  levelStep_fast (nl := 73) (nx := n80_x4) (hintWords 256 8 [0x100f000000570000,0x5c030057001211,0x6218171601151401,0x1e1d651b1a000101,0x6b21201f010e0000,0x252401010e012310,0x72000c2827010126,0x290100002c68742a,0xd2d0101751f2b73,0x31797a302d282f2e,0x33322f2e245a6d11,0x7e0017003400330d,0x350160017d01807f,0x38000a28320c3736,0xb3201218101006a,0x3a393228255b6e12,0xb333d85863c3b,0x2d0119870100623e,0x6f003b3a39332d0a,0x401d143f2601,0x8a0100010000,0x5c45444342014100,0x8a476a17463c3000,0x4991009100000000,0x4d4c01430194014a,0x99194f1f00004e,0x101010148004551,0x1524a04043d3127,0x10148]) n80_cfg n80_l4 n80_len4 rfl (by decide +kernel)
def n80_d5 : List (List Nat) := n80_d5_0
theorem n80_l5 : LevelN true n80_T 5 n80_d5 := n80_l5_0
def n80_x5 := toC16 n80_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len5 : 9 = n80_d5.length := by decide +kernel
def n80_d6_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_0 : LevelN true n80_T 6 n80_d6_0 :=
  levelStep_fast (nl := 9) (nx := n80_x5) (hintWords 32 12 [0x7b9ac0ae6105140,0x90741d822008200]) n80_cfg n80_l5 n80_len5 rfl (by decide +kernel)
def n80_d6 : List (List Nat) := n80_d6_0
theorem n80_l6 : LevelN true n80_T 6 n80_d6 := n80_l6_0
def n80_x6 := toC16 n80_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len6 : 1 = n80_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 7 :=
  lowSearch n80_B n80_l6 (by decide +kernel)

def n81_T : Nat := 0x1afa1afa1afa1afa
def n81_R : List Nat := [0,1,2,3]
def n81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s0 : SliceProp true n81_R n81_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n81_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s1 : SliceProp true n81_R n81_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n81_B n18_B n18_L (by decide +kernel)
def n81_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by
  simp only [n81_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n81_s0
  · exact n81_s1
def n81_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n81_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l4_0 : LevelN true n81_T 4 n81_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n81_cfg (LevelN_nil true n81_T 3) rfl rfl (by decide +kernel)
def n81_d4 : List (List Nat) := n81_d4_0
theorem n81_l4 : LevelN true n81_T 4 n81_d4 := n81_l4_0
def n81_x4 := toC16 n81_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len4 : 1 = n81_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 5 :=
  lowSearch n81_B n81_l4 (by decide +kernel)

def n82_T : Nat := 0x2e2e6e002e2e6e
def n82_R : List Nat := [0,1,2,3,4]
def n82_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,6,14),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n82_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s1 : SliceProp true n82_R n82_T (0xcccccccc,5,[2,3,4,0],true) :=
  mkSlice (w := 2) n82_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s2 : SliceProp true n82_R n82_T (0xf0f0f0f0,7,[0,3,4,1],false) :=
  mkSlice (w := 4) n82_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s3 : SliceProp true n82_R n82_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n82_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s4 : SliceProp true n82_R n82_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n82_B n81_B n81_L (by decide +kernel)
def n82_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xcccccccc,5,[2,3,4,0],true),(0xf0f0f0f0,7,[0,3,4,1],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,5,[0,3,1,2],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n82_s0
  · exact n82_s1
  · exact n82_s2
  · exact n82_s3
  · exact n82_s4
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(2,[(3,0,3)]),(2,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(3,1,3)]),(2,[(3,2,3)]),(2,[(1,1,2)])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[],[1,2,3,5,6,9,10,11,13,17,18,19,21],[0,4,7,8,12,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [2,4,8,32,64,0x200,0x400,0x800,0x2000,0x20000,0x40000,0x80000,0x200000]
def n82_QM : List Nat := [1,16,0x80,0x100,0x1000,0x4000,0x8000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d7_0 : List (List Nat) := [[w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l7_0 : LevelN true n82_T 7 n82_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3070206050504010,0x5239132812155155,0x32a2355325]) n82_cfg (LevelN_nil true n82_T 6) rfl rfl (by decide +kernel)
def n82_d7 : List (List Nat) := n82_d7_0
theorem n82_l7 : LevelN true n82_T 7 n82_d7 := n82_l7_0
def n82_x7 := toC16 n82_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len7 : 1 = n82_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 8 :=
  lowSearch n82_B n82_l7 (by decide +kernel)

def n83_T : Nat := 0x1818181818181818
def n83_R : List Nat := [0,1,2]
def n83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
def n83_Z : List SliceD := []
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by simp [n83_Z]
def n83_C : List (Nat × List (Nat × Nat × Nat)) := []
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t :=
  mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [8,16]
def n83_QM : List Nat := [1,2,4,32,64,0x80]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 0 0 63 2 6 64 65 0xfff n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_d2_0 : List (List Nat) := [[w61,w102,w108],[w77,w90,w113],[w77,w80,w90],[w77,w99,w108],[w41,w90,w108],[w68,w90,w108],[w43,w77,w108],[w26,w51,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l2_0 : LevelN true n83_T 2 n83_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n83_cfg (LevelN_nil true n83_T 1) rfl rfl (by decide +kernel)
def n83_d2 : List (List Nat) := n83_d2_0
theorem n83_l2 : LevelN true n83_T 2 n83_d2 := n83_l2_0
def n83_x2 := toC16 n83_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len2 : 8 = n83_d2.length := by decide +kernel
def n83_d3_0 : List (List Nat) := [[w61,w77,w90,w108],[w77,w90,w102,w108],[w39,w77,w90,w108],[w64,w77,w90,w108],[w77,w90,w108,w117],[w26,w77,w90,w108],[w42,w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l3_0 : LevelN true n83_T 3 n83_d3_0 :=
  levelStep_fast (nl := 8) (nx := n83_x2) (hintWords 16 16 [0xf76dc3a100]) n83_cfg n83_l2 n83_len2 rfl (by decide +kernel)
def n83_d3 : List (List Nat) := n83_d3_0
theorem n83_l3 : LevelN true n83_T 3 n83_d3 := n83_l3_0
def n83_x3 := toC16 n83_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len3 : 7 = n83_d3.length := by decide +kernel
def n83_d4_0 : List (List Nat) := [[w77,w90,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 :=
  levelStep_fast (nl := 7) (nx := n83_x3) (hintWords 16 16 [0x6cbad5439210]) n83_cfg n83_l3 n83_len3 rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len4 : 1 = n83_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 5 :=
  lowSearch n83_B n83_l4 (by decide +kernel)

def n84_T : Nat := 0x25c025c025c025c
def n84_R : List Nat := [0,1,2,3]
def n84_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n84_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s1 : SliceProp true n84_R n84_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n84_B n83_B n83_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s2 : SliceProp true n84_R n84_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n84_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s3 : SliceProp true n84_R n84_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n84_B n18_B n18_L (by decide +kernel)
def n84_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,3,[1,2,0],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n84_s0
  · exact n84_s1
  · exact n84_s2
  · exact n84_s3
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2),(0,0,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [4,8,16,64,0x200]
def n84_QM : List Nat := [1,2,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d2_0 : List (List Nat) := [[w71,w118,w120],[w18,w71,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l2_0 : LevelN true n84_T 2 n84_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [16]) n84_cfg (LevelN_nil true n84_T 1) rfl rfl (by decide +kernel)
def n84_d2 : List (List Nat) := n84_d2_0
theorem n84_l2 : LevelN true n84_T 2 n84_d2 := n84_l2_0
def n84_x2 := toC16 n84_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len2 : 2 = n84_d2.length := by decide +kernel
def n84_d3_0 : List (List Nat) := [[w77,w120,w124,w125],[w11,w77,w120,w124],[w13,w26,w120,w124],[w26,w68,w120,w124],[w77,w116,w120,w124],[w71,w77,w120,w124],[w71,w120,w124,w135],[w71,w120,w124],[w56,w120,w124,w135],[w77,w118,w120,w135],[w18,w77,w120,w135],[w21,w108,w120,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l3_0 : LevelN true n84_T 3 n84_d3_0 :=
  levelStep_fast (nl := 2) (nx := n84_x2) (hintWords 32 12 [0xad208ad20b8c108]) n84_cfg n84_l2 n84_len2 rfl (by decide +kernel)
def n84_d3_1 : List (List Nat) := [[w72,w108,w120,w124],[w18,w22,w77,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l3_1 : LevelN true n84_T 3 n84_d3_1 :=
  levelStep_fast (nl := 2) (nx := n84_x2) (hintWords 2 64 []) n84_cfg n84_l2 n84_len2 rfl (by decide +kernel)
def n84_d3 : List (List Nat) := (n84_d3_0 ++ n84_d3_1)
theorem n84_l3 : LevelN true n84_T 3 n84_d3 := (LevelN_append n84_l3_0 n84_l3_1)
def n84_x3 := toC16 n84_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len3 : 14 = n84_d3.length := by decide +kernel
def n84_d4_0 : List (List Nat) := [[w77,w90,w108,w124,w125],[w11,w77,w90,w108,w124],[w13,w26,w90,w108,w124],[w26,w77,w120,w124],[w26,w77,w90,w124,w135],[w77,w90,w108,w116,w124],[w69,w77,w108,w120,w124],[w77,w90,w108,w111,w124],[w13,w77,w108,w120,w124],[w68,w77,w108,w120,w124],[w20,w77,w108,w120,w124],[w77,w120,w124,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_0 : LevelN true n84_T 4 n84_d4_0 :=
  levelStep_fast (nl := 14) (nx := n84_x3) (hintWords 32 12 [0xbd680180d615514,0x33566c610915800,0xdeb3083dd7182d5,0x31463f7795]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4_1 : List (List Nat) := [[w77,w108,w118,w120,w124],[w77,w108,w120,w124,w136],[w18,w77,w108,w120,w124],[w22,w77,w108,w120,w124],[w71,w77,w90,w108,w124],[w71,w90,w108,w124,w135],[w71,w90,w108,w124],[w56,w90,w108,w124,w135],[w66,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_1 : LevelN true n84_T 4 n84_d4_1 :=
  levelStep_fast (nl := 14) (nx := n84_x3) (hintWords 64 10 [0xc548081d1437c0,0x2da05924984485e,0x27082086cb209]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4 : List (List Nat) := (n84_d4_0 ++ n84_d4_1)
theorem n84_l4 : LevelN true n84_T 4 n84_d4 := (LevelN_append n84_l4_0 n84_l4_1)
def n84_x4 := toC16 n84_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len4 : 21 = n84_d4.length := by decide +kernel
def n84_d5_0 : List (List Nat) := [[w26,w77,w90,w108,w124],[w69,w77,w90,w108,w124],[w13,w77,w90,w108,w124],[w77,w108,w120,w124],[w77,w90,w108,w124,w135],[w33,w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_0 : LevelN true n84_T 5 n84_d5_0 :=
  levelStep_fast (nl := 21) (nx := n84_x4) (hintWords 64 10 [0x5020410c71c3046,0x187581041046095,0x8a0810866071d7,0x412c2086099083,0x30c0c208a682082,0x4c04104655b183,0x618c702041096,0x7006807807405c6,0x18619f1860c30c0,0x9642496068e2860,0x11f184067055066,0x821821840c40c4,0x920a8081086142,0x921824c2084083,0x2182]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5 : List (List Nat) := n84_d5_0
theorem n84_l5 : LevelN true n84_T 5 n84_d5 := n84_l5_0
def n84_x5 := toC16 n84_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len5 : 6 = n84_d5.length := by decide +kernel
def n84_d6_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_0 : LevelN true n84_T 6 n84_d6_0 :=
  levelStep_fast (nl := 6) (nx := n84_x5) (hintWords 32 12 [0xd8350d02608c23,0xc186318c631dc63,0x326]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6 : List (List Nat) := n84_d6_0
theorem n84_l6 : LevelN true n84_T 6 n84_d6 := n84_l6_0
def n84_x6 := toC16 n84_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len6 : 1 = n84_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 7 :=
  lowSearch n84_B n84_l6 (by decide +kernel)

def n89_T : Nat := 0x7a007a007a007a0
def n89_R : List Nat := [0,1,2,3]
def n89_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_B : baseOK n89_T n89_R n89_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s0 : SliceProp true n89_R n89_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n89_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s1 : SliceProp true n89_R n89_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n89_B n83_B n83_L (by decide +kernel)
def n89_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
theorem n89_Z_ok : ∀ s ∈ n89_Z, SliceProp true n89_R n89_T s := by
  simp only [n89_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n89_s0
  · exact n89_s1
def n89_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n89_t : Tabs := (n89_C.map (mkCut true n89_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_tp : TabsP true n89_R n89_T n89_t :=
  mkTabsP (cutsGood n89_Z_ok (by decide +kernel)) (by decide +kernel)
def n89_PM : List Nat := [32,0x80,0x100,0x200,0x400]
def n89_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n89_C16 := toC16 n89_t.cuts
def n89_K16 := toC16 (n89_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_cfg : DagCfg true n89_R n89_T n89_E n89_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n89_PM n89_QM n89_C16 n89_K16 := mkDagCfg n89_B n89_tp (by decide +kernel)
def n89_d5_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_l5_0 : LevelN true n89_T 5 n89_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249240000000000,0x58d1249]) n89_cfg (LevelN_nil true n89_T 4) rfl rfl (by decide +kernel)
def n89_d5 : List (List Nat) := n89_d5_0
theorem n89_l5 : LevelN true n89_T 5 n89_d5 := n89_l5_0
def n89_x5 := toC16 n89_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_len5 : 1 = n89_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_L : LowN true n89_R n89_T 6 :=
  lowSearch n89_B n89_l5 (by decide +kernel)

def n92_T : Nat := 0x6e006e006e006e
def n92_R : List Nat := [0,1,2,3]
def n92_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_B : baseOK n92_T n92_R n92_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_s0 : SliceProp true n92_R n92_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n92_B n32_B n32_L (by decide +kernel)
def n92_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n92_Z_ok : ∀ s ∈ n92_Z, SliceProp true n92_R n92_T s := by
  simp only [n92_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n92_s0
def n92_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n92_t : Tabs := (n92_C.map (mkCut true n92_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_tp : TabsP true n92_R n92_T n92_t :=
  mkTabsP (cutsGood n92_Z_ok (by decide +kernel)) (by decide +kernel)
def n92_PM : List Nat := [2,4,8,32,64]
def n92_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n92_C16 := toC16 n92_t.cuts
def n92_K16 := toC16 (n92_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_cfg : DagCfg true n92_R n92_T n92_E n92_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n92_PM n92_QM n92_C16 n92_K16 := mkDagCfg n92_B n92_tp (by decide +kernel)
def n92_d4_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l4_0 : LevelN true n92_T 4 n92_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n92_cfg (LevelN_nil true n92_T 3) rfl rfl (by decide +kernel)
def n92_d4 : List (List Nat) := n92_d4_0
theorem n92_l4 : LevelN true n92_T 4 n92_d4 := n92_l4_0
def n92_x4 := toC16 n92_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len4 : 1 = n92_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_L : LowN true n92_R n92_T 5 :=
  lowSearch n92_B n92_l4 (by decide +kernel)

def n94_T : Nat := 0x25e025e025e025e
def n94_R : List Nat := [0,1,2,3]
def n94_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n94_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n94_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n94_B n6_B n6_L (by decide +kernel)
def n94_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [2,4,8,16,64,0x200]
def n94_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d3_0 : List (List Nat) := [[w26,w77,w120,w124],[w18,w77,w108,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l3_0 : LevelN true n94_T 3 n94_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n94_cfg (LevelN_nil true n94_T 2) rfl rfl (by decide +kernel)
def n94_d3 : List (List Nat) := n94_d3_0
theorem n94_l3 : LevelN true n94_T 3 n94_d3 := n94_l3_0
def n94_x3 := toC16 n94_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len3 : 2 = n94_d3.length := by decide +kernel
def n94_d4_0 : List (List Nat) := [[w77,w90,w108,w117,w124],[w26,w77,w90,w108,w124],[w77,w108,w120,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 2) (nx := n94_x3) (hintWords 8 21 [0x5619104]) n94_cfg n94_l3 n94_len3 rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 3 = n94_d4.length := by decide +kernel
def n94_d5_0 : List (List Nat) := [[w77,w90,w108,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 :=
  levelStep_fast (nl := 3) (nx := n94_x4) (hintWords 8 21 [0x2481388492160249,0x2082]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len5 : 1 = n94_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 6 :=
  lowSearch n94_B n94_l5 (by decide +kernel)

def n95_T : Nat := 0x3f6e2a003f6e2a
def n95_R : List Nat := [0,1,2,3,4]
def n95_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_B : baseOK n95_T n95_R n95_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s0 : SliceProp true n95_R n95_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n95_B n89_B n89_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s1 : SliceProp true n95_R n95_T (0xcccccccc,6,[3,0,4,2],false) :=
  mkSlice (w := 2) n95_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s2 : SliceProp true n95_R n95_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n95_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s3 : SliceProp true n95_R n95_T (0xf0f0f0f0,7,[3,0,4,1],false) :=
  mkSlice (w := 4) n95_B n84_B n84_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s4 : SliceProp true n95_R n95_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n95_B n92_B n92_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s5 : SliceProp true n95_R n95_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n95_B n40_B n40_L (by decide +kernel)
def n95_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xcccccccc,6,[3,0,4,2],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,7,[3,0,4,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,0,1,2],false)]
theorem n95_Z_ok : ∀ s ∈ n95_Z, SliceProp true n95_R n95_T s := by
  simp only [n95_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n95_s0
  · exact n95_s1
  · exact n95_s2
  · exact n95_s3
  · exact n95_s4
  · exact n95_s5
def n95_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(5,[]),(3,[(1,1,2)]),(2,[]),(1,[]),(3,[]),(3,[(2,0,2)])]
def n95_t : Tabs := (n95_C.map (mkCut true n95_Z),[],[],[1,3,5,9,10,11,13,14,16,17,18,19,20,21],[0,2,4,6,7,8,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_tp : TabsP true n95_R n95_T n95_t :=
  mkTabsP (cutsGood n95_Z_ok (by decide +kernel)) (by decide +kernel)
def n95_PM : List Nat := [2,8,32,0x200,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n95_QM : List Nat := [1,4,16,64,0x80,0x100,0x1000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n95_C16 := toC16 n95_t.cuts
def n95_K16 := toC16 (n95_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_cfg : DagCfg true n95_R n95_T n95_E n95_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n95_PM n95_QM n95_C16 n95_K16 := mkDagCfg n95_B n95_tp (by decide +kernel)
def n95_d7_0 : List (List Nat) := [[w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l7_0 : LevelN true n95_T 7 n95_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x5b100c2048000000,0x14a65898ad549b2d,15]) n95_cfg (LevelN_nil true n95_T 6) rfl rfl (by decide +kernel)
def n95_d7 : List (List Nat) := n95_d7_0
theorem n95_l7 : LevelN true n95_T 7 n95_d7 := n95_l7_0
def n95_x7 := toC16 n95_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len7 : 1 = n95_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_L : LowN true n95_R n95_T 8 :=
  lowSearch n95_B n95_l7 (by decide +kernel)

def n96_T : Nat := 0x777077f07778cc0
def n96_R : List Nat := [0,1,2,3,4,5]
def n96_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,2,10),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0xf0f0f0f0f0f0f0f0,7,[1,0,4,5,3],false) :=
  mkSlice (w := 4) n96_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s1 : SliceProp true n96_R n96_T (0xff00ff00ff00ff00,7,[1,0,4,5,2],false) :=
  mkSlice (w := 8) n96_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s2 : SliceProp true n96_R n96_T (0x4444444444444444,5,[4,5,2,3],false) :=
  mkSlice (w := 2) n96_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s3 : SliceProp true n96_R n96_T (0x8888888888888888,5,[2,3,5,4],false) :=
  mkSlice (w := 3) n96_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s4 : SliceProp true n96_R n96_T (0xa0a0a0a0a0a0a0a,6,[5,3,4,1],false) :=
  mkSlice (w := 1) n96_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s5 : SliceProp true n96_R n96_T (0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false) :=
  mkSlice (w := 5) n96_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s6 : SliceProp true n96_R n96_T (0xaa00aa00aa00aa,6,[5,2,4,1],false) :=
  mkSlice (w := 1) n96_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s7 : SliceProp true n96_R n96_T (0xaa00aa00aa00aa00,5,[1,4,5,2],false) :=
  mkSlice (w := 9) n96_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s8 : SliceProp true n96_R n96_T (0xaaaa5555aaaa5555,8,[5,0,1,2,3],false) :=
  mkEqSlice (src := 0) (dst := 4) n96_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s9 : SliceProp true n96_R n96_T (0x555500005555,5,[5,1,2,3],false) :=
  mkSlice (w := 0) n96_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s10 : SliceProp true n96_R n96_T (0x55555555,5,[4,1,2,3],false) :=
  mkSlice (w := 0) n96_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s11 : SliceProp true n96_R n96_T (0xaaaaaaaa,7,[2,3,1,4],false) :=
  mkSlice (w := 1) n96_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s12 : SliceProp true n96_R n96_T (0xaaaaaaaa00000000,5,[1,2,3,4],true) :=
  mkSlice (w := 33) n96_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s13 : SliceProp true n96_R n96_T (0xc0c0c0c0c0c0c0c,6,[3,5,4,0],false) :=
  mkSlice (w := 2) n96_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s14 : SliceProp true n96_R n96_T (0xc0c0c0c0c0c0c0c0,4,[3,0,4,5],true) :=
  mkSlice (w := 6) n96_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s15 : SliceProp true n96_R n96_T (0xcc00cc00cc00cc,6,[2,5,4,0],false) :=
  mkSlice (w := 2) n96_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s16 : SliceProp true n96_R n96_T (0xcc00cc00cc00cc00,4,[2,0,4,5],true) :=
  mkSlice (w := 10) n96_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s17 : SliceProp true n96_R n96_T (0xcccc3333cccc3333,5,[5,2,3,1,0],false) :=
  mkEqSlice (src := 1) (dst := 4) n96_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s18 : SliceProp true n96_R n96_T (0xcccccccc33333333,8,[4,1,0,2,3],false) :=
  mkEqSlice (src := 1) (dst := 5) n96_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s19 : SliceProp true n96_R n96_T (0xcccccccc,7,[2,3,0,4],false) :=
  mkSlice (w := 2) n96_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s20 : SliceProp true n96_R n96_T (0xcccccccc00000000,5,[0,2,3,4],true) :=
  mkSlice (w := 34) n96_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s21 : SliceProp true n96_R n96_T (0xf000f000f000f,4,[5,4,0,1],false) :=
  mkSlice (w := 0) n96_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s22 : SliceProp true n96_R n96_T (0xf000f000f000f0,5,[4,5,1,0],false) :=
  mkSlice (w := 4) n96_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s23 : SliceProp true n96_R n96_T (0xf000f000f000f00,5,[4,5,1,0],false) :=
  mkSlice (w := 8) n96_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s24 : SliceProp true n96_R n96_T (0xf0f00000f0f,5,[5,1,3,0],false) :=
  mkSlice (w := 0) n96_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s25 : SliceProp true n96_R n96_T (0xf0f00000f0f0,6,[1,0,3,5],false) :=
  mkSlice (w := 4) n96_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s26 : SliceProp true n96_R n96_T (0xf0f0f0f00f0f0f0f,8,[4,1,0,3,2],false) :=
  mkEqSlice (src := 2) (dst := 5) n96_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s27 : SliceProp true n96_R n96_T (0xf0f0f0f,5,[3,4,1,0],false) :=
  mkSlice (w := 0) n96_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s28 : SliceProp true n96_R n96_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n96_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s29 : SliceProp true n96_R n96_T (0xff000000ff,5,[5,1,2,0],false) :=
  mkSlice (w := 0) n96_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s30 : SliceProp true n96_R n96_T (0xff000000ff00,6,[1,0,2,5],false) :=
  mkSlice (w := 8) n96_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s31 : SliceProp true n96_R n96_T (0xff00ff0000ff00ff,8,[4,1,0,2,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n96_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s32 : SliceProp true n96_R n96_T (0xff00ff,5,[2,4,1,0],false) :=
  mkSlice (w := 0) n96_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s33 : SliceProp true n96_R n96_T (0xff00ff00,6,[1,0,2,4],false) :=
  mkSlice (w := 8) n96_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s34 : SliceProp true n96_R n96_T (0xffff,5,[1,0,2,3],false) :=
  mkSlice (w := 0) n96_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s35 : SliceProp true n96_R n96_T (0xffff00000000,5,[2,3,0,1],true) :=
  mkSlice (w := 32) n96_B n53_B n53_L (by decide +kernel)
def n96_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[1,0,4,5,3],false),(0xff00ff00ff00ff00,7,[1,0,4,5,2],false),(0x4444444444444444,5,[4,5,2,3],false),(0x8888888888888888,5,[2,3,5,4],false),(0xa0a0a0a0a0a0a0a,6,[5,3,4,1],false),(0xa0a0a0a0a0a0a0a0,5,[1,4,5,3],false),(0xaa00aa00aa00aa,6,[5,2,4,1],false),(0xaa00aa00aa00aa00,5,[1,4,5,2],false),(0xaaaa5555aaaa5555,8,[5,0,1,2,3],false),(0x555500005555,5,[5,1,2,3],false),(0x55555555,5,[4,1,2,3],false),(0xaaaaaaaa,7,[2,3,1,4],false),(0xaaaaaaaa00000000,5,[1,2,3,4],true),(0xc0c0c0c0c0c0c0c,6,[3,5,4,0],false),(0xc0c0c0c0c0c0c0c0,4,[3,0,4,5],true),(0xcc00cc00cc00cc,6,[2,5,4,0],false),(0xcc00cc00cc00cc00,4,[2,0,4,5],true),(0xcccc3333cccc3333,5,[5,2,3,1,0],false),(0xcccccccc33333333,8,[4,1,0,2,3],false),(0xcccccccc,7,[2,3,0,4],false),(0xcccccccc00000000,5,[0,2,3,4],true),(0xf000f000f000f,4,[5,4,0,1],false),(0xf000f000f000f0,5,[4,5,1,0],false),(0xf000f000f000f00,5,[4,5,1,0],false),(0xf0f00000f0f,5,[5,1,3,0],false),(0xf0f00000f0f0,6,[1,0,3,5],false),(0xf0f0f0f00f0f0f0f,8,[4,1,0,3,2],false),(0xf0f0f0f,5,[3,4,1,0],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xff000000ff,5,[5,1,2,0],false),(0xff000000ff00,6,[1,0,2,5],false),(0xff00ff0000ff00ff,8,[4,1,0,2,3],false),(0xff00ff,5,[2,4,1,0],false),(0xff00ff00,6,[1,0,2,4],false),(0xffff,5,[1,0,2,3],false),(0xffff00000000,5,[2,3,0,1],true)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n96_s0
  · exact n96_s1
  · exact n96_s2
  · exact n96_s3
  · exact n96_s4
  · exact n96_s5
  · exact n96_s6
  · exact n96_s7
  · exact n96_s8
  · exact n96_s9
  · exact n96_s10
  · exact n96_s11
  · exact n96_s12
  · exact n96_s13
  · exact n96_s14
  · exact n96_s15
  · exact n96_s16
  · exact n96_s17
  · exact n96_s18
  · exact n96_s19
  · exact n96_s20
  · exact n96_s21
  · exact n96_s22
  · exact n96_s23
  · exact n96_s24
  · exact n96_s25
  · exact n96_s26
  · exact n96_s27
  · exact n96_s28
  · exact n96_s29
  · exact n96_s30
  · exact n96_s31
  · exact n96_s32
  · exact n96_s33
  · exact n96_s34
  · exact n96_s35
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(14,[]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[]),(21,[]),(16,[]),(24,[]),(13,[]),(5,[]),(7,[]),(9,[]),(27,[]),(23,[]),(22,[]),(34,[]),(25,[]),(11,[]),(19,[]),(4,[]),(0,[]),(15,[]),(1,[]),(8,[]),(28,[]),(18,[]),(26,[]),(31,[]),(13,[(1,1,2)]),(12,[]),(29,[]),(8,[(1,0,1)]),(35,[]),(15,[(1,1,2)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(13,[(1,2,3)]),(25,[(0,0,1)]),(15,[(1,2,3)]),(10,[]),(30,[(0,0,1)]),(6,[]),(23,[(0,2,3)]),(0,[(0,0,1)]),(13,[(3,0,3)]),(24,[(0,1,3)]),(2,[]),(29,[(0,1,3)]),(34,[(0,0,1)]),(2,[(1,0,1)]),(35,[(0,2,3)]),(1,[(0,0,1)]),(13,[(0,2,3),(1,1,4)]),(15,[(0,2,3),(1,1,4)]),(13,[(2,1,2)]),(13,[(0,2,3)]),(15,[(0,2,3)]),(0,[(0,0,1),(1,2,3)]),(1,[(0,0,1),(1,2,3)]),(13,[(0,2,3),(1,1,2)]),(15,[(0,2,3),(1,1,2)]),(13,[(3,2,3)]),(15,[(3,2,3)]),(25,[(0,0,1),(2,0,1)]),(13,[(3,2,3),(1,1,2)]),(15,[(3,2,3),(1,1,2)]),(13,[(1,1,2),(3,2,3)]),(15,[(1,1,2),(3,2,3)]),(12,[(0,0,3)]),(30,[(0,0,1),(2,0,1)]),(11,[(2,2,3)]),(10,[(3,0,1)]),(12,[(2,0,3)]),(20,[]),(3,[(1,0,1)]),(28,[(0,0,1)]),(24,[(0,1,2)]),(21,[(0,2,3)]),(3,[(1,0,3)]),(22,[(0,2,3)]),(14,[(1,2,3)]),(5,[(1,1,2)]),(3,[(1,0,3),(1,2,3)]),(22,[(1,0,1)]),(23,[(1,0,1)]),(22,[(0,2,3),(1,0,1)]),(12,[(1,1,3)]),(7,[(1,1,2)]),(3,[(1,1,3)]),(13,[(0,2,3),(1,0,4)]),(3,[(1,1,3),(1,2,3)]),(23,[(1,0,1),(0,2,3)]),(16,[(1,2,3)]),(3,[(1,2,3),(1,1,3)]),(23,[(0,2,3),(1,0,1)]),(19,[(3,2,3)]),(19,[(1,2,3)]),(9,[(3,0,1)]),(25,[(2,0,3),(0,0,1)]),(30,[(2,0,3),(0,0,1)]),(20,[(2,0,3)]),(0,[(2,0,2),(0,0,1)]),(1,[(2,0,2),(0,0,1)]),(18,[(0,1,2)]),(13,[(1,1,2),(3,3,4)]),(15,[(1,1,2),(3,3,4)]),(15,[(1,0,2)]),(0,[(1,2,3),(0,0,1)]),(22,[(1,0,1),(0,2,3)]),(20,[(1,1,3)]),(15,[(1,1,2),(1,0,2)]),(15,[(1,0,2),(1,1,2)]),(13,[(1,0,2)]),(13,[(1,0,2),(1,1,2)]),(13,[(3,0,2),(1,1,4)]),(13,[(3,0,2)]),(33,[(0,0,1)]),(15,[(2,1,2)]),(19,[(0,1,3)]),(13,[(3,0,2),(1,1,2)]),(25,[(2,0,1)]),(28,[(2,0,1)]),(22,[(2,2,3)]),(24,[(2,1,3)]),(22,[(2,2,3),(1,0,1)]),(30,[(2,0,1)]),(34,[(2,0,1)]),(23,[(2,2,3)]),(35,[(3,2,3)]),(33,[(2,0,1)]),(11,[(0,1,3)]),(23,[(2,2,3),(1,0,1)]),(6,[(1,1,2)]),(11,[(1,0,3)]),(6,[(1,1,2),(1,0,2)]),(4,[(1,0,2)]),(6,[(1,0,2)]),(30,[]),(33,[]),(25,[(2,1,2)]),(32,[]),(11,[(0,2,3),(2,2,3)]),(17,[]),(11,[(2,2,3),(0,2,3)]),(11,[(0,2,3)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2),(1,2,3)]),(1,[(2,0,2),(1,2,3)]),(0,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(0,0,5)]),(19,[(1,0,3)]),(8,[(1,1,2)]),(25,[(3,0,1)]),(30,[(3,0,1)]),(13,[(1,1,2),(0,2,3)]),(15,[(1,1,2),(0,2,3)]),(13,[(1,1,2),(0,3,4)]),(15,[(1,1,2),(0,3,4)]),(25,[(0,0,3)]),(30,[(0,0,3)]),(27,[(1,0,1)]),(4,[(1,1,2),(1,0,2)]),(22,[(3,0,1)]),(23,[(3,0,1)]),(4,[(2,0,2)]),(13,[(0,0,3)]),(30,[(0,1,2)]),(30,[(0,0,2)]),(24,[(0,0,3)]),(22,[(1,0,1),(0,3,4)]),(0,[(1,2,3),(2,0,5)]),(1,[(1,2,3),(2,0,5)]),(26,[(1,0,4)]),(13,[(2,0,2)]),(19,[(0,0,3)]),(13,[(2,1,2),(1,1,2)]),(11,[(0,0,3)]),(25,[(0,1,3)]),(30,[(0,1,3)]),(25,[(2,1,3)]),(30,[(2,1,3)]),(25,[(2,0,3)])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[[],[2]],[6,7,10,11,15,16,17,18,20,21,22,24,25,26,32,33,34,35,36,37,38,40,41,42,48,49,50,52,53,54,56,57,58],[0,1,2,3,4,5,8,9,12,13,14,19,23,27,28,29,30,31,39,43,44,45,46,47,51,55,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [64,0x80,0x400,0x800,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def n96_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x1000,0x2000,0x4000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x8000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 182 182 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d5_0 : List (List Nat) := [[w1,w5,w59,w108,w124],[w1,w59,w61,w108,w124,w142]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l5_0 : LevelN true n96_T 5 n96_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x3800b1]) n96_cfg (LevelN_nil true n96_T 4) rfl rfl (by decide +kernel)
def n96_d5 : List (List Nat) := n96_d5_0
theorem n96_l5 : LevelN true n96_T 5 n96_d5 := n96_l5_0
def n96_x5 := toC16 n96_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len5 : 2 = n96_d5.length := by decide +kernel
def n96_d6_0 : List (List Nat) := [[w48,w61,w108,w124,w153],[w61,w87,w108,w124,w153],[w61,w90,w108,w130,w153],[w5,w59,w90,w108,w124,w153],[w1,w5,w61,w108,w124,w153],[w7,w61,w108,w124,w146],[w7,w61,w62,w108,w124,w153],[w7,w59,w61,w108,w124,w153],[w59,w61,w90,w108,w124,w142,w153],[w1,w61,w108,w124,w142,w153],[w61,w82,w108,w124,w153],[w61,w90,w108,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l6_0 : LevelN true n96_T 6 n96_d6_0 :=
  levelStep_fast (nl := 2) (nx := n96_x5) (hintWords 256 8 [0x2c30302c2c01010a,0x2f31012f2e30302e,0x10a012e010a012c,0x2e2c242c010a012f,0x2f2e312e2f2c312c,0x10a013f010a010a,0x10a010a010a0140,0x4230304241303041,0x403f3e3f30013030,0x444043403e3f433f,0x2e590a595a565659,0x5d590a592f5c5b5b,0x2f5b5b5b5b5b305b,0x5b5b5d5b3131315b,0x2e5b2e2f5d315d5d,0x10101010a010a5b,0x2f0101012f014501,0x1312f01456031b6,0x612f2f01012f0145,0x452f60012f606260,0x30303b62f01012f,0x27272e2c24242c03,0x303032f31312f2e,0x303030303030303,0x2c312c2e2c242c03,0x1010a2f2e312e2f,0x2f56565050012c01,0x2e0124012c010101,0x1011b012f012701,0x2f01450145310131,0x124010101010201,0x672f012e0127012c,0x4f2f010101016801,0xb70a512c4f4f5150,0x4f4f1b311b315050,0x6d1bb73160601b61,0x2f2f62612f2f2f2f,0x2c4f4f2c504f4f0a,0x2f0a0a2f6b0a0a6b,0x4f274f544f4f4f4f,0x4f544f544f1b4f2f,0x2f5431544f2c4f2c,0x6b5a4f4f5a505050,0x4f2f0a0a2f6b5b5b,0x2f4f5b4f5b4f4f4f,0x5b4f544f3170704f,0x545b544f5d4f5d4f,91]) n96_cfg n96_l5 n96_len5 rfl (by decide +kernel)
def n96_d6_1 : List (List Nat) := [[w1,w59,w61,w108,w124,w137],[w47,w90,w108,w127,w153],[w7,w77,w87,w108,w124,w153],[w5,w7,w77,w89,w108,w124,w153],[w7,w74,w77,w89,w108,w124,w153],[w76,w77,w88,w90,w108,w124,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l6_1 : LevelN true n96_T 6 n96_d6_1 :=
  levelStep_fast (nl := 2) (nx := n96_x5) (hintWords 256 8 [0x2f01010102310131,0xb62f010101010145,0x507050502fb92fb7,0x50505b5b50504f4f,0x5b4f4f4f4f505050,0x504f704f7d4f5b4f,0x564f504f504f5b4f,0x10a0a8c0a5b565b,0x7d30067a06060a01,0x10e010e010e0e7d,0xa84f060106012f]) n96_cfg n96_l5 n96_len5 rfl (by decide +kernel)
def n96_d6 : List (List Nat) := (n96_d6_0 ++ n96_d6_1)
theorem n96_l6 : LevelN true n96_T 6 n96_d6 := (LevelN_append n96_l6_0 n96_l6_1)
def n96_x6 := toC16 n96_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len6 : 18 = n96_d6.length := by decide +kernel
def n96_d7_0 : List (List Nat) := [[w48,w61,w108,w124,w137,w144],[w61,w90,w108,w124,w137,w148],[w61,w73,w90,w108,w124,w153],[w61,w87,w108,w124,w137,w144],[w6,w61,w90,w108,w124,w153],[w7,w61,w77,w108,w124,w153],[w61,w77,w85,w108,w124,w137,w144],[w61,w77,w90,w108,w124,w142,w153],[w61,w90,w108,w130,w137,w144],[w61,w90,w108,w124,w137,w147],[w60,w61,w90,w108,w124,w153],[w7,w61,w108,w124,w138,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_0 : LevelN true n96_T 7 n96_d7_0 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 256 8 [0x2d2c2c030303030a,0x3032e2d2d2e2c2d,0x2626262f2c070a03,0x32e030a032c2f26,0x3030a03032c030a,0x2e2c242c030a032f,0x2f2c262c2c2c2c2c,0x2f2e262e2c2e2e2c,0x2f0a2cb6260a2f2c,0x10a012c2d0a010a,0x10a012c010a012e,0x133012c010a012f,0xa0a012c0134012e,0x1262626012f010a,0x2c2c2c2c2e2c242c,0x2c2e2e2c2f2c262c,0x11b2f2c2f2e262e,0xa0a0a010a2c352f,0xa012c300a01010a,0xa012f010a012e01,0xa0a010a010a2c01,0x2c0a2c382c2cb630,0xa2f2e0a2c392e2c,0x3b012e013a012c10,0x2c01313131012f01,0x2e2f2c312c2e2c24,0x30a03030a2f2e31,0xa033d030a033c03,0xa03030a03030a03,0x3d3c2d2d3c030a03,0x3030a0a0a3d2d2d,0x3c26262626262603,0x3c0a3c0a3c3d3c3e,0x3d0a3d0a3d263c26,0xb7260a0a0a263d26,0xa010a0a0a0a0a0a,0xa010a0a0a060a01,0x380a41b7300a0a01,0xa0a390a42410a0a,0x1100a0a010a0a42,0x140010a013f300a,0xe010a010e0a010a,0x1400140013f013f,0x243f011c30300130,0x1c40243f1c3f403f,0x60a010f010a2740,0xa0a450145010a0a,0x202727201b24241b,0x1b1b1b0145470146,0xa010a0120010a01,0x11b1b0e010a010e,0x120201b010a0a24,0x10a0a20010a0a27,0x1b241b45010a0a48,0x204720241b471b20,0x300030003000027,0x4905054949000049,0x4c030000034c4b4b,0x5054c4c00004c03,0x4a084a082408244c,0x709083131242408,0x50504f4f24240808,0x650514f504f5150,0x4f06500a52535352,0xe0a1f0e50504f50,0x4f505050504f4f50,0x5050500a5054504f,0x500a500a4f504f0a,0x501b551b501b500a,0x501b5650501b5050,0x2e570a5729090957,0x2f570a572c570505,0x505580529570a57,0xa0a0a052c050505,0x2905262626052f05,0x292c292c29290505,0x2e052e052c2f2926,0xb8260a2f2c052e05,0x2c2d0a010a2f0a2c,0x2c010a012e010a01,0x2c010a012f010a01,0x2c0134012e013301,0x26012f010a0a0a01,0x2c2e2c242c012626,0x2c2f2c262c2c2c2c,0x2c2f2e262e2c2e2e,0xa0a0a352f011b2f,0x380a2c2cb6300a0a,0xa2e2c0a2c0a2cca,0xa2f0a2e0a2cb839,0x10a012c300a015e,0x10a012f010a012e,0x13b012e013a012c,0x242c01313131012f,0x312e2f2c312c2e2c,0xa03030303032f2e,0x2527272523242423,0x5f46070303030303,0x30303030303465f,0x303030303030303,0x303032523242303,0x303034623242303,0x303034625272503,0x30a03]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7_1 : List (List Nat) := [[w5,w61,w90,w108,w124,w153],[w61,w90,w108,w124,w137,w146],[w7,w58,w61,w108,w124,w144],[w7,w61,w62,w108,w124,w137,w144],[w7,w61,w108,w124,w137,w153],[w7,w61,w108,w124,w153],[w61,w85,w108,w124,w137,w144],[w61,w90,w108,w124,w142,w153],[w61,w82,w108,w124,w137,w144],[w61,w90,w108,w127,w137,w144],[w61,w90,w108,w124,w137,w145],[w19,w61,w90,w108,w124,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_1 : LevelN true n96_T 7 n96_d7_1 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 256 8 [0x41b7300a0a0a0a0a,0x390a42410a0a380a,0xa0a010a0a420a0a,0x10a013f300a0110,0xa010a0a010a0140,0x140013f013fb901,0x1ba303001300140,0x243f633f403f243f,0x303030327406340,0x303030303030303,0x303030303030303,0x303030303030303,0xa03030303030303,0x3310303030303bb,0x2c2c2c2c2e2c242c,0x2c2e2e2c2f2c312c,0x2c1b2f2c2f2e312e,0x30303032d03352f,0x27272e2c24242c03,0x303032f31312f2e,0x303030303030303,0x30303bb48030303,0x303030303030303,0x2c242c0303030303,0x2e312e2f2c312c2e,0x30303030a030a2f,0x92e2c08082c032c,0x2f31312f03032e09,0x2c030a0303030303,0x2c0365032e036403,0x32f030303030303,0xa0a0abc450a0331,0x24242c2c0a0a0a0a,0x1b1b1b2e27272e2c,0xa2c2f31311b1b2f,0xa2c2e0a0a2e2c0a,0xa2f0a2c0a0a0a0a,0x1b2c2e2c242c2f0a,0x312c0a2c1b2c242c,0x202e272e202c2f2c,0xa2f2f2e312e0a2c,0x24241b0a45bc0a45,0x481b45202727201b,0xa27201b0a241b11,0x1b241bbd0a480a20,0x204820241b481b20,0x4c034c0003004c27,0x32054c074c002a00,0x4a24242424144c05,0x5000000004a4a4a,0x244c24004c000500,0x4c00314c31004c00,0x1400070500070707,0x4c004c004c004c,0x54c054c054c054c,0x5050242424242424,0x6b1b2c4f6a4f2c50,0xa4f4f0a2c6b0a27,0x4f4f4fbe0a6c0a2c,0x4f1b4f4f1b4f544f,0xbf1b1b4f1b4f1b4f,0x4f6e4f544f1b544f,0x384f2c4f1b2c0a1b,0x6c5439544f384f54,0x264f2c4f1b2c2754,0x2c03080003000a,0xa2c4e0a0a4e2c00,0x2f0a0a2f2c0a,0x2c0027004e0000,0x3131002f00070703,0x2c004e004e0031,0x2e4e002c002c002c,0x2f2c2f4e314e2c4e,0x80a2f0a2cc04a0a,0x54e290000290808,0xa2f2c0a0a2c4e05,0x5000000002f0a,0xa6f6f002c0005,0x4e00316f6f002f,0x29002900290005,0x54e054e054e0029,0x2cc14a0a2f2c054e,0xa290909090a2f0a,0xa2c2e05052e290a,0x5292f0a0a2f2c0a,0x52c050505050571,0x2020052f050a2020,0x2c29290505290531,0x52c2f2931292c29,0x2f2c052e052e052e,0x5b0a0a5b352f2c1b,0x5b5b205b205b0a0a,0xd3380a5d5bd2200a,0x2f200a5b0a5d0a5b,0xa0a5a5656567574,0xa0a2f2e5b5b2e5a,0x5b5b5b5b765b5d2f,0x5d5b3120205b2f5b,0x2e2f5d315d5d5b5b,0x5b2e5b]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7_2 : List (List Nat) := [[w59,w61,w90,w108,w124,w137,w153],[w1,w61,w108,w124,w137,w153],[w47,w90,w108,w124,w142,w153],[w47,w90,w108,w127,w137,w144],[w47,w90,w108,w124,w137,w145],[w19,w47,w90,w108,w124,w153],[w77,w90,w108,w124,w139,w153],[w48,w77,w90,w108,w124,w153],[w7,w77,w87,w108,w124,w137,w144],[w77,w87,w90,w108,w124,w137,w153],[w77,w87,w90,w108,w124,w153],[w6,w7,w77,w90,w108,w124,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_2 : LevelN true n96_T 7 n96_d7_2 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 256 8 [0x1011b0101010101,0x39012c0138011001,0x101102f01012e01,0x16701012f010a2c,0x1b92f0101010168,0xbd2f0101012f0101,0xd02fbec22f010101,0x31311031602f022f,0x3131201b31311b2f,0x1b1b1b1131313120,0x206062201b60611b,0x312f2fba6060312f,0x201b611bc22f6031,0x312f312f1bbf312f,0x312f20d1312f2f1b,0x5031312f2f20312f,0x5050504f4f501b50,0x50504f504f505050,0x4f4f4f4f50505050,0x4f4f1b4f4f1b4f7b,0x1b504f1b4f1b4f50,0x5050504f504f504f,0x504f50504f504f1b,0x507c7b557b56504f,0x6f0808504f504f1b,0x805050808000008,0x808080808080808,0x5000000000808,0x7d006f007a0005,0x800050008006f,0x509000800080008,0x7d7a050905090509,0x9777d777ac37877,0x509090909092009,0x909090909090905,0x571057e09090909,0x520057a05050505,0x90505090520057d,0x7d7e7f7e7a7e7a7e,0x509050905090509,0x565b357d7a1b7d7a,0x5b5b565b56565b56,0x5bd55056565b205b,0x565656565b565650,0x5656565620565681,0x56565656565b5b56,0x5b5b5b5b5b765b82,0x565b5b565b205b7d,0x5b565b567d827f82,0x5050505050501b50,0x5050505050505050,0x50500a5050505050,0x531b505050505050,0x5050505006501b53,0x505050501b1b1b1b,0x5050505050505050,0x5650505050505050,0x5050065053555385,0x3001010a300a5050,0x5030060606060a0a,0x563056301d065030,0x10e0e1f010e0e1d,0x30010a0101b6300a,0x10a011d010a0106,0x13a0106010a010e,0x1f010e0e013b011d,0x1f061d060f060e01,0x8c0a0e1d1f1d0e06,0x3060a0303030a0a,0x67a7a2d067a0603,0xa0ac48e0a8d8d2d,0xa1b300106017a06,0x1307a0a300a0a0a,0x530a0a7d7d7a010a,0xa52565652535050,0x10101300a300606,0xa010a0e011f0e01,0xa3f773f01c40a30,0x60a260a0a407c40,0xa0130010a0a0130,0x3f30010a0101b730,0xa010a0140010a01,0xa0a0a8f010a0130,0x3042415030503041,0x1300e3042563056,0x140013f013f0e30,0x773f013001300140,0x4340773f433f403f,0x1b1b0a0a0a0a7c40,0xa0a060601010101,0xa9206c4300a0101,0xa010e1d0a931d06,0xa0a0a0101450a0e,0x561d065050060606,0xa0a0e1f010e1d56,0xe0e0e0e300a0a]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7_3 : List (List Nat) := [[w6,w77,w89,w90,w108,w124,w153],[w77,w90,w108,w124,w140,w153],[w40,w77,w90,w108,w124,w153],[w5,w7,w77,w90,w108,w124,w153],[w7,w74,w77,w90,w108,w124,w153],[w74,w77,w90,w108,w124,w153],[w7,w76,w77,w90,w108,w124,w153],[w7,w77,w89,w108,w124,w153],[w77,w90,w108,w124,w141,w144,w153],[w77,w90,w108,w124,w141,w153],[w77,w90,w103,w108,w143,w153],[w75,w77,w90,w108,w124,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_3 : LevelN true n96_T 7 n96_d7_3 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 256 8 [0xe0a010b0e0e0e0e,0x3095309430300e0e,0x10a010e0e0e0e0e,0x1f0e0e0e30300e0e,0x1d56561d06505006,0x1b1b010e0e010101,0x534f4f531b1b4f4f,0x4f4f06066e53536e,0x4f4f866c6c86060a,0x64f4f534f1b4f4f,0x4f1b4f1b4f504f4f,0x4f4f6e4f534f0653,0x534f0653504f4f50,0x56534f564f060f4f,0x534f0606536e536e,0x10a0a0606060b4f,0x500a500a06300a01,0xe1d560a560a1d06,0x10a010e0e0a010e,0x1d010a0106300101,0x10a010e0e010a01,0x40011d013f01060e,0x60f06011f010e01,0x1d1f1d0e061f061d,0xc4300a0a0a01010e,0x1d0a931d060a9206,0xa0101450e0a010e,0x3f24243f0a0a0a0a,0x2630012640272740,0xc5450a300a0a0a0a,0x45010a0a0a010130,0x3b3a98983a0a0a01,0xa263001263b9999,0x1b010a0106060a0a,0xa931d060a920630,0xa0a0a0e011b0e1d,0xa0a0a0a30c6300a,0x500a9a300a010106,0x560a560a9b9a500a,0x10e0a010a0e0a9b,0xa013a300101010a,0xa010a010a013b01,0x3b013b013a013a01,0x3a983a0130013001,0x3b473b983a473a3b,0xe0e47010b0e0e99,0xe0e0a470a0a0a0e,0xa0e0e0e56565050,0x300e010e010e0e0e,0x1d0e471d060e4706,0x9c300a0a0a0a0101,0xe010e0e019d9d9c,0x1b0e0ec64747c50e,0x201b9e9e1b060e0e,0xe0e1b0e0e209f9f,0x1b0e0a0e0e0e0e0e,0xe209f47201b9e47,0xe0e0e0e0e0e0e0e,0x9e1b0e0e0e0e0e0e,0xe0e0e0e0e0e201b,0x860b0a061b1b0e0e,0x1b0b1b0686860b86,0x525350501b1b0b1b,0x5352565604045253,0x606060604045352,0xb040d060d0b0b06,0x1b1b1b1b1b1b0606,0x5253535253525253,0x8686060a06060606,0x5352535252538686,0x61b060606065253,0x525252521b1b1b1b,0x5253505253505253,0x5653525653525253,0x5206060653525352,0x7056705670700b06,0x5652565356535652,0x56a156a156565656,0x5252535352535352,0x535356561d535370,0x5356565670707070,0xe53525353525353,0x5256562156505653,0x5256535253525350,0x5050065050505056,0x5050505050505050,0x650505650505050,0x50500a5050505050,0x5050505050505050,0xa50505050505250,0x5050505050505050,0x3a303a3052303a52,0x5050505050505050,0xa6525552]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7_4 : List (List Nat) := [[w77,w88,w90,w108,w124,w153],[w76,w77,w90,w108,w124,w142,w153],[w0,w77,w90,w108,w124,w142,w153],[w77,w89,w90,w108,w124,w142,w153],[w1,w77,w90,w108,w124,w142,w153],[w77,w90,w107,w124,w142,w153],[w65,w77,w90,w108,w124,w153],[w77,w82,w90,w108,w124,w153],[w77,w90,w108,w127,w153],[w77,w90,w108,w109,w124,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l7_4 : LevelN true n96_T 7 n96_d7_4 :=
  levelStep_fast (nl := 18) (nx := n96_x6) (hintWords 256 8 [0x1b1b500a4f4f0606,0x504f4f501b504f4f,0x506c50c750a75052,0x504f504f4f50504f,0x64f5606564f524f,0x504f4f0e4f064f06,0x4f1b4f52524f504f,0x4f06524f1b4f1b52,0x4f064f06066e4f52,0xe500ea7526c5221,0x52504f4f50554f4f,0x504f06500e525353,0x50500a505050504f,0x50500a505050a950,0x508650c7500e5050,0x500e5650500e5050,0x50506c4f4f0a500e,0x535206500a4f504f,0xa4f504f50505253,0x5050500a50500650,0x5086506c5050500e,0x500e5650500e5050,0x30301b1b500a500e,0x5352534f4f531b0e,0x4f0e4f06060e5253,0xe4f1b1b4f4f0650,0xe0e0e0e6d1b4f0e,0xa50500a0e0e9594,0x1b4f504f1f530e0e,0x1f53525353520653,0x4f4f06061b4f504f,0x1b30301b1bbf1b55,0xe6d1b0e4f4f0e1b,0x1b0e0eabaa0e0e0e,0x650531b501b501b,0x5050505053505250,0x60653500e500e50,0x5006065253535253,0x520e0e0e0e061b50,0x606065252535352,0x5252505052505050,0x5050535006535253,0x505050500a505050,0x5050505050505050,0x50500b5050565050,0x505050500a505050,0x5050505050505050,0x505050500e505050,0x52303f5250505050,0x505050500e1f3f0e,0xe521f5250505050,0xa1b500a4f4f0a0a,0x501b501b4f4fc01b,0xe500a5052504f4f,0x4f4f50504f500a50,0x88564f524f504f50,0xe4f1b4f0b0e4f56,0x4f524f504f504f4f,0xe4f1b4f0e0e4f1b,0x4f064f064f524f52,0x7050c10a0e521f52,0x505650505050c350,0x5053500a500e5056,0x700e525656525350,0x5053505650520e1f,0xae0a565256525053,0x50505050b050af50,0x5052500a0b500b0b,0x5006500e500e500a,0xb1f0b0b0b0b0650,0xe0e0e0e5288af52,0x5052505006505006,0x5050065050065052,0x505052560b560b52,0xe520e5250]) n96_cfg n96_l6 n96_len6 rfl (by decide +kernel)
def n96_d7 : List (List Nat) := ((n96_d7_0 ++ n96_d7_1) ++ (n96_d7_2 ++ (n96_d7_3 ++ n96_d7_4)))
theorem n96_l7 : LevelN true n96_T 7 n96_d7 := (LevelN_append (LevelN_append n96_l7_0 n96_l7_1) (LevelN_append n96_l7_2 (LevelN_append n96_l7_3 n96_l7_4)))
def n96_x7 := toC16 n96_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len7 : 58 = n96_d7.length := by decide +kernel
def n96_d8_0 : List (List Nat) := [[w77,w90,w108,w124,w137,w153],[w77,w90,w108,w124,w137,w138,w144],[w13,w61,w90,w108,w124,w137,w144],[w61,w73,w90,w108,w124,w137,w144],[w6,w61,w90,w108,w124,w137,w144],[w7,w61,w77,w108,w124,w137,w144],[w61,w77,w90,w108,w124,w135,w137,w144],[w61,w77,w90,w108,w124,w137,w142,w144],[w61,w77,w90,w108,w124,w137,w153],[w61,w90,w108,w114,w124,w137,w144],[w12,w61,w90,w108,w124,w137,w144],[w60,w61,w90,w108,w124,w137,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_0 : LevelN true n96_T 8 n96_d8_0 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 256 8 [0x1c06101c1b1b110a,0xf061d0a1c1d060a,0xe0a1f0e061e0a0a,0x1d201b1d061b1b06,0x1b0e06110f1b0f06,0x6061d0621060e1f,0xe061f0621060621,0x1f1d22061d221d06,0x30303170f0e0e1d,0x303030303030303,0x3030a0303030303,0x307030303030303,0x303030303030303,0x303030303030303,0x303030303030303,0x303030303030303,0x2523242303030303,0x3030c030a230a23,0x2623242308030303,0x3030d030a250a25,0x2625272509030303,0xa0a0a0a0a030a03,0x30a0303030b030a,0x507031403140503,0x14051405140d1403,0x528140a05030503,0x507290a052a2907,0xa050a0a0a050303,0xa05260a0a050a0a,0xa0329090903260a,0x3030503050d1403,0xa030a030a030a0d,0x50505052b052903,0x14050a1414051405,0x505290526141405,0x2926290a290a2929,0x1405140514051426,0x2c0a0a0a0a0a0a05,0xa0a0a070a03030a,0xa032c2d0a030303,0x3032c030a032e03,0xa032f03030a0a0a,0x307030a030a2c03,0x2c072cb62d0a0a03,0x2e142c072c0a2c2a,0x30303142e0a2c32,0xa2cb7260a2f0a2c,0x336032c10260a2f,0xa0a032c0337032e,0x3262626032f030a,0x2c2c2c2c2e2c242c,0x2c2e2e2c2f2c262c,0x260a2f2c2f2e262e,0x30a0a0a2f0a2cb8,0xa060a030307030a,0xa0303030a030a0a,0xa2a0a073cb92d0a,0xa320a143d073c0a,0xa0a030303143d0a,0xa03260a0a0a260a,0xa033d030a033c2d,0x3030a0303060a03,0x3c033c030a030a06,0xa030a033d033d03,0x2626260326030a0a,0x3c0a3c3d3c243c03,0x3d0a3d263c263c0a,0xa0a0a263d263d0a,0x30a0a0a0a0aba26,0xa060a03030f030f,0x120345030345030a,0x2714072424070a0a,0x1c45460303031427,0x307070703461c45,0x60a030a0314030a,0x30a0603030a0303,0xa0a24030707030a,0xa0a270314140703,0xa0a0a030a0a1403,0xa0a45030a0a0a03,0xa07140724074503,0xa14460724070a07,0xa0a461427140a14,0xa0a0a0abb450a,0x8004904080800,0x5090549040c0449,0x30a040a0d0449,0x603040308000803,0x80b4a4a0b062424,0x80808080000,0xa08080805050908,0x8030a0008030003,0x4a084a0824082403,0x8030803bc080708,0x709084a07240703,0x80a080908080808,0x2424081c08260824,0x8004d0808080000,0xd0c0c0d06084d00,0x306080a060a0a06,0x308030800080300,0x80000080b0a1f0b,0x84e080000080808,0x808080a082c080a,0x30a00080300030a,0xa07080a080a0308,0x8074a0703080307,0x814080808080708,0xabd4a0a08070908,0x1b1b01081c08260a,0xa2101061b1c0a01,0xa22011d2006010a,0x10f060a0a1d010a,0xa06011e0a0a0a0a,0x10e010a0a1f010e,0x10100a011b011b0a,0x1b010a0a24011b1b,0x20010a0a27012020,0xa0a0a01b80a0a0a,0x48010a0a0a01ba0a,0x11b011b10010a0a,0xa010a0a01200120,0x1c014801bb0a110a,0x1b201b241b011c1c,0x1b1c1b0a0a1bbd0a,0x200a0a20f70a2024,0x303260a0a27201c,0x303030007030303,0x303030303030303,0x3030303030303,0x3000003000003,0x300030300030003,0x300240303000300,0x30700004a030300,0x700074e2a004e,0x700070007072a,0x300320303001403,0x300240303000a03,0x300480303002603,0x264e4a4e0a4e244e,0x141424260a24240a,0x29070528140a0514,0x3030507290a052a,0xa0a0a050a0a0a05,0x260a0a05260a0a05,0x14030a0329090903,0x30a140303030514,0x529030a030a030a,0x51405050505052b,0x14140514050a1414,0xa29290505290526,0x514262926290a29,0xa0a051405140514,0xa0a0a0a0a0a0a0a,0x2a0a2c072cb62d0a,0x2c07070a2c0a2cf8,0x2e0a2cbe320a2e14,0xa2c03030314140a,0xa2f0a2cbf260a2f,0xa032c2d0a031026,0xa0303030a032e03,0x30a032f03030a0a,0x337032e0336032c,0x32f030a0a0a032c,0x2e2c242c03262626,0x2f2c262c2c2c2c2c,0x2f2e262e2c2e2e2c,0x2f0a2cc0260a2f2c,10]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8_1 : List (List Nat) := [[w61,w90,w108,w124,w137,w138,w144],[w5,w61,w90,w108,w124,w137,w144],[w58,w61,w90,w108,w124,w137,w144],[w7,w61,w108,w124,w137,w144],[w61,w90,w108,w124,w135,w137,w144],[w61,w90,w108,w124,w137,w142,w144],[w19,w61,w90,w108,w124,w137,w144],[w61,w90,w108,w124,w137,w153],[w47,w90,w108,w124,w135,w137,w144],[w47,w90,w108,w124,w137,w142,w144],[w19,w47,w90,w108,w124,w137,w144],[w47,w90,w108,w124,w137,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_1 : LevelN true n96_T 8 n96_d8_1 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 512 7 [0xc06030180c0603,0x2806030180c0603,0xc06030180c0603,0xc06030180c0603,0xc06030180c0603,0xd820a0180c0603,0xc0e030180c0603,0xc0603018480603,0x8c48230197c0603,0x1c060a118284625,0x8c14030180c0603,0x284a0a128984624,0xc06030180c2803,0x2806261289c4a0a,0x28140a050281403,0xc14030180c1403,0xb4140a050281403,0x28142a0501c78b9,0x28640a0a0f40e3c,0x280603018507a0a,0x98140a05098140a,0xc14031e0b41403,0xc140a01828063d,0x28060a0500c0603,0xc7a031e00c7803,0x28140a01828063d,0xc4c261300c4c03,0xf0143c1e8f0483c,0x287a261e098780a,0x284c3d130f4143d,0x28140a61098140a,0xc06030180c060a,0xc06030181c0603,0xc54030180c2003,0xc806030181c0603,0x2806030a00c0603,0xd86480180c0603,0xc06101300c0603,0xc06030180c0603,0xc06030180c0603,0xc06030180c1403,0xc06030180c0603,0x2806030180c0603,0xc406030180c06c4,0xb0582e160905803,0xb05e2c188b0582c,0xbc5c31170b05c2e,0x28142f160285e2c,0x900e0a0911420c5,0x1c2827138500e24,0x1982211089140e07,0x9c2807050900e45,0x2814c105028280a,0x900e450504414c4,0x1c14071201c2807,0x2828270a0900e24,0x318220a138504e14,0x202245088298e11,0xa4002a000a41008,0x509c05190149c07,0xa8140001800142a,0x1289424120904803,0x14000000000944a,0x3205407000000a00,0x1c0600038000600,0x4807038000e07,0x138004a0381c0007,0x5000070281c0e07,0x5200148500e00,0x1c0e05000a40029,0x1380a4e029380a4e,0x90542a000285405,0xa89000130a81400,0x904824120980048,0x5808040204824,0x284e4e038b0002a,0x28582c05028584e,0x28062c050000600,0x128144a,0x1c002c0001c004e,0xc0007000004807,0x1c0007018000e00,0x1380007270009407,0x1c5807038b0d200,0x580a038001400,0x138584e12138002c,0xc89c14000a80014,0x1c0e2c25138944e,0x9058c925090482c,0xb09000130b04824,0xc140a028980048,0x142805050280605,0x280a030281c0614,0xa81429038160814,0x1c0e0a148280b05,0x142814160501405,0x280acc240285e0a,0x24120908098142f,0x140a2e148281429,0x285e2c05028582e,0x140a72028a45e0a,0x502805160140a05,0xc42814028bc0a0a,0xb05229028145205,0xb05e29188a45829,0xb82814170280a14,0x1cc142f160145c05,0x40200a1782858cd,0x9c401b050903610,0x308140a60028400a,0x6c36ce05120140a,0x2836200d880361b,0x31d8c11088443611,0x6d9e480886c901b,0x324481b1006c481b,0x9036480dc1c141b,0x819a0a1040c4e20,0x2020100809c4048,0x201000000200e08,0x200003040200a05,0x201008040200600,0x8040201008,0x5000140000,0xc00080000c0007,0x1c00070001c0007,0x200a07048201000,0x1008040001000,0x140008000200008,0x240a09028241009,0x200077040141205,0xf00804000ee08,0x1dcee08000701008,0x1c10083b9dcee77,0x201008040000008,0x201008040201008,0x200600040000608,0x8040201008,0x1e80007001e40000,0xc0007000000e00,0x1c0007018001000,0x2000080001c1000,0x2000080401c1008,0x1000040201000,0x28083d1e4ee79,0x1e0f209040200008,0x1dcf40803820f079,0x1dcee773d340f077,0x380804000f008,0x240a090480c0a08,0x140605048140609,0x241209028500a03,0x1c1209040161608,0x501209048240a07,0x15a41c048241205,0x2412103c0241209,0x141209048241214,0x241209048241205,0x14fc09048241209,0x1e80a05028140a72,0x1428053e8142805,0x1f8f47e048140a09,0x24127d3f1fcfc7a,0x141214048241205,0x34d00773e9e80a09,0x4420103b9f4ee7a,0x70f8200d870ee1b,0x40ee1c080403820,0x6c361b0e070381c,0x44ee1b1006c401b,0x7036480d844221b,0x1dc36200d9dc361b,0x6c381b869dc36d0,0x34cee20851f04077,0x4020103e0803820]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8_2 : List (List Nat) := [[w77,w90,w108,w124,w137,w139,w144],[w64,w77,w90,w108,w124,w137,w153],[w13,w29,w77,w90,w108,w124,w137,w144],[w48,w77,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w148],[w73,w77,w90,w108,w124,w153],[w77,w87,w90,w108,w124,w137,w144],[w6,w7,w77,w90,w108,w124,w137,w144],[w6,w77,w90,w108,w124,w137,w153],[w6,w77,w90,w108,w124,w153],[w77,w90,w108,w124,w137,w140,w144],[w77,w81,w90,w108,w124,w137,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_2 : LevelN true n96_T 8 n96_d8_2 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 256 8 [0x808080808080708,0x808080808080808,0x308080808080808,0x808080803080808,0x70c0c0708080808,0x308060806060606,0xb07070b03080808,0x808080808080808,0x308080808080808,0xc06080808080808,0x80808080d080c06,0xc080c830c0b0908,0x606d48406060608,0x608080806080606,0x5006530a06500808,0x606501b5006531b,0x1d50065322500653,0x653d40650500653,0x1f5006530f065050,0x1b501b1b0e500653,0x500650060a501b50,0x5006065053500a06,0x500a500a0a500a06,0x53531b5350505386,0x1b061b060606061b,0x53505350531b1b1b,0x5350535050535050,0x8753530653530650,0x50b0606531c53,0x809080507080c08,0x2b00000c080d0800,0x7080c0008000808,0x480c060c8a0c0303,0xc08080303080b0c,0x2b080d0505080505,0x82b8b082b081d08,0x80505080803030d,0x30a2d0a8a8a080d,0x60a0a07032d0303,0x82d082d0c060606,0x92d092d0d1d0c06,0x72d030303030d1d,0x1f1f1f1f0b0e0606,0x303b62d0a030b0e,0x1d030a03062d030a,0x2d0a0f0306030a03,0x360306030a030e03,0x306060337031d03,0x6031f030e06032d,0x6060606061d060f,0x1d061d1d060e061f,0xd5450f0e060e1d1f,0xa2db70a0f0e0f06,0x1c1d060a1c06102d,0x260e060a0a061d0a,0x2d1d060f2d060e0a,0x1f0e060f2d061d88,0x6061d060f060e1f,0x1d060e061f060606,0xe060e1d1f1d061d,0x61e0f0a0f0e060f,0x210606d53006300f,0x2206221d06062106,0xa30b80a100f0e1d,0x1c1d060a1c061030,0x30060e0a1f0e1d0a,0x1f0e1d88301d060f,0x1f061d060f060e1f,0x60a0e1d1f1d0e06,0x2d03030a0a03032d,0xa0303b92d0a0307,0x33d030a033c2d03,0x77030a032d0a030a,0x3c0a0a0a030a030a,0x3d0c3c082d082d0c,0xa0d3d092d092d0d,0x26030303032d2d06,0x3c0b261f2d1f2d0b,0xa033d033d033c03,0x2d032603d62d2d03,0x3c773c3d3c773c03,0x3d7c3d263c773c0a,0xd78f0a263d7c3d0a,0xa0a8f268f0ad88f,0x303030307070a0a,0x7030a0a06060303,0x60a9006d62d0a03,0x1f0e03031d0a911d,0xa031203450a0e0a,0x608080606060a0a,0x1f0e03031d09091d,0x62d0a0a0a0a0e1f,0xa06030306060303,0xa0606060a0ad945,0x6d70a1b0a1b0a0a,0x1d06060a0a210a06,0xa1d1d0a0a220a1d,0xa0a1f0a0e0e0a0a,0x100a0a0a0a0a0e0e,0x1d0a0a1d060a0a06,0xa060a0a0f060a06,0x60e0e0a0a0e0e06,0x61d88301d060f30,0xe0a06d90a300a0a,0x61d060f060e1f1f,0x60a060f060f060a,0x1d881d0a060e061f,0xe0e1d1f1d0a0688,0x301e0a0f0f0a260a,0x210a210f0ad8300a,0xa87220a22880a86,0x30ba0a101e0a1c17,0xa1c0a1c0a10300a,0x1c0a1c1e0a1c0a1c,0x883087300f308610,0x880f86301c30da30,0x1c1c870f1c1c860f,0xc07070000070788,0x6690c0c690c0000,0x6060612060606,0x12120b03060a0003,0xc0007000000000b,0x70600060600,0xb03000800030006,0xc00060c000700,0xc0c000c0c69,0xc0800030008000c,0x60c060c06000c00,0xb090c0d0009000d,0x6060c0c0c0c690c,0x606060606db9606,0x530b0006061f0006,0x1b06530a061c0606,0x606531b1b1b1b1b,0x606062053532053,0x686484886068606,0x5306530606531b06,0x606531d53065322,0x606060653db0606,0x606531f0606530f,0x6530606061b060e,0x60606061b53531b,0x6531b1b1b1b061b,0x5306065320535353,0xf06530606530606,0x5320535306535306,0xb06065320]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8_3 : List (List Nat) := [[w40,w77,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w149],[w77,w86,w90,w108,w124,w153],[w5,w7,w77,w90,w108,w124,w137,w144],[w7,w74,w77,w90,w108,w124,w137,w144],[w74,w77,w90,w108,w124,w137,w144],[w7,w77,w90,w108,w124,w137,w153],[w7,w77,w90,w108,w124,w153],[w77,w90,w108,w124,w137,w141,w144],[w77,w90,w108,w124,w137,w144,w150],[w77,w90,w103,w135,w137,w144],[w77,w90,w103,w108,w137,w143,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_3 : LevelN true n96_T 8 n96_d8_3 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 256 8 [0x303030a0a060606,0xa080a0c062d0a03,0xa090a0d1d0c0608,0xa030303030d1d09,0xa260a0b0e06060a,0x303030a030b0e0a,0xa031d030a03062d,0xe06030a03060603,0x1d033c0306030a03,0xa0a0a0306033d03,0x60f060326030e03,0x62606060606061d,0x1d261d061d1d060e,0xa06dc260a0e060e,0x111c1b1b110a0a0e,0x1d0a1c1d060a1c06,0xe0a1f0e060a0a06,0x1d201b1d061b1b06,0xe1f1b0e060f1b06,0x60606061d060f06,0x61d1d060e061f06,0x60f0e060e1d1f1d,0x6dc0a0a0f060f0e,0xf06118f1b1b110a,0x1f0e1d0a881d060a,0x210606110f0f0e0a,0x2206221d06062106,0x61b1b06110f0e1d,0xe1f1b0e1d201b1d,0xe061f061d060f06,0xa0303030e1d1f1d,0x60a9006d62d0a0a,0xe0303031d0a911d,0xa039703450e0a1f,0x3c24243c0a0a0a0a,0x452603033d27273d,0xa2d0a0a0a0a2645,0xdd450a8d8d030a0a,0xa0a0a0303030a0a,0x98360a0a45034503,0x303379999373698,0x60a0a0a26454526,0x90062d07030a0306,0x7061d0a911d060a,0xa0a0e0a1f0e0303,0x3030a0a0a2d0a0a,0xa0a0a0ade450a0a,0xa03030303060a0a,0x36080a080a0c362d,0x37090a090a0d370c,0x30303070a060a0d,0xa0a0a260a0b0a03,0x362d0303030a030b,0xa030a0337030a03,0xa030a030a0a0a03,0x3703370336033603,0x260326030a030a03,0x360a363736983603,0x370a37263626360a,0xa0a0a263726370a,0xa0a0a0a0a0adf26,0x6060a0a1c451c45,0x6210f210f060606,0x1d228822881d1d06,0x1b1b0e0e1b1b1b1d,0xc6110a0a0e0e1f1f,0xa0f0611450a1b1b,0xa0f061d0a881d06,0xa1f0e0f06d90a45,0x201b1d061b1b060e,0x61b1b0f060f061d,0xe0e1f1b0e0e061b,0xf061b061d060f06,0xe061f060f061b06,0xf06201d881d2006,0xdd450f0e0e1d1f1d,0xf0f0fdfde45451e,0x88201b210f210f1b,0x481b174520228822,0x1b1bc711bb111011,0x201b0f0f1b114511,0x1b454848e0208888,0x481b201b201b1b1b,0x1b0f1b111b481be1,0x2048200f1b481b20,0xc07070707070788,0x60d0c0c0d0c0d0d,0x606060612060606,0x12120b03060a0603,0xc0c0d0c0d0d0c0b,0x60607060606060d,0xb03060706030606,0xc0d0d0d0d0b0707,0xd0c0c0d0c0c0d0c,0xc0d0c080d090c08,0xd0c0d0d0c0d0d0d,0xd090c080d090c0d,0x6060d0d0d0c0d0c,0x606060606e3e206,0x70b0606061f0606,0xd0d0c0707070707,0x1f1f060d0c0c0d0c,0xb0b1f0b0b0b0b06,0xc030b0a0b030b0b,0x60d0c0c0d0c0d0d,0x70b0b0b0b060707,0xb070b030b0b0b0b,0xc0d0c0d0d0d0d03,0xc0d0c0c0d0c0c0d,0xd080d090c080d0c,0xd0d0c0d0d0c0d0c,0xc080d090c0d0d0c,0x60b0b061f0b0609,0xd0b0b06061f0b06,0x708070807070d0d,0x80808080807080d,0x817080b080f0806,0x80807070d07070d,0x70b060707060707,0xd060d13070d0b07,0x1308060b0d0b0d06,0x60813080b080f13,0x96f6f0f0b060f0f,0xc090c090d6f096f,0x909060906090d09,0xd098909a0090909,0x6f0d0d0c0c0d0c0c,0x91d0c060606060c,0x9a06f6fa00c0c09,0x60c0d0c0c0d0909,0xc0c0d0c0d0c0c0c,0x8090c0d0c0c060d,0xd0c080d09091309,0x606060d0d0d0d0c,0x90c06060606e489,0x90c]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8_4 : List (List Nat) := [[w77,w90,w103,w108,w124,w137,w144,w153],[w77,w90,w103,w108,w124,w137,w153],[w10,w77,w90,w103,w108,w124,w137],[w71,w77,w90,w108,w124,w137,w144],[w77,w85,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w144,w151],[w77,w90,w108,w124,w137,w151],[w75,w77,w90,w108,w124,w137,w144],[w77,w88,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w142,w153],[w3,w9,w77,w90,w108,w124,w137,w144],[w65,w77,w90,w108,w124,w137,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_4 : LevelN true n96_T 8 n96_d8_4 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 512 7 [0x180c0a0e018361b,0x210c0b432181686,0x180c1b0d8181086,0x6c161b0306c3a1b,0x180e1b0386c161b,0x3880c06030740c06,0x180c52070180c06,0x180c062907c1606,0x7c0c0d030101c0b,0x381c0606818081f,0x18a4060303c3a06,0x148a652299480c17,0x2240c53040101004,0x10a65229948a606,0x180c06030240809,0x6c0c0605818160b,0x18a41b0d86c361b,0x14c0c52050183806,0x148a6532914ca452,0x2180c86030180c06,0x6c0c06292190c86,0x1480c53031483606,0x14ca61d2914c3652,0x6c0c0603018a41b,0x18a41b0d86c3606,0x180c520e818a406,0x180c062938c0c06,0x1483e06031481e06,0x3c3a06290380c06,0x148a453031480c52,0x14ca4520314e3c06,0x18a65329148a652,0x14ca45329818a4e4,0x2c160b03018a652,0x288160b0582c160b,0x19440b0302c0c06,0x28d46a251a8944a3,0xd46a350302c0ca2,0x2900c06510d46a35,0x28944a3032881406,0x180ca251a8d44a3,0x186a06032880c06,0x2894406518194435,0xd546a30ea894635,0x194406030180ca2,0x180ca20e8194406,0x194406030194406,0x28c0ca2032881e1d,0x28d44a20328c0ca2,0x201008518194406,0x200604018201404,0x200808020200808,0x101004048100604,0x2010060200c0809,0x201604040201404,0x281008040280808,0x201004040201008,0x201008020101008,0x201008050200809,0x200808040201008,0x280809048100808,0x2944ca51329414a5,0x101004020100804,0x240808020200808,0x281204048101204,0x28080a05028140a,0x1c0604050000600,0x200e00003200ebc,0x140804000000807,0x5c100f0403c0805,0x1008000202e08,0xc000800020000c,0x1205048001a05,0x3c080f000180803,0x103e00058100c00,0x10000002c001f,0x240a09000140008,0x1c00070003c0e00,0x1c0e040001c0007,0x102800038140007,0x800020000800,0x100a04028100a04,0x3c1e0f0783c1e05,0x300e070381c0e07,0x74180c0e830160b,0x2c160b030381c06,0x2c160b05828161f,0x30060b0502c060b,0x74180c0e830160b,0x2c160b030381c06,0x2c160b0581c1607,0x30060b0382c060b,0x30160606030180c,0x30160b060301606,0x20160c0602c160c,0x7418060402c180c,0x74160c0602c160c,0x2c120c0682c180c,0x38160603024180d,0x2c0c060582c0c06,0x30180b058200c0e,0x1c0e070381c0e0c,0x30181d0601c0e0c,0x7c1606050280c1d,0x74180703830160a,0x180e0703074180c,0x30180c0581c0e0b,0x1c0c0c03818180c,0x74180605830160c,0x380c0c0e830160c,0x2010080782c0c0f,0x200608018200c08,0x201008040201008,0x201008068200608,0x201006040201009,0x200c08018201808,0x281008040181008,0x201008040201008,0x20100d040201008,0x181008040201008,0x201008040281008,0xb46c0d040201008,0xd84c06030180c0d,0x201008040206c26,0x201008040201008,0x344c0d030340c0d,0x19ca26030180c26,0xc0006030180c06,0xe07018201400,0x2000000401c1000,0x1810060429c100d,0x2000080b8202e08,0x200008000300008,0x181200068340600,0x180006030340009,0xc06018001806,0xb000180c1f,0x1a0d000200008,0x180c00030340007,0x3400070001c0006,0xc69000340006,0x340006000180006,0x5c1a17068181a06,0x180ce60b8180c06,0x140365064af40c06,0x140a45028140a0d0,0x84a05072940a088,0x1400c5074141ce50,0x18a4880d9480c50,0x6dd20610940a0e6,0x140a4508f14836ea,0x141d60610884a021,0x140425029084a006,0x191052441484452,0x1008ac28018a010,0x3008040b810080d,0x280809020340804,0x100804568115a04,0x180806020100804,0x104c04040101a04,0x100804022b40807,0x111604060100804,0x100804022b55a0b,0x181804020101a04,0x201408040201006,0x2010080400c1003,0x200608040201008,0x20100904020100d,0x201408018201808,0x2810080402c1008,0x201008050201008,0x201008040201008,0x200c08040201008,0x201008040201008,0xb4780d040201008,0xf01c06050f00c0d,0x201008040201c26,0x201008040201008,0x344c0d030343a0d,0x19d826050380c0e,0x281c0a]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8_5 : List (List Nat) := [[w77,w82,w90,w108,w124,w137,w144],[w77,w90,w108,w127,w137,w144],[w77,w90,w104,w124,w137,w144],[w77,w90,w108,w124,w137,w145],[w19,w77,w90,w108,w124,w153],[w3,w77,w90,w108,w124,w137,w153],[w76,w77,w90,w108,w124,w137,w153],[w0,w77,w90,w108,w124,w137,w153],[w77,w89,w90,w108,w124,w137,w153],[w1,w77,w90,w108,w124,w137,w153],[w77,w90,w107,w108,w124,w137,w153],[w2,w77,w90,w108,w124,w137,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l8_5 : LevelN true n96_T 8 n96_d8_5 :=
  levelStep_fast (nl := 58) (nx := n96_x7) (hintWords 512 7 [0x20140001800140a,0xca038280e03,0x2000000401c1007,0x28100604028100d,0x200008050201c08,0x200008000300008,0x2201200068340600,0xc000c030340009,0x160e030000e07,0xb0007c3e1f,0x1c000d000200008,0x180007000180c00,0x34000d0001c000e,0xc00030000c00,0x340c0d0e8340006,0x5c1e0e030381a1f,0x32c140f0703c0ced,0x20100868820de08,0x200c08048201208,0x30100a04038100a,0x341209068301008,0x7cde0e0303cde06,0x201808048201a0e,0x34100c04030100c,0x241a09068241a09,0x3c0cee0b83c1c06,0x240e090381c1e0e,0x241209038241807,0x2c120a048181209,0x300e07060241409,0x1c0e060e824121d,0x24180b0381c1606,0x300c0c030301809,0x742a090302c180b,0x18121d0482c120f,0x330140f058181e0e,0x28120c690244009,0x240c09048241209,0x30120a04838120a,0x7412090e8301e20,0x7c400e0303c4006,0x18180c04824180e,0x181c0c0f8300c0c,0x243a090e8243a09,0x1581e0e0303c1c06,0x88ad262b158ac22,0x88a65693888ac20,0x15844531095a5021,0x3341529110384422,0x28ac53699584056,0x1581c562b158ac56,0x74a60f1014cac0a,0x383e2007074ac56,0x14c3e5329958ac53,0x18a6560e9583a0e,0x14c14060314c3806,0x6c0c062986c0c06,0x88a606298180c53,0x180c530e94c0c53,0x180c062985c0c06,0x7c10060314c1e06,0x6c260e030180c53,0x18a61b0d86c361b,0x18385329870a606,0x7c1c060e0180c06,0x6ca6060314c1c1f,0x180c060306ca653,0x14c1c1b0d8380c1b,0x14c0c062994ca653,0x14c10060314c0c06,0x18a653030381006,0x18a61f29838a653,0x381c0a070381606,0x38380e07038360e,0x181c0e070701c06,0x381c0e0e0383a0e,0x381c0f030381c1d,0x380c0e0b8381c0e,0x28140a050281c0e,0x70140a05028141c,0x38380a05028140a,0x781c0a070381c0e,0x381c0e070281c0e,0xc10e30588c10c0e,0x3801c0e0703860b2,0x2c50c0e070381c0e,0x381ce70703962b2,0x381c0e070381c0e,0x381c0e070381d21,0x381c0e070381c0e,0x28360a0d828140a,0x281421050181448,0x28440a0e8280c0a,0x40140a05074140a,0x28140a0507c140a,0x28140a05028380a,0x28140a07028140a,0x38140a070381c0a,0x1206048181201c0a,0x28140a070c09030,0x2181c1f0f8381c48,0x29d00a072cd68b3,0x381c1f0f838140e,0x7c1c0a0702a440a,0x381c26050381c1f,0x1201c0e05038380e,0x7036480e06c3648,0x38409f0e080369e,0x381c0e6d0381c0e,0x181c1f070381c0e,0x380c0e07038900e,0x741c0e071201c1d,0x381c0e078181c0e,0x381c060705c1c0e,0x6c401b0d86c360e,0x381c0e070383620,0x38360e073841c48,0x6d3c1b070381c0e,0x381c0e748381c20,0x48c1c0e070381c0e,0x381c0e070381c0e,0x703e0a0f8381c0e,0x381c0e0507c3e1f,0x6c3e1f1087c0c1b,0x7c3e220f8744006,0x6c221f0f87c3a20,0x6d9e480e070361b,0x70381b0e070381b,0x7c1c200e070401b,0x7c3e0e070703e1f,0x6c401b0d86c360e,0x1203e1b0f8383620,0x6c1c1b0d8381c0e,0x7c1c200dad4360e,0x6c3e0e0f83836ea,0x7c1c209207c1c0e,0x7c3e0e070803e0e,0x14c361b0d86c361b,0x18a60a030700c06,0x14ca686298180c53,0x190c06030180c1c,0x180c53070381c0e,0x18a6062986c0c1b,0x14ca61b2986c0c06,0x183606030180c1b,0x180c53070381c0e,0x14c0c531114c0c53,0x400c0603018a61d,0x184206030180c53,0x14ca6532994c1c06,0x180c53758180c06,0x180c53070180c06,0x14ca6062994c0c06,0x2c0c0629838a60e,0x180c530e0180c53,0x18a61b03018a60a,0x18a6060314c3606,0x183a530314c4453,0x6c3e060305c0c06,0x18a61b0d86c361b,0x18385329870a606,0x7c1c060e0180c06,0x6ca6060314c1c1f,0x180c060306ca653,0x14c1c1b0d8380c1b,0x14c0c062994ca653,0x180c060314c0c06,0x14c0c53298181c06,0x180c530f94c1c53,11]) n96_cfg n96_l7 n96_len7 rfl (by decide +kernel)
def n96_d8 : List (List Nat) := ((n96_d8_0 ++ (n96_d8_1 ++ n96_d8_2)) ++ (n96_d8_3 ++ (n96_d8_4 ++ n96_d8_5)))
theorem n96_l8 : LevelN true n96_T 8 n96_d8 := (LevelN_append (LevelN_append n96_l8_0 (LevelN_append n96_l8_1 n96_l8_2)) (LevelN_append n96_l8_3 (LevelN_append n96_l8_4 n96_l8_5)))
def n96_x8 := toC16 n96_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len8 : 72 = n96_d8.length := by decide +kernel
def n96_d9_0 : List (List Nat) := [[w61,w77,w90,w108,w124,w137,w144],[w61,w90,w108,w124,w137,w144],[w47,w90,w108,w124,w137,w144],[w64,w77,w90,w108,w124,w137,w144],[w13,w77,w90,w108,w124,w137,w144],[w73,w77,w90,w108,w124,w137,w144],[w6,w77,w90,w108,w124,w137,w144],[w77,w81,w90,w108,w124,w137,w144],[w14,w77,w90,w108,w124,w137,w144],[w77,w86,w90,w108,w124,w137,w144],[w7,w77,w90,w108,w124,w137,w144],[w77,w90,w103,w108,w124,w137,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l9_0 : LevelN true n96_T 9 n96_d9_0 :=
  levelStep_fast (nl := 72) (nx := n96_x8) (hintWords 512 7 [0x1c24120181c0e03,0x1c06130504c0607,0xc2a0a0a80c2814,0x5814b70183c1414,0x2820030b8281e03,0xc0e120185c0618,0x1c0e10080480607,0x500e03800282003,0x5006b8050400614,0xd740a0800d720a,0x401410018401410,0x5006070181c2003,0x4422030500c2803,0x4020100189806bb,0x2f40e1403af00e03,0x504c070801c1407,0x9828100a0282905,0x402026052f8200a,0x500f085f81c2010,0x31186c2608518107,0x1c0e07080442210,0x1c22070a01c2807,0x440e1003b142211,0x500ec60381c2211,0x1c22078801d8e07,0x4428c80a43c2810,0x4022c9088402014,0x482407088402011,0x402414090a02807,0x1c2012080482012,0x1c28070a01c0e07,0x400e10038440e11,0x32c0e1403b280e07,0x5020070801e2807,0x4028100a3302913,0x202010083342010,0x300e08038302607,0x300e070401c1007,0x501007060541007,0x200e0c670200e0c,0x1c18100401c180f,0x200e080381c2e08,0x200e08038481007,0x200c08060201407,0x30100a0402c100a,0x1c180c038301008,0x1c0e0b0301c0e06,0x20180806020180b,0x18100c04030100c,0x30500c05830500c,0x24200b0333c2006,0x240e140a8242814,0x4c1807048a05a07,0x542a09038302609,0x282a09440282a09,0x54128913068120f,0x2428095c0282e26,0x501209050241828,0x241414090242a09,0x30120a04828120a,0x5012090a031a014,0x22428260a220280a,0x220180c048241814,0x504c0c44830140c,0x2428090a0242809,0x29102605221100a,0x180e2d078182c0f,0x4c0c07033445a07,0x742806038182606,0x3c0c140e8540c15,0x348200f0703c0c0f,0x282017078381e06,0x3c0c10168285ab9,0x283a0a440740c0a,0x381e06078281e12,0x181e2d030381426,0x3c5a060ea205a1d,0x3c0c0e0f87c1c06,0x180c06030183a06,0x183a1d030380c1f,0x3c1c06070743e1d,0x281e0e07819a610,0x280e2d0b0281e0f,0x4c1e07053505a07,0x220280a03848260a,0x481414140541415,0x5814101305c1412,0xb4142d5d0282e26,0x22014120503c1410,0x28240a07828240a,0x484c0a130281e12,0xb5102d140b41e2d,0x405a26053545a0a,0x3c140f4403c2426,0x284c1207898140f,0x985088130291088,0x4014d708358200a,0x1c2407038302026,0x1c0e070381c1812,0x501807038300e07,0x18241203050180c,0x1c0e0705848240b,0x5418070601c0e0c,0x180e0c0a0300e0c,0x1c180f0301c18d8,0x1c2e0b03830220b,0x1c0e0c0381c0e07,0x180e070301c180c,0x300e0c0581c0e0b,0x18180606050180c,0x50180605830160c,0x440c0c0a030160c,0x242a090882c0cd9,0x502814048541214,0x4c12140601c1214,0x541207038240e0c,0x2428140a8242814,0x50281504850281a,0x302809038242814,0x241209048263009,0x224128904a201288,0x50280c0381c1809,0x1c28140381c0e09,0x300e14038500e14,0x220180c038241207,0x51120c44831100c,0x2428090a0242809,0x191088442211088,0x3c0cda05048140f,0x18228f0381c220a,0x7414880e818140f,0x283e0e030281406,0x180e060883c1e0e,0x500c070304c0c13,0x18281d0a8182a1d,0x441e0e078180e07,0x402e0f0703c0cdb,0x500e1d0301c0e06,0x181e0f0781c0e1d,0x3c0c0e0f81c1c07,0x180c06030183a06,0x183a1d030380c1f,0x3c1c06070743e1d,0x3741e0e07819b811,0x37dbc12228488a16,0x4c1e070383c1e0f,0x22028140381c260f,0x1c0e140a0551015,0x6022110885c8a07,0x1d8a115d8442e45,0x3c1e07089142207,0x1141e14442202807,0x1c8a45229141ed5,0x1c28070a01c0e07,0x3c0e070381c1e0f,0x1c1e07038440e45,0x3c0e0f0383c0e14,0x501e14440501e07,0x45c01107a202888,0x1c0e11228441ee1,0x1c0e0d0381c0e07,0x341807068480e12,0x181a0c06034180d,0x2c2412058182412,0x340e070381c0e0d,0x300e0d0681c1807,0x181a07060300e0d,0x2c0e07058180e07,0x3428070681c0e0d,0x3c0c0706b880c07,0x2c0e0d7182c0e0d,0x1c1ae40a01c1a17,0x1c192d068300e0d,0x301a0d06034180d,0x34180d060501ae5,0x3a0160673b980c0c]) n96_cfg n96_l8 n96_len8 rfl (by decide +kernel)
def n96_d9_1 : List (List Nat) := [[w77,w90,w108,w124,w135,w137,w144],[w16,w77,w90,w108,w124,w137,w144],[w77,w90,w106,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w142,w144],[w8,w77,w90,w108,w124,w137,w144],[w19,w77,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w144,w152],[w3,w77,w90,w108,w124,w137,w144],[w77,w90,w108,w124,w137,w144,w153],[w77,w90,w108,w124,w137,w153],[w4,w77,w90,w108,w124,w137,w144],[w10,w77,w90,w108,w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l9_1 : LevelN true n96_T 9 n96_d9_1 :=
  levelStep_fast (nl := 72) (nx := n96_x8) (hintWords 512 7 [0x219408038218cbc,0x201208048201008,0x20260809821d208,0x202e08078201e12,0x341808040301017,0x1c10ea098341209,0x3c0e0f0381c2608,0x1c1a070b81c2e07,0x20280803825c814,0x30100c040302814,0x340e07048201808,0x241a09068241a09,0x201e13098201e13,0x5c26130405c2613,0x3c1e0f0783c3208,0x1c12120481c120f,0x240e0d038242409,0x240e070681c1a07,0x25100d038242607,0x2241a070483c1a07,0x240e070b8340e09,0x241a090601c1207,0x2201206048241209,0x341809448241609,0x1c120903834180d,0x1c16060381c0c0d,0x340e09038341607,0x301a0c068302807,0x342a0906834180d,0x18120d048341288,0x1c0e88058191088,0x1c0e0c0381c0e07,0x1c1807060480e12,0x183a0c060741807,0x2c141f05818140a,0x300e070381c0e0c,0x303a0c0381c1807,0x2c0c07038183a0c,0x300e070602c0e07,0x501807060541807,0x1c16070604c0e06,0x5c0e0b03831d8eb,0x1c0c0c060301810,0x2c18070301c180f,0x2c181d06018160c,0x181e0e030303a0c,0x200e0863af41e0b,0x201a080402010cb,0x20100f040181088,0x4810130404c10ed,0x2010060405c1017,0x1c0c0d4401c1a06,0x200e08770180c0f,0x1c2e070b81c0c13,0x182608068225a0d,0x202608038181e07,0x341006040182613,0x4c1014068181a0f,0x342e0d0a8342808,0x3c1e060381c0c17,0x181e0f07819de17,0x6410170304c1017,0x1c0e0c0781c0e0c,0x1c18070381c180f,0x1c1807038300e07,0x18280c038302a0c,0x301e0b038302607,0x1c0e070383c1607,0x481807038300e07,0x181e0f03048180c,0x1c0e0c05848240b,0x1c0c07060300e0c,0x3016070382c0c07,0x1c180f060301807,0x2c180f038180e06,0x2c180f06018160c,0x181e0f03032700c,0x2424090a8241e0b,0x1c281504ce41215,0x300e099d0540e09,0x54181304cec2615,0x500c150a825e807,0x3d51215070681214,0x2820170a8382a09,0x2418cc0485012c8,0x18120904824120a,0x241409070241409,0x24121d0603c280c,0x501c06078500c1d,0x301809048301c1f,0x38181f060181806,0x3c281d0a8242806,0x3c1c0604874121d,0x401e0e07819ec89,0x2010100401c1011,0x7c1089040341008,0x203e08058201e08,0x202608098202008,0x1c1a0b040201612,0x2c0e0f0387c1a89,0x1c10110582c3e07,0x34100d0382c2608,0x1c1608058201608,0x6410190401c1617,0x7c1a1f0683c1a19,0x2026080a034160d,0x7c1e1f058541a14,0x2026080782c1e0b,0x300e070583c1613,0x5c0e070605c0e07,0x1c0e0c0381c0e0c,0x300e0c0381c1807,0x1c18140601c1815,0x2c1e06038302e06,0x1c0e070381c2607,0x30240c0381c1807,0x2c0c120e018380c,0x300e070602c3e1f,0x1c0e06038301807,0x30180b0381c1606,0x300c0c03030180c,0x1832070581c1607,0x303e0c05831e00c,0x402e0b033dc3e06,0x7020100e1203811,0x3838880e040380f,0x401c0e080403810,0x38200e0807c201f,0x481c160f8483e10,0x22090112403c9011,0x382211240441c48,0x38221f0887c200e,0x603e070f8441c10,0x381e8807b980e0e,0x401c170703c2e0f,0x381e0e7b87c1e1f,0x4c1c070f84c3e07,0x39120e44225100e,0x2201d3f0fa203e10,0x38281f0a87c280e,0x381e0e0b83c1c15,0x382e17070402e10,0x40221064af81e0f,0x2222e100783d9ecd,0x35dac106983c2088,0x3db2107c841f00f,0x3c228844484220f,0x45f40f70b8022dc,0x3c1e8807b9c22fb,0x3df93e0783dde0f,0x3d11374403c1efd,0x402088a2a2288f6,0x3c0c120503c0c10,0x180e4807818200a,0x4c0c07030449007,0x742806038182606,0x3c0c140e8540c15,0x4414b60803c1c0f,0x28380608070141c,0x3c0c1d050703a06,0x283e0e03040140a,0x1203a06079200c0e,0x441e48078183a88,0x3c0c0e0f87c1c06,0x180c0f030183a06,0x740c0e0307c0c0f,0x743e1d078183a88,0x3c1c0f0703c0c0e,0x402e100b8402e17,0x5c2e0f0785c2017,0x416c10082242e88,0x3c2010080402011,0x3c208844040200f,0x441e0f0883c2010,0x44220f08a211011,0x3c1e0f4403dd00f,0x1e884403c1e0f]) n96_cfg n96_l8 n96_len8 rfl (by decide +kernel)
def n96_d9 : List (List Nat) := (n96_d9_0 ++ n96_d9_1)
theorem n96_l9 : LevelN true n96_T 9 n96_d9 := (LevelN_append n96_l9_0 n96_l9_1)
def n96_x9 := toC16 n96_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len9 : 24 = n96_d9.length := by decide +kernel
def n96_d10_0 : List (List Nat) := [[w77,w90,w108,w124,w137,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l10_0 : LevelN true n96_T 10 n96_d10_0 :=
  levelStep_fast (nl := 24) (nx := n96_x9) (hintWords 256 8 [0x10b9b8101110b7b6,0x10bb10ba10d110d2,0x11bd1010101010bc,0x11bf11be11d511d6,0xc2c11011111011c0,0xc810dfc6c5c4dbc3,0xe010c7dedddc10c9,0xcd10cccbca1010e1]) n96_cfg n96_l9 n96_len9 rfl (by decide +kernel)
def n96_d10 : List (List Nat) := n96_d10_0
theorem n96_l10 : LevelN true n96_T 10 n96_d10 := n96_l10_0
def n96_x10 := toC16 n96_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len10 : 1 = n96_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 11 :=
  lowSearch n96_B n96_l10 (by decide +kernel)


def raw : Nat := 17908837151047971647
def wit : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n96_T) (V := 13) (p0 := 0) (p1 := 6) (p2 := 14) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n96_B n96_L h hlt

end PEqualNP.Outside.V_meta_127900__k13

theorem PEqualNP.Outside.V_meta_127900__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837151047971647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837151047971647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127900__k13.upper, PEqualNP.Outside.V_meta_127900__k13.lower⟩
