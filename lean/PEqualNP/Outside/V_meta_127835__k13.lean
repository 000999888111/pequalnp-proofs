import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127835__k13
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


def w0 : Nat := 0xff0000

def w1 : Nat := 0xcccccccc

def w2 : Nat := 0xf0f0f0f0

def w3 : Nat := 0xff00ff00

def w4 : Nat := 0xffff0000

def w5 : Nat := 0xffffff00

def w6 : Nat := 0xffffff88

def w7 : Nat := 0xaaaa0000aaaa

def w8 : Nat := 0xcccc0000cccc

def w9 : Nat := 0xf8f80000f8f8

def w10 : Nat := 0xff000000ff00

def w11 : Nat := 0xff440000ff44

def w12 : Nat := 0xff880000ff88

def w13 : Nat := 0xffcc0000ffcc

def w14 : Nat := 0xffff0000cccc

def w15 : Nat := 0xffff0000ff00

def w16 : Nat := 0xffff0000ff88

def w17 : Nat := 0x77000000770000

def w18 : Nat := 0xaa00aa00aa00aa

def w19 : Nat := 0xaaccee00aaccee

def w20 : Nat := 0xcc00cc00cc00cc

def w21 : Nat := 0xccaaee00ccaaee

def w22 : Nat := 0xf000f000f000f0

def w23 : Nat := 0xf800f800f800f8

def w24 : Nat := 0xff000000ff0000

def w25 : Nat := 0xff008800ff0088

def w26 : Nat := 0xff00aa00ff00aa

def w27 : Nat := 0xff00ff00ff0000

def w28 : Nat := 0x202020202020202

def w29 : Nat := 0x300030003000300

def w30 : Nat := 0x808080808080808

def w31 : Nat := 0x8aa08aa08aa08aa

def w32 : Nat := 0xa0a0a0a0a0a0a0a

def w33 : Nat := 0xb000b000b000b00

def w34 : Nat := 0xb0a0b0a0b0a0b0a

def w35 : Nat := 0xc000c000c000c00

def w36 : Nat := 0xc0c0c0c0c0c0c0c

def w37 : Nat := 0xe0e0e0e0e0e0e0e

def w38 : Nat := 0xf000f000f000f00

def w39 : Nat := 0xf0a0f0a0f0a0f0a

def w40 : Nat := 0x1010101010101010

def w41 : Nat := 0x2020202020202020

def w42 : Nat := 0x2222222222222222

def w43 : Nat := 0x2222aaaa2222aaaa

def w44 : Nat := 0x222a222a222a222a

def w45 : Nat := 0x2828282828282828

def w46 : Nat := 0x2a002a002a002a00

def w47 : Nat := 0x2a2a2a2a2a2a2a2a

def w48 : Nat := 0x3030303030303030

def w49 : Nat := 0x30f030f030f030f0

def w50 : Nat := 0x3232323232323232

def w51 : Nat := 0x3300330033003300

def w52 : Nat := 0x3322ffaa3322ffaa

def w53 : Nat := 0x3333000033330000

def w54 : Nat := 0x3333cccc3333cccc

def w55 : Nat := 0x3377000033770000

def w56 : Nat := 0x3377330033773300

def w57 : Nat := 0x3377337733770000

def w58 : Nat := 0x33ff000033ff0000

def w59 : Nat := 0x33ff338833ff3388

def w60 : Nat := 0x33ff33ff33ff0000

def w61 : Nat := 0x3434343434343434

def w62 : Nat := 0x3a3a3a3a3a3a3a3a

def w63 : Nat := 0x3c003c003c003c00

def w64 : Nat := 0x3c3c3c3c3c3c3c3c

def w65 : Nat := 0x3e3e3e3e3e3e3e3e

def w66 : Nat := 0x40cc40cc40cc40cc

def w67 : Nat := 0x4444444444444444

def w68 : Nat := 0x44ff444444ff4444

def w69 : Nat := 0x4500450045004500

def w70 : Nat := 0x4c4c4c4c4c4c4c4c

def w71 : Nat := 0x5050505050505050

def w72 : Nat := 0x5454545454545454

def w73 : Nat := 0x5500554455005544

def w74 : Nat := 0x5544550055445500

def w75 : Nat := 0x5555000055550000

def w76 : Nat := 0x55dd00cc55dd00cc

def w77 : Nat := 0x5656565656565656

def w78 : Nat := 0x5a5a5a5a5a5a5a5a

def w79 : Nat := 0x5c5c5c5c5c5c5c5c

def w80 : Nat := 0x6666666666666666

def w81 : Nat := 0x6e6e6e6e6e6e6e6e

def w82 : Nat := 0x7070707070707070

def w83 : Nat := 0x74f474f474f474f4

def w84 : Nat := 0x7777770077777700

def w85 : Nat := 0x8080808080808080

def w86 : Nat := 0x8282828282828282

def w87 : Nat := 0x8888888888888888

def w88 : Nat := 0x8888cccc8888cccc

def w89 : Nat := 0x8888ffff8888ff88

def w90 : Nat := 0x88ff888888ff8888

def w91 : Nat := 0x8a008a008a008a00

def w92 : Nat := 0x8a8a8a8a8a8a8a8a

def w93 : Nat := 0x8b008b008b008b00

def w94 : Nat := 0x8c008c008c008c00

def w95 : Nat := 0x8c8c8c8c8c8c8c8c

def w96 : Nat := 0xa0a0a0a0a0a0a0a0

def w97 : Nat := 0xa2a2a2a2a2a2a2a2

def w98 : Nat := 0xa8a8a8a8a8a8a8a8

def w99 : Nat := 0xaa00aa00aa00aa00

def w100 : Nat := 0xaa00aa88aa00aa88

def w101 : Nat := 0xaa00aaaaaa00aaaa

def w102 : Nat := 0xaa22aa22aa22aa22

def w103 : Nat := 0xaa88aa00aa88aa00

def w104 : Nat := 0xaa88aa88aa88aa88

def w105 : Nat := 0xaaa0aaa0aaa0aaa0

def w106 : Nat := 0xaaaa0000aaaa0000

def w107 : Nat := 0xaaaa2222aaaa2222

def w108 : Nat := 0xaaaaaa00aaaaaa00

def w109 : Nat := 0xaaaaaaaaaaaaaaaa

def w110 : Nat := 0xaaee00ccaaee00cc

def w111 : Nat := 0xab00ab00ab00ab00

def w112 : Nat := 0xaeaeaeaeaeaeaeae

def w113 : Nat := 0xaf00af00af00af00

def w114 : Nat := 0xb000b000b000b000

def w115 : Nat := 0xb0b0b0b0b0b0b0b0

def w116 : Nat := 0xbabababababababa

def w117 : Nat := 0xbb00bb00bb00bb00

def w118 : Nat := 0xbbbbbb00bbbbbb00

def w119 : Nat := 0xc0c0c0c0c0c0c0c0

def w120 : Nat := 0xc0ccc0ccc0ccc0cc

def w121 : Nat := 0xc2c2c2c2c2c2c2c2

def w122 : Nat := 0xc300c300c300c300

def w123 : Nat := 0xc4c4c4c4c4c4c4c4

def w124 : Nat := 0xc500c500c500c500

def w125 : Nat := 0xc6c6c6c6c6c6c6c6

def w126 : Nat := 0xcc00cc00cc00cc00

def w127 : Nat := 0xcc00cc00cc00cccc

def w128 : Nat := 0xcc00cc44cc00cc44

def w129 : Nat := 0xcc00cc88cc00cc88

def w130 : Nat := 0xcc00cccccc00cccc

def w131 : Nat := 0xcc44cc00cc44cc00

def w132 : Nat := 0xcc44cc44cc44cc44

def w133 : Nat := 0xcc77cc00cc77cc00

def w134 : Nat := 0xcc88cc00cc88cc00

def w135 : Nat := 0xcc88cc88cc88cc88

def w136 : Nat := 0xcc88cc88ffffcc88

def w137 : Nat := 0xccc0ccc0ccc0ccc0

def w138 : Nat := 0xcccc0000cccc0000

def w139 : Nat := 0xcccccc00cccccc00

def w140 : Nat := 0xcccccccccccc0000

def w141 : Nat := 0xcccccccccccccccc

def w142 : Nat := 0xccee00aaccee00aa

def w143 : Nat := 0xcceecceecceeccee

def w144 : Nat := 0xccff0000ccff0000

def w145 : Nat := 0xccffcc88ccffcc88

def w146 : Nat := 0xcececececececece

def w147 : Nat := 0xcf00cf00cf00cf00

def w148 : Nat := 0xd4d4d4d4d4d4d4d4

def w149 : Nat := 0xd500d500d500d500

def w150 : Nat := 0xd700d700d700d700

def w151 : Nat := 0xdcdcdcdcdcdcdcdc

def w152 : Nat := 0xdf00df00df00df00

def w153 : Nat := 0xe0e0e0e0e0e0e0e0

def w154 : Nat := 0xeaeaeaeaeaeaeaea

def w155 : Nat := 0xecececececececec

def w156 : Nat := 0xee00ee00ee00ee00

def w157 : Nat := 0xeeeeeeeeeeeeeeee

def w158 : Nat := 0xefaaefaaefaaefaa

def w159 : Nat := 0xefccefccefccefcc

def w160 : Nat := 0xf0f0f0f0f0f0f0f0

def w161 : Nat := 0xf0fcf0fcf0fcf0fc

def w162 : Nat := 0xf2f2f2f2f2f2f2f2

def w163 : Nat := 0xf300f300f300f300

def w164 : Nat := 0xf3f0f3f0f3f0f3f0

def w165 : Nat := 0xf4f4f4f4f4f4f4f4

def w166 : Nat := 0xf700f700f700f700

def w167 : Nat := 0xf800f8f8f800f8f8

def w168 : Nat := 0xf8f80000f8f80000

def w169 : Nat := 0xf8f8f800f8f8f800

def w170 : Nat := 0xf8f8f8f8f8f8f8f8

def w171 : Nat := 0xf8faf8faf8faf8fa

def w172 : Nat := 0xfafafafafafafafa

def w173 : Nat := 0xfc00fc00fc00fc00

def w174 : Nat := 0xfca8fca8fca8fca8

def w175 : Nat := 0xfcf0fcf0fcf0fcf0

def w176 : Nat := 0xfcfcfcfcfcfcfcfc

def w177 : Nat := 0xfefefefefefefefe

def w178 : Nat := 0xff000000ff000000

def w179 : Nat := 0xff00ff00ff000000

def w180 : Nat := 0xff00ff00ff00ff00

def w181 : Nat := 0xff00ff00ffffff00

def w182 : Nat := 0xff00ffaaff00ffaa

def w183 : Nat := 0xff00ffccff00ffcc

def w184 : Nat := 0xff00fff8ff00fff8

def w185 : Nat := 0xff22ff22ff22ff22

def w186 : Nat := 0xff22ffaaff22ffaa

def w187 : Nat := 0xff33aa22ff33aa22

def w188 : Nat := 0xff3cff3cff3cff3c

def w189 : Nat := 0xff440000ff440000

def w190 : Nat := 0xff44ff44ff44ff44

def w191 : Nat := 0xff54ff54ff54ff54

def w192 : Nat := 0xff550000ff550000

def w193 : Nat := 0xff55ff00ff55ff00

def w194 : Nat := 0xff77ff00ff77ff00

def w195 : Nat := 0xff880000ff880000

def w196 : Nat := 0xff88ff88ff88ff88

def w197 : Nat := 0xffaa3322ffaa3322

def w198 : Nat := 0xffaaff00ffaaff00

def w199 : Nat := 0xffaaff22ffaaff22

def w200 : Nat := 0xffaaffaaffaaffaa

def w201 : Nat := 0xffcc0000ffcc0000

def w202 : Nat := 0xffccff00ffccff00

def w203 : Nat := 0xffccffccffccff00

def w204 : Nat := 0xffccffccffccffcc

def w205 : Nat := 0xfff0fff0fff0fff0

def w206 : Nat := 0xfff8ff00fff8ff00

def w207 : Nat := 0xffff000000ff0000

def w208 : Nat := 0xffff0000cccc0000

def w209 : Nat := 0xffff0000ff000000

def w210 : Nat := 0xffff0000ff880000

def w211 : Nat := 0xffff0000ffff0000

def w212 : Nat := 0xffff0000ffffff00

def w213 : Nat := 0xffff00aaffff00aa

def w214 : Nat := 0xffff00fff0f000f0

def w215 : Nat := 0xffff3300ffff3300

def w216 : Nat := 0xffffaaaaffffaaaa

def w217 : Nat := 0xffffcc00ffffcc00

def w218 : Nat := 0xffffcc88ffffcc88

def w219 : Nat := 0xffffccccffffcccc

def w220 : Nat := 0xffffff00ffffff00

def w221 : Nat := 0xffffff88ffffff88

def w222 : Nat := 0xffffffff00000000

def w223 : Nat := 0xffffffff0000cccc

def w224 : Nat := 0xffffffff0000ff00

def w225 : Nat := 0xffffffff00770000

def w226 : Nat := 0xffffffff00ff0000

def w227 : Nat := 0xffffffffcc00cc00

def w228 : Nat := 0xffffffffcc88cc88

def w229 : Nat := 0xffffffffcccc0000

def w230 : Nat := 0xffffffffcccccccc

def w231 : Nat := 0xfffffffff0f0f0f0

def w232 : Nat := 0xffffffffff000000

def w233 : Nat := 0xffffffffff00ff00

def w234 : Nat := 0xffffffffff88ff88

def w235 : Nat := 0xffffffffffff0000

def w236 : Nat := 0xffffffffffffff00

def n7_T : Nat := 0xaee0aee0aee0aee
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n7_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d3_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n11_T : Nat := 0x9a9a9a9a9a9a9a9a
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16,0x80]
def n11_QM : List Nat := [1,4,32,64]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d1_0 : List (List Nat) := [[w48,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1_0 : LevelN true n11_T 1 n11_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_d1 : List (List Nat) := n11_d1_0
theorem n11_l1 : LevelN true n11_T 1 n11_d1 := n11_l1_0
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2_0 : List (List Nat) := [[w109,w119,w160],[w109,w141,w176],[w48,w109,w141],[w48,w109,w160],[w48,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 64 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 5 = n11_d2.length := by decide +kernel
def n11_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 5) (nx := n11_x2) (hintWords 8 21 [0x4688]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x1a1a1a1a1a1a1a1a
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,16]
def n12_QM : List Nat := [1,4,32,64,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 31 3 5 32 0x421 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w109,w115],[w154,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w109,w157,w160],[w67,w109,w160],[w109,w119,w160],[w48,w109,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 64 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 4 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 4) (nx := n12_x2) (hintWords 4 32 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0xbcbcbcbcbcbcbcbc
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,16,32,0x80]
def n13_QM : List Nat := [1,2,64]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 7 5 3 8 0x1249 0x7fff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d1_0 : List (List Nat) := [[w70,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1_0 : LevelN true n13_T 1 n13_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_d1 : List (List Nat) := n13_d1_0
theorem n13_l1 : LevelN true n13_T 1 n13_d1 := n13_l1_0
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 1 = n13_d1.length := by decide +kernel
def n13_d2_0 : List (List Nat) := [[w87,w141,w160],[w67,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 1) (nx := n13_x1) (hintWords 2 64 [1]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 32 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x19aa19aa19aa19aa
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n14_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n14_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w109,w117,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
def n14_d4_0 : List (List Nat) := [[w87,w109,w141,w160,w180],[w109,w141,w157,w160,w180],[w42,w109,w141,w160,w180],[w67,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 1) (nx := n14_x3) (hintWords 8 21 [0xb99040281]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 16 [0x1033330000109876,0x303333330000]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0xacacacacacacacac
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,0x80]
def n15_QM : List Nat := [1,2,16,64]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d2_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)

def n16_T : Nat := 0x2e2e2e2e2e2e2e2e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,32]
def n16_QM : List Nat := [1,16,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 1 = n16_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 3 :=
  lowSearch n16_B n16_l2 (by decide +kernel)

def n17_T : Nat := 0x1ada1ada1ada1ada
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n17_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n17_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n17_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n12_B n12_L (by decide +kernel)
def n17_Z : List SliceD := [(0xcccc,3,[0,2,3],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[(0,0,1)]),(3,[(3,0,1)]),(3,[]),(3,[(0,1,2),(1,0,3)]),(2,[(0,0,2),(2,1,3)]),(2,[]),(2,[(0,0,2)]),(3,[(0,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x1000]
def n17_QM : List Nat := [1,4,32,0x100,0x400,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w141,w154,w160,w180],[w47,w141,w160,w180],[w119,w154,w160,w180],[w47,w119,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xd75]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 4 = n17_d3.length := by decide +kernel
def n17_d4_0 : List (List Nat) := [[w87,w109,w141,w160,w180],[w67,w109,w141,w160,w180],[w96,w109,w141,w160,w180],[w71,w109,w141,w160,w180],[w109,w119,w141,w160,w180],[w109,w119,w160,w180],[w48,w109,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 4) (nx := n17_x3) (hintWords 16 16 [0x9811dc98147ba32,0x11010]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 7 = n17_d4.length := by decide +kernel
def n17_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 :=
  levelStep_fast (nl := 7) (nx := n17_x4) (hintWords 32 12 [0x210846800c5842a,0x908139201005ee,0x4200e4]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0xabccabccabccabcc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n18_B n15_B n15_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)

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
def n19_d1_0 : List (List Nat) := [[w157,w160]]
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
def n19_d2_0 : List (List Nat) := [[w109,w157,w160],[w157,w160],[w42,w141,w160]]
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
def n19_d3_0 : List (List Nat) := [[w109,w141,w160]]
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

def n21_T : Nat := 0x2ee02ee02ee02ee
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n21_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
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

def n22_T : Nat := 0xabdcabdcabdcabdc
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n22_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n22_B n12_B n12_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[2,3,4,6,7,8,9,11,13,15],[0,1,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,16,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,32,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff8005540055]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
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

def n23_T : Nat := 0x256025602560256
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n23_B n12_B n12_L (by decide +kernel)
def n23_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,16,64,0x200]
def n23_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x256ee560256ee56
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x55555555,4,[1,2,4,3],false) :=
  mkSlice (w := 0) n24_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n24_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xc0c0c0c,3,[4,0,3],true) :=
  mkSlice (w := 2) n24_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xf0f0f0f,6,[0,3,1,4],false) :=
  mkSlice (w := 0) n24_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s4 : SliceProp true n24_R n24_T (0xf0f0f0f0,5,[4,0,1,3],true) :=
  mkSlice (w := 4) n24_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s5 : SliceProp true n24_R n24_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n24_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s6 : SliceProp true n24_R n24_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n24_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s7 : SliceProp true n24_R n24_T (0xffff,6,[3,1,2,0],false) :=
  mkSlice (w := 0) n24_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s8 : SliceProp true n24_R n24_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0x55555555,4,[1,2,4,3],false),(0x33333333,6,[0,3,4,2],false),(0xc0c0c0c,3,[4,0,3],true),(0xf0f0f0f,6,[0,3,1,4],false),(0xf0f0f0f0,5,[4,0,1,3],true),(0xff,4,[1,2,0],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,6,[3,1,2,0],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
  · exact n24_s4
  · exact n24_s5
  · exact n24_s6
  · exact n24_s7
  · exact n24_s8
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(0,[]),(4,[]),(5,[]),(8,[]),(1,[]),(3,[]),(1,[(1,0,1)]),(3,[(1,0,1)]),(8,[(1,0,3)]),(1,[(2,1,2),(1,0,1)]),(8,[(3,0,3)]),(3,[(2,1,3),(1,0,1)]),(1,[(2,0,1)]),(3,[(2,0,1)]),(7,[]),(1,[(2,1,2)]),(3,[(2,1,3)]),(4,[(3,0,3)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,4,6,9,10,11,13,14,15,17,18,20,22,25],[0,3,5,7,8,12,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,16,64,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n24_QM : List Nat := [1,8,32,0x80,0x100,0x1000,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 20 20 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d5_0 : List (List Nat) := [[w10,w109,w141,w160,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xdb1cbb1aaa]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
def n24_d6_0 : List (List Nat) := [[w109,w141,w160,w180,w200,w211],[w18,w109,w141,w160,w180,w211],[w10,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 :=
  levelStep_fast (nl := 1) (nx := n24_x5) (hintWords 32 12 [0x99280902208908,0x504211086108001,0x108412942121034,0x288411004311840,0x70442109c420845,0x294a5294a52842f,0x8c631214a5294a5,0x9c8840d02494e72,0x984242042494a71]) n24_cfg n24_l5 n24_len5 rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
def n24_x6 := toC16 n24_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len6 : 3 = n24_d6.length := by decide +kernel
def n24_d7_0 : List (List Nat) := [[w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l7_0 : LevelN true n24_T 7 n24_d7_0 :=
  levelStep_fast (nl := 3) (nx := n24_x6) (hintWords 32 12 [0x2568438c67318c6,0x310e719867214a4,0x290671908529086,0x258a581065]) n24_cfg n24_l6 n24_len6 rfl (by decide +kernel)
def n24_d7 : List (List Nat) := n24_d7_0
theorem n24_l7 : LevelN true n24_T 7 n24_d7 := n24_l7_0
def n24_x7 := toC16 n24_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len7 : 1 = n24_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 8 :=
  lowSearch n24_B n24_l7 (by decide +kernel)

def n25_T : Nat := 0x8e8e8e8e8e8e8e8e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,0x80]
def n25_QM : List Nat := [1,16,32,64]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0xaae0aae0aae0aae
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0xcccc,4,[2,3,0],true)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,7,9,11],[0,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,0x80,0x200,0x800]
def n26_QM : List Nat := [1,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x8282828282828282
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,0x80]
def n27_QM : List Nat := [1,4,8,16,32,64]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 63 2 6 64 65 0xfff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d1_0 : List (List Nat) := [[w32,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1_0 : LevelN true n27_T 1 n27_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_d1 : List (List Nat) := n27_d1_0
theorem n27_l1 : LevelN true n27_T 1 n27_d1 := n27_l1_0
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 1 = n27_d1.length := by decide +kernel
def n27_d2_0 : List (List Nat) := [[w87,w109,w160],[w32,w109,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 1) (nx := n27_x1) (hintWords 2 64 [0]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 2 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 2) (nx := n27_x2) (hintWords 4 32 [0x6c]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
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

def n28_T : Nat := 0x9990999099909990
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n28_B n27_B n27_L (by decide +kernel)
def n28_Z : List SliceD := [(0xf0f,4,[3,0,1],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [16,0x80,0x100,0x800,0x1000,0x8000]
def n28_QM : List Nat := [1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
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

def n29_T : Nat := 0x9e9e9e9e9e9e9e9e
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[0]],[1,2,3,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16,0x80]
def n29_QM : List Nat := [1,32,64]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 7 5 3 8 0x1249 0x7fff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w82,w157],[w48,w112],[w81,w160],[w80,w170],[w61,w109],[w64,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 6 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w109,w141,w160],[w109,w141,w170],[w82,w109,w141],[w87,w157,w160],[w109,w146,w160],[w97,w141,w160],[w32,w71,w141],[w42,w82,w141],[w85,w157,w160],[w87,w157,w170],[w82,w87,w157],[w82,w157,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 6) (nx := n29_x1) (hintWords 8 21 [0x610fc0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2_1 : List (List Nat) := [[w82,w109,w157],[w82,w157],[w80,w109,w160],[w80,w87,w160],[w80,w157,w160],[w92,w157,w160],[w48,w71,w157],[w37,w48,w109],[w96,w141,w162],[w28,w71,w141],[w42,w70,w160],[w96,w146,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_1 : LevelN true n29_T 2 n29_d2_1 :=
  levelStep_fast (nl := 6) (nx := n29_x1) (hintWords 16 16 [0x727aa117003]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2_2 : List (List Nat) := [[w64,w109,w141],[w64,w109,w160],[w109,w146,w172],[w98,w141,w172],[w32,w71,w146],[w48,w109,w112],[w48,w112,w141],[w48,w112,w160],[w48,w112],[w32,w71,w123],[w32,w78,w141],[w48,w64,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_2 : LevelN true n29_T 2 n29_d2_2 :=
  levelStep_fast (nl := 6) (nx := n29_x1) (hintWords 16 16 [0xb7ba7]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2_3 : List (List Nat) := [[w48,w95,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_3 : LevelN true n29_T 2 n29_d2_3 :=
  levelStep_fast (nl := 6) (nx := n29_x1) (hintWords 2 64 [1]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := ((n29_d2_0 ++ n29_d2_1) ++ (n29_d2_2 ++ n29_d2_3))
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := (LevelN_append (LevelN_append n29_l2_0 n29_l2_1) (LevelN_append n29_l2_2 n29_l2_3))
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 37 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w87,w109,w141,w160],[w109,w141,w157,w160],[w42,w109,w141,w160],[w96,w109,w141,w160],[w109,w141,w160,w172],[w32,w109,w141,w160],[w48,w109,w141,w160],[w42,w87,w141,w160],[w85,w109,w141,w160],[w87,w109,w141,w170],[w109,w141,w160,w170],[w109,w141,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 37) (nx := n29_x2) (hintWords 64 10 [0xc0ac6a840c3081,0x9088087]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_1 : List (List Nat) := [[w30,w109,w141,w160],[w82,w87,w109,w141],[w82,w109,w141,w160],[w82,w109,w141],[w87,w109,w157,w160],[w87,w157,w160],[w42,w109,w157,w160],[w96,w141,w157,w160],[w48,w109,w157,w160],[w109,w141,w153,w160],[w109,w141,w160,w177],[w37,w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_1 : LevelN true n29_T 3 n29_d3_1 :=
  levelStep_fast (nl := 37) (nx := n29_x2) (hintWords 64 10 [0xc4c2cab07041a85,0x2892103cc3ac1cd,0xa5348444800334b,0x13e04]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_2 : List (List Nat) := [[w40,w109,w141,w160],[w41,w109,w141,w160],[w109,w141,w160,w162],[w28,w109,w141,w160],[w109,w115,w141,w160],[w42,w67,w109,w160],[w42,w96,w141,w160],[w42,w71,w141,w160],[w32,w96,w141,w160],[w109,w141,w154,w160],[w47,w109,w141,w160],[w48,w109,w119,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_2 : LevelN true n29_T 3 n29_d3_2 :=
  levelStep_fast (nl := 37) (nx := n29_x2) (hintWords 64 10 [0x1559414e544154,0xac0eea197]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_3 : List (List Nat) := [[w96,w109,w141,w172],[w96,w141,w160,w172],[w32,w109,w141,w172],[w48,w109,w160,w176],[w109,w141,w172,w176],[w48,w109,w141,w172],[w98,w109,w141,w160],[w50,w109,w141,w160],[w32,w109,w146,w160],[w109,w112,w141,w160],[w109,w146,w160],[w32,w109,w123,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_3 : LevelN true n29_T 3 n29_d3_3 :=
  levelStep_fast (nl := 37) (nx := n29_x2) (hintWords 128 9 [0x4036ac0060069f3d,0x1d38695173605d01,0x84245890cd17]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_4 : List (List Nat) := [[w97,w109,w141,w160],[w97,w141,w160],[w32,w71,w109,w141],[w32,w71,w141,w160],[w32,w71,w141],[w109,w116,w141,w160],[w92,w109,w141,w160],[w48,w71,w109,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_4 : LevelN true n29_T 3 n29_d3_4 :=
  levelStep_fast (nl := 37) (nx := n29_x2) (hintWords 128 9 [0x45847242288fa1bd,0x24920a4910411095,18]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := ((n29_d3_0 ++ n29_d3_1) ++ (n29_d3_2 ++ (n29_d3_3 ++ n29_d3_4)))
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := (LevelN_append (LevelN_append n29_l3_0 n29_l3_1) (LevelN_append n29_l3_2 (LevelN_append n29_l3_3 n29_l3_4)))
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 56 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w87,w109,w141,w160],[w109,w141,w157,w160],[w42,w109,w141,w160],[w96,w109,w141,w160],[w109,w141,w160,w172],[w32,w109,w141,w160],[w48,w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 56) (nx := n29_x3) (hintWords 128 9 [0xc162848874fc107,0x107e1c8c8203c70d,0x2984e53a94488c8,0xe60b962a52592,0x1d241ea1b3464092,0x5a3364405407cf55,0x24b6812a43c4df5b,0x16c4a545f7d7d325,0x6558301a04c155d3,0x264011369d0bcdae,0x3c4ed8c3532d19b2,0x6a4e8dba9ae51da3,0x366b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 7 = n29_d4.length := by decide +kernel
def n29_d5_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 7) (nx := n29_x4) (hintWords 16 16 [0x6cbad5439210]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n30_T : Nat := 0x29aa29aa29aa29aa
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n30_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n30_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xff00,6,[1,2,0],true) :=
  mkSlice (w := 8) n30_B n29_B n29_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,6,[1,2,0],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(1,[]),(3,[]),(2,[]),(3,[(3,0,2)]),(3,[(3,1,2)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1),(2,2,3)]),(3,[(0,1,2),(1,0,3)]),(3,[(0,0,2)]),(3,[(1,0,1),(3,0,2)]),(1,[(3,1,2)]),(3,[(1,0,1),(0,0,2)]),(3,[(0,0,2),(1,0,1)]),(3,[(3,0,2),(1,1,3)]),(3,[(1,1,2)]),(3,[(1,0,2)]),(3,[(3,1,2),(1,0,3)]),(3,[(1,0,2),(3,1,3)]),(3,[(1,0,1),(3,1,2)]),(3,[(3,1,2),(1,0,1)]),(3,[(3,0,1),(3,1,2)]),(3,[(3,1,2),(3,0,1)]),(3,[(2,1,2),(1,0,3)]),(3,[(2,0,2),(1,1,3)]),(3,[(2,1,2),(2,0,3)]),(3,[(2,0,2)]),(2,[(0,1,2)]),(1,[(1,1,2)]),(2,[(1,1,2)]),(3,[(2,1,2)]),(3,[(0,0,1),(2,2,3)]),(3,[(0,0,1)]),(3,[(0,0,1),(1,0,1)]),(3,[(1,0,1),(0,0,1)]),(3,[(3,0,1),(2,2,3)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(2,[(3,1,2)]),(3,[(2,0,1),(0,2,3)]),(3,[(3,0,1),(2,0,1)]),(1,[(0,1,2)]),(3,[(1,0,1),(2,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[1]],[1,3,5,7,8,11,13],[0,2,4,6,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x2000]
def n30_QM : List Nat := [1,4,16,64,0x200,0x400,0x1000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 48 48 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d2_0 : List (List Nat) := [[w29,w109,w124],[w29,w31,w42],[w109,w150,w176],[w29,w109,w149],[w47,w176,w191],[w47,w174,w180],[w18,w29,w47],[w109,w122,w177],[w64,w109,w111],[w72,w109,w122],[w109,w122,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x21084210]) n30_cfg (LevelN_nil true n30_T 1) rfl rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 11 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w93,w109,w160,w176],[w37,w109,w141,w147],[w109,w141,w152,w162],[w109,w125,w160,w180],[w109,w146,w162,w180],[w109,w141,w147,w162],[w109,w124,w141,w147],[w32,w141,w147,w158],[w31,w42,w160,w163],[w29,w32,w109,w147],[w33,w109,w114,w141],[w45,w109,w176,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 11) (nx := n30_x2) (hintWords 64 10 [0xcbcc31170410]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3_1 : List (List Nat) := [[w109,w148,w176,w180],[w46,w109,w176,w180],[w109,w149,w176,w180],[w47,w98,w176,w180],[w47,w72,w176,w180],[w47,w176,w180,w200],[w18,w47,w176,w180],[w47,w109,w173,w180],[w29,w47,w109,w180],[w64,w109,w177,w180],[w65,w109,w176,w180],[w109,w121,w176,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_1 : LevelN true n30_T 3 n30_d3_1 :=
  levelStep_fast (nl := 11) (nx := n30_x2) (hintWords 64 10 [0x37db3d85d74cc5]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3_2 : List (List Nat) := [[w109,w111,w119,w176],[w64,w72,w109,w180],[w86,w109,w176,w180],[w63,w109,w176,w180],[w64,w109,w176,w188],[w64,w109,w122,w176],[w109,w122,w176,w180],[w109,w122,w176],[w64,w109,w173,w180],[w29,w64,w109,w180],[w77,w141,w160,w180],[w29,w91,w109,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_2 : LevelN true n30_T 3 n30_d3_2 :=
  levelStep_fast (nl := 11) (nx := n30_x2) (hintWords 64 10 [0x43a410405e39178,0x1043a410e77]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3_3 : List (List Nat) := [[w34,w109,w141,w163],[w109,w141,w163,w171],[w29,w31,w109,w141],[w29,w109,w147,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_3 : LevelN true n30_T 3 n30_d3_3 :=
  levelStep_fast (nl := 11) (nx := n30_x2) (hintWords 64 10 [0x10c50]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := ((n30_d3_0 ++ n30_d3_1) ++ (n30_d3_2 ++ n30_d3_3))
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := (LevelN_append (LevelN_append n30_l3_0 n30_l3_1) (LevelN_append n30_l3_2 n30_l3_3))
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 40 = n30_d3.length := by decide +kernel
def n30_d4_0 : List (List Nat) := [[w87,w109,w155,w160,w180],[w32,w109,w141,w170,w180],[w87,w96,w109,w176,w180],[w87,w109,w146,w160,w180],[w32,w87,w109,w176,w180],[w79,w109,w141,w176,w180],[w98,w141,w157,w160,w180],[w37,w109,w141,w176,w180],[w92,w141,w157,w160,w180],[w109,w141,w147,w157,w160],[w36,w50,w109,w160,w180],[w32,w97,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 40) (nx := n30_x3) (hintWords 128 9 [0x50f602840a14205,0x259621c804]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_1 : List (List Nat) := [[w32,w109,w141,w160,w166],[w30,w109,w146,w160,w180],[w28,w109,w141,w162,w180],[w32,w109,w146,w176,w180],[w32,w109,w141,w162,w180],[w109,w141,w162,w176,w180],[w36,w109,w146,w160,w180],[w32,w98,w141,w160,w180],[w28,w109,w123,w160,w180],[w28,w98,w141,w160,w180],[w32,w109,w123,w176,w180],[w32,w42,w109,w176,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_1 : LevelN true n30_T 4 n30_d4_1 :=
  levelStep_fast (nl := 40) (nx := n30_x3) (hintWords 128 9 [0x46814234b4cc2da,0x408142330974205]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_2 : List (List Nat) := [[w32,w98,w141,w176,w180],[w32,w72,w141,w176,w180],[w32,w109,w141,w160,w163],[w32,w62,w109,w141,w180],[w32,w109,w141,w147],[w94,w109,w113,w141,w160],[w94,w109,w113,w160],[w109,w113,w141,w159,w160],[w33,w109,w117,w141,w160],[w33,w109,w117,w141],[w66,w109,w113,w141,w160],[w47,w109,w176,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_2 : LevelN true n30_T 4 n30_d4_2 :=
  levelStep_fast (nl := 40) (nx := n30_x3) (hintWords 128 9 [0x376c6c8100e1c2dd,0x7110c4e4de0,0x230e0511020790a0,0x10060c18304e9d10,0x5201d1802074810,0x428301fbe7af1d85,0x2243]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_3 : List (List Nat) := [[w98,w109,w119,w176,w180],[w109,w119,w176,w177,w180],[w28,w109,w119,w176,w180],[w72,w109,w119,w176,w180],[w64,w109,w176,w180],[w98,w141,w160,w177,w180],[w28,w72,w141,w160,w180],[w109,w111,w141,w160,w176],[w91,w109,w141,w147,w160],[w109,w141,w147,w158,w160],[w31,w109,w141,w160,w163],[w69,w109,w141,w147,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_3 : LevelN true n30_T 4 n30_d4_3 :=
  levelStep_fast (nl := 40) (nx := n30_x3) (hintWords 128 9 [0x260af23c68afdd85,0x4c96142ca7726048,0x52a5468498b3e74d,0x7f841ba8a668848,0x1aacb1c2baa154aa,16]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_4 : List (List Nat) := [[w29,w109,w141,w147,w160],[w29,w109,w141,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_4 : LevelN true n30_T 4 n30_d4_4 :=
  levelStep_fast (nl := 40) (nx := n30_x3) (hintWords 128 9 [0x2e5643f90204082d,0x2f2040810adef090]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := ((n30_d4_0 ++ n30_d4_1) ++ (n30_d4_2 ++ (n30_d4_3 ++ n30_d4_4)))
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := (LevelN_append (LevelN_append n30_l4_0 n30_l4_1) (LevelN_append n30_l4_2 (LevelN_append n30_l4_3 n30_l4_4)))
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 50 = n30_d4.length := by decide +kernel
def n30_d5_0 : List (List Nat) := [[w109,w141,w155,w160,w180],[w87,w96,w109,w141,w160,w180],[w32,w87,w109,w141,w160,w180],[w87,w109,w160,w176,w180],[w109,w141,w157,w160,w176,w180],[w36,w109,w141,w160,w172,w180],[w37,w109,w141,w160,w180],[w30,w32,w109,w141,w160,w180],[w32,w109,w141,w146,w160,w180],[w109,w141,w146,w160,w180],[w28,w32,w109,w141,w160,w180],[w28,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 :=
  levelStep_fast (nl := 50) (nx := n30_x4) (hintWords 128 9 [0x70e1c20c082f1b0,0x61a102850834687,0x620e145851a1c686,0x330a303856415807,0x50a14785681d885,0x468c8885ce14385,0x46c489122414284,0x408302076e1c28f,0x50faca1308102ea,0x51858284081023a,0x40810b860c5c204,0x3b185cb972fb1b84,0x3f0bc1e857af04b1,0xc081c207e4cc384,0x508102962d0b9f0,0x408614b162c18316,0xc26f8b701716270,0x3060c1830306]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5_1 : List (List Nat) := [[w32,w109,w123,w141,w160,w180],[w32,w42,w109,w141,w160,w180],[w32,w109,w141,w160,w176,w180],[w32,w109,w141,w176,w180],[w32,w36,w109,w141,w160,w180],[w32,w48,w109,w141,w180],[w109,w141,w151,w160,w180],[w109,w141,w165,w180],[w95,w109,w160,w180],[w109,w113,w141,w160],[w47,w109,w141,w160,w180],[w109,w119,w176,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_1 : LevelN true n30_T 5 n30_d5_1 :=
  levelStep_fast (nl := 50) (nx := n30_x4) (hintWords 256 8 [0x50c460704440516,0x7347074005720705,0x44307040c040505,0x5463f0507070707,0x1818040504040505,0x707490404484734,0x40c040519191919,0x4b4a09193b040542,0x41a1a0505070707,0x4c1b070707190704,0x404040404041b1b,0x707040404040404,0x5071c1c1c1c0707,0x1c071c06061c0705,0x404040404040404,0x505040404040404,0x1d05050505050505,0x4041d1d1d1d1d1d,0x505050505050404,0x40404041e050505,0x707070704040404,0x404040404041e07,0x404040404040404,0x7075283824f4e4d,0x707070707230707,0x407050404050505,0x505240606240704,0x553070524240707,0x505052407240505,0x2657565554055305,0x505580505262626,0x2626262627050505,0x2626]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5_2 : List (List Nat) := [[w98,w109,w141,w160,w176,w180],[w98,w109,w141,w160,w180],[w109,w141,w160,w176,w177,w180],[w28,w109,w141,w160,w176,w180],[w72,w109,w141,w160,w176,w180],[w92,w109,w141,w160,w180],[w109,w141,w147,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_2 : LevelN true n30_T 5 n30_d5_2 :=
  levelStep_fast (nl := 50) (nx := n30_x4) (hintWords 256 8 [0x59487a0405070705,0x40707040c455445,0xb06060b04050504,0xb0b0b0b43687536,0x41730c3769550459,0x7050507565a4504,0x575a04497b5b0a0b,0x405040c16040707,0x6d38280606280504,0x2807282807070707,0x5f905d5c107c3910,0x2a10074c07070707,0x70710109360102a,0x707101007071010,0x72a]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := (n30_d5_0 ++ (n30_d5_1 ++ n30_d5_2))
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := (LevelN_append n30_l5_0 (LevelN_append n30_l5_1 n30_l5_2))
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 31 = n30_d5.length := by decide +kernel
def n30_d6_0 : List (List Nat) := [[w87,w109,w141,w160,w180],[w109,w141,w157,w160,w180],[w32,w109,w141,w160,w180],[w67,w109,w141,w160,w180],[w109,w119,w141,w160,w180],[w109,w141,w160,w176,w180],[w36,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 :=
  levelStep_fast (nl := 31) (nx := n30_x5) (hintWords 128 9 [0x50a142040820285,0x60a142870a142cf,0x50a142041c14285,0xe083823208c4204,0x50a142856614284,0xe1c3870e1c14285,0x408102040a1020e,0x408102040810204,0x5a815a050820204,0x4081c2152a14a95,0x40810a840811b04,0x152a54a952a10206,0x3b74e5c056e1c387,0x6122448408102bc,0x708f42321224309,0x908243840810207,0x913043c07ef8384,0x90e244871224489,0x408142040810209,0x708102048784204,0x408183040810263,0x40810204c87c204,0x408102040810284,0x50a142850a14284,0x53e7cf9f3e7cf85,0x50a102c60a10285,0x254a943870e1c285,0x50a1c2850a142a5,0x70a152850a14305,0x50a142850a142c7,0x54a1c3870e1d285,0x3ea748385bd75a33,0x4c772c24a93203bf,0x470e1428a1428504,0xa0a1c3870e1c285,0xa0e14285142828a,0xa0c2850a142838a,0x40a102850a28506,0x514142850a17605,0x50a142860c14285,0x70b802850a176a9,0x50aa54a9521e035,0x50a142870a14285,0x52a43a9521d485]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 7 = n30_d6.length := by decide +kernel
def n30_d7_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_0 : LevelN true n30_T 7 n30_d7_0 :=
  levelStep_fast (nl := 7) (nx := n30_x6) (hintWords 64 10 [0x186eb2e37cf9c70,0x186186f76d74186,0x186186186186]) n30_cfg n30_l6 n30_len6 rfl (by decide +kernel)
def n30_d7 : List (List Nat) := n30_d7_0
theorem n30_l7 : LevelN true n30_T 7 n30_d7 := n30_l7_0
def n30_x7 := toC16 n30_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len7 : 1 = n30_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 8 :=
  lowSearch n30_B n30_l7 (by decide +kernel)

def n31_T : Nat := 0x9898989898989898
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,16,0x80]
def n31_QM : List Nat := [1,2,4,32,64]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 31 3 5 32 0x421 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w50,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 1 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w109,w141,w172],[w48,w109,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 1) (nx := n31_x1) (hintWords 2 64 [0]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 2 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 2) (nx := n31_x2) (hintWords 4 32 [0x6c]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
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

def n32_T : Nat := 0x2ee62ee62ee62ee6
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n32_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n32_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n32_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s5 : SliceProp true n32_R n32_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n16_B n16_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xcccc,4,[2,3,0],true),(0xf0f,4,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
  · exact n32_s5
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(2,[]),(4,[]),(0,[]),(1,[(3,0,2)]),(1,[(3,1,2)]),(2,[(3,0,1)]),(4,[(0,0,2)]),(0,[(0,0,1)]),(2,[(3,0,2)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[2]],[1,2,5,6,7,9,10,11,13],[0,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,32,64,0x80,0x200,0x400,0x800,0x2000]
def n32_QM : List Nat := [1,8,16,0x100,0x1000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 16 16 127 9 7 128 0x102040810204081 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w20,w109,w123,w160],[w44,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [14]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 2 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w109,w123,w141,w160,w180],[w18,w109,w119,w141,w180],[w18,w36,w109,w141,w180],[w97,w109,w141,w160,w180],[w20,w102,w109,w141,w160],[w20,w109,w141,w160,w161],[w105,w109,w141,w160,w180],[w109,w137,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 2) (nx := n32_x3) (hintWords 32 12 [0x2256864080406,0x3c41]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 8 = n32_d4.length := by decide +kernel
def n32_d5_0 : List (List Nat) := [[w87,w109,w141,w160,w180],[w18,w109,w141,w160,w180],[w109,w119,w141,w180],[w20,w109,w141,w160,w180],[w20,w109,w141,w160],[w109,w141,w160,w180,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 :=
  levelStep_fast (nl := 8) (nx := n32_x4) (hintWords 32 12 [0x208441842301400,0x8820000028000,0x108e71086108b02,0x18c631204494444,0x181315240000063,0x100000000318c60,0x208430844016c45,0x588022080001042,0xa88040504c11042,0x17a62c0000162,0x110232843600000,0x1042108c4100437,1]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 6 = n32_d5.length := by decide +kernel
def n32_d6_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 :=
  levelStep_fast (nl := 6) (nx := n32_x5) (hintWords 32 12 [0x244a41dca328010,0x5260c101ac8243,0x20ea3]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)

def n33_T : Nat := 0x989e989e989e989e
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n33_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n33_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xff,6,[0,1,2],false) :=
  mkSlice (w := 0) n33_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n33_B n31_B n31_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(4,[]),(3,[(1,0,1)]),(1,[]),(3,[(1,0,2)]),(3,[]),(3,[(1,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,4,7,11,12,15],[0,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,0x80,0x800,0x1000,0x8000]
def n33_QM : List Nat := [1,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d6_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xc94138c91068859,0x6c32]) n33_cfg (LevelN_nil true n33_T 5) rfl rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 1 = n33_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 :=
  lowSearch n33_B n33_l6 (by decide +kernel)

def n36_T : Nat := 0xbebebebebebebebe
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,16,32,0x80]
def n36_QM : List Nat := [1,64]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 3 6 2 4 0x555 0xfff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w67,w172]]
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
def n36_d2_0 : List (List Nat) := [[w109,w141,w172],[w67,w109,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 1) (nx := n36_x1) (hintWords 2 64 [0]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 2 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 2) (nx := n36_x2) (hintWords 4 32 [0xc6]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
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

def n37_T : Nat := 0x9aa09aa09aa09aa
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n37_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,5,7,8,11],[0,2,4,6,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,32,0x80,0x100,0x800]
def n37_QM : List Nat := [1,4,16,64,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xaaa800010aa5500]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0xada0ada0ada0ada
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n38_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n16_B n16_L (by decide +kernel)
def n38_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,4,6,7,9,11],[0,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,16,64,0x80,0x200,0x800]
def n38_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe144]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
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

def n39_T : Nat := 0xabeeabeeabeeabee
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n12_B n12_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n39_QM : List Nat := [1,16,0x400,0x1000,0x4000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n41_T : Nat := 0x2c2c2c2c2c2c2c2c
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,32]
def n41_QM : List Nat := [1,2,16,64,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 31 3 5 32 0x421 0x7fff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w141,w153],[w151,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 2 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w141,w157,w160],[w42,w141,w160],[w96,w141,w160],[w71,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 2) (nx := n41_x1) (hintWords 2 64 [2]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 4 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 4) (nx := n41_x2) (hintWords 4 32 [0xe4]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x828a828a828a828a
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,4,[3,2,1],true)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,0x80,0x200,0x8000]
def n42_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n43_T : Nat := 0x98b898b898b898b8
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n43_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n43_B n31_B n31_L (by decide +kernel)
def n43_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n43_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x41e4]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0x8ff08ff08ff08ff0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n13_B n13_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def n44_QM : List Nat := [1,2,4,8,0x1000,0x2000,0x4000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x6a6a6a6a6a6a6a6a
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,32,64]
def n47_QM : List Nat := [1,4,16,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 15 4 4 16 0x1111 0xffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w109,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1_0 : LevelN true n47_T 1 n47_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_d1 : List (List Nat) := n47_d1_0
theorem n47_l1 : LevelN true n47_T 1 n47_d1 := n47_l1_0
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 1 = n47_d1.length := by decide +kernel
def n47_d2_0 : List (List Nat) := [[w109,w119,w141],[w109,w119],[w36,w109,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 1) (nx := n47_x1) (hintWords 2 64 [0]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 3 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 3) (nx := n47_x2) (hintWords 8 21 [0x5458]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)

def n48_T : Nat := 0x1aaa1aaa1aaa1aaa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n48_B n12_B n12_L (by decide +kernel)
def n48_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000]
def n48_QM : List Nat := [1,4,16,64,0x100,0x400,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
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

def n50_T : Nat := 0x88ea88ea88ea88ea
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n50_B n25_B n25_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,32,64,0x80,0x800,0x8000]
def n50_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n51_T : Nat := 0x9bec9bec9bec9bec
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n51_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n51_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f0,6,[0,1,3],false) :=
  mkSlice (w := 4) n51_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00,4,[2,1,0],true) :=
  mkSlice (w := 8) n51_B n41_B n41_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,6,[0,1,3],false),(0xff00,4,[2,1,0],true)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(4,[]),(3,[(2,0,1)]),(3,[]),(3,[(0,0,2)]),(3,[(3,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,5,6,7,8,9,11,12,15],[0,1,4,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def n51_QM : List Nat := [1,2,16,0x400,0x2000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 8 8 63 10 6 64 0x41041041041041 0xfffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d6_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1a0da13785aa8311,0x1431db]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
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

def n52_T : Nat := 0x989eb8bc989eb8bc
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n52_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n52_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x33333333,5,[2,3,0,4],false) :=
  mkSlice (w := 0) n52_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xf0f0f0f,5,[1,0,4,3],false) :=
  mkSlice (w := 0) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n52_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n52_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s6 : SliceProp true n52_R n52_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n52_B n33_B n33_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,3,0,4],false),(0xf0f0f0f,5,[1,0,4,3],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[0,2,3,1],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
  · exact n52_s5
  · exact n52_s6
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(4,[]),(3,[]),(5,[]),(0,[]),(6,[]),(6,[(1,1,2)]),(6,[(3,1,3)]),(6,[(1,2,3)]),(6,[(3,2,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,4,5,7,11,12,13,15,17,18,19,20,23,27,28,31],[0,1,6,8,9,10,14,16,21,22,24,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,16,32,0x80,0x800,0x1000,0x2000,0x8000,0x20000,0x40000,0x80000,0x100000,0x800000,0x8000000,0x10000000,0x80000000]
def n52_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x4000,0x10000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 11 11 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d7_0 : List (List Nat) := [[w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_0 : LevelN true n52_T 7 n52_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x5064020505030501,0x6416618121317106,0x26244364aa2923]) n52_cfg (LevelN_nil true n52_T 6) rfl rfl (by decide +kernel)
def n52_d7 : List (List Nat) := n52_d7_0
theorem n52_l7 : LevelN true n52_T 7 n52_d7 := n52_l7_0
def n52_x7 := toC16 n52_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len7 : 1 = n52_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 8 :=
  lowSearch n52_B n52_l7 (by decide +kernel)

def n53_T : Nat := 0x87f087f087f087f0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n53_B n47_B n47_L (by decide +kernel)
def n53_Z : List SliceD := [(0xff00,4,[2,0,1],true)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[4,5,6,7,8,9,10,15],[0,1,2,3,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x8000]
def n53_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3fe40]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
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

def n56_T : Nat := 0x888ff7f0888ff7f0
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n56_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n56_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n56_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00ff00,5,[4,2,0,1],true) :=
  mkSlice (w := 8) n56_B n48_B n48_L (by decide +kernel)
def n56_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff00,5,[4,2,0,1],true)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,23,27,31],[0,1,2,3,11,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n56_QM : List Nat := [1,2,4,8,0x800,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 4 4 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d6_0 : List (List Nat) := [[w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5403fd5403fd5595,0x3ff001]) n56_cfg (LevelN_nil true n56_T 5) rfl rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n61_T : Nat := 0x99b099b099b099b0
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n61_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n61_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n61_B n41_B n41_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,1,0],true)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(3,[(0,0,2)]),(3,[(3,0,2),(1,1,3)]),(3,[(3,0,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [16,32,0x80,0x100,0x800,0x1000,0x8000]
def n61_QM : List Nat := [1,2,4,8,64,0x200,0x400,0x2000,0x4000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w109,w143,w160,w180],[w104,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 2 = n61_d3.length := by decide +kernel
def n61_d4_0 : List (List Nat) := [[w42,w109,w141,w160,w180],[w99,w109,w141,w160,w180],[w18,w109,w141,w160,w180],[w109,w141,w160,w180,w204],[w51,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 2) (nx := n61_x3) (hintWords 16 16 [0x93082b61a4302]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 5 = n61_d4.length := by decide +kernel
def n61_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 5) (nx := n61_x4) (hintWords 16 16 [0x1012c2b20202a21,0x30000e1d1]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5 : List (List Nat) := n61_d5_0
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := n61_l5_0
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 1 = n61_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 6 :=
  lowSearch n61_B n61_l5 (by decide +kernel)

def n62_T : Nat := 0x8bf48bf48bf48bf4
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n62_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n62_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xcccc,4,[3,2,0],true) :=
  mkSlice (w := 2) n62_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n62_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n62_B n16_B n16_L (by decide +kernel)
def n62_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[3,2,0],true),(0xf0f,4,[3,0,1],false),(0xff00,3,[2,1,0],true)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(4,[]),(3,[]),(0,[(2,0,1)]),(3,[(0,1,2)]),(2,[(1,0,1)]),(1,[]),(3,[(3,1,2)]),(1,[(0,0,2)]),(2,[(3,0,1)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[2,4,5,6,7,8,9,11,15],[0,1,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [4,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n62_QM : List Nat := [1,2,8,0x400,0x1000,0x2000,0x4000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d2_0 : List (List Nat) := [[w83,w126,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l2_0 : LevelN true n62_T 2 n62_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n62_cfg (LevelN_nil true n62_T 1) rfl rfl (by decide +kernel)
def n62_d2 : List (List Nat) := n62_d2_0
theorem n62_l2 : LevelN true n62_T 2 n62_d2 := n62_l2_0
def n62_x2 := toC16 n62_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len2 : 1 = n62_d2.length := by decide +kernel
def n62_d3_0 : List (List Nat) := [[w67,w126,w175,w180],[w49,w67,w126,w180],[w67,w137,w160,w180],[w67,w120,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 1) (nx := n62_x2) (hintWords 16 16 [0xba]) n62_cfg n62_l2 n62_len2 rfl (by decide +kernel)
def n62_d3 : List (List Nat) := n62_d3_0
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := n62_l3_0
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 4 = n62_d3.length := by decide +kernel
def n62_d4_0 : List (List Nat) := [[w36,w87,w160,w180],[w87,w141,w160,w180,w205],[w38,w87,w141,w160,w180],[w67,w126,w160,w180],[w67,w141,w160,w180,w205],[w38,w67,w141,w160,w180],[w35,w109,w141,w160,w180],[w109,w141,w160,w163,w180],[w36,w109,w126,w160,w180],[w109,w126,w141,w175,w180],[w109,w141,w160,w175,w180],[w109,w141,w175,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 4) (nx := n62_x3) (hintWords 16 16 [0xcb89999116440044,0x66ab26e00d60088]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4_1 : List (List Nat) := [[w49,w109,w126,w141,w180],[w109,w141,w160,w161,w180],[w109,w137,w141,w160,w180],[w109,w120,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_1 : LevelN true n62_T 4 n62_d4_1 :=
  levelStep_fast (nl := 4) (nx := n62_x3) (hintWords 16 16 [0xe6dc6]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4 : List (List Nat) := (n62_d4_0 ++ n62_d4_1)
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := (LevelN_append n62_l4_0 n62_l4_1)
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 16 = n62_d4.length := by decide +kernel
def n62_d5_0 : List (List Nat) := [[w87,w141,w160,w180],[w67,w141,w160,w180],[w36,w109,w141,w160,w180],[w109,w126,w141,w160,w180],[w20,w109,w141,w160,w180],[w109,w141,w160,w180,w205],[w38,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 16) (nx := n62_x4) (hintWords 32 12 [0x4210842108020,0x2b0a00000058000,0x39ce739ce70040d,0x1c000000400e7,0xc27386087a000,0x1800b0124214400,0x4800709c2098000,0x18ef1b5683109c0,0x88e20084098000,0x1080010862c0802,0x164c6388417b040,0x3844210c4210c02,0x8346310b4004427,0x10c43]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 7 = n62_d5.length := by decide +kernel
def n62_d6_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6_0 : LevelN true n62_T 6 n62_d6_0 :=
  levelStep_fast (nl := 7) (nx := n62_x5) (hintWords 32 12 [0x384e13858700161,0x80c0f0380d00ce1,0x223]) n62_cfg n62_l5 n62_len5 rfl (by decide +kernel)
def n62_d6 : List (List Nat) := n62_d6_0
theorem n62_l6 : LevelN true n62_T 6 n62_d6 := n62_l6_0
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 1 = n62_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 7 :=
  lowSearch n62_B n62_l6 (by decide +kernel)

def n63_T : Nat := 0x2da02da02da02da
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n63_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n63_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n63_B n13_B n13_L (by decide +kernel)
def n63_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0x3333,4,[0,3,2],false),(0xff,4,[1,0,2],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(2,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[1,3,4,6,7,9],[0,2,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,16,64,0x80,0x200]
def n63_QM : List Nat := [1,4,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d3_0 : List (List Nat) := [[w42,w109,w160,w185],[w32,w42,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 2) rfl rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 2 = n63_d3.length := by decide +kernel
def n63_d4_0 : List (List Nat) := [[w42,w109,w160,w180],[w96,w109,w141,w160,w180],[w32,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 2) (nx := n63_x3) (hintWords 8 21 [0x5428501]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 3 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 3) (nx := n63_x4) (hintWords 8 21 [0x12492430c6144209,0x36d9]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := n63_d5_0
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := n63_l5_0
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 1 = n63_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 6 :=
  lowSearch n63_B n63_l5 (by decide +kernel)

def n64_T : Nat := 0x2dafa5602dafa56
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n64_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xaaaaaaaa,6,[4,3,2,1],true) :=
  mkSlice (w := 1) n64_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n64_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xcccccccc,7,[3,4,0,2],true) :=
  mkSlice (w := 2) n64_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xf0f0f0f,8,[0,3,4,1],false) :=
  mkSlice (w := 0) n64_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s5 : SliceProp true n64_R n64_T (0xf0f0f0f0,5,[4,3,0,1],true) :=
  mkSlice (w := 4) n64_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s6 : SliceProp true n64_R n64_T (0xff00ff,7,[4,1,2,0],false) :=
  mkSlice (w := 0) n64_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s7 : SliceProp true n64_R n64_T (0xff00ff00,4,[0,2,1,4],false) :=
  mkSlice (w := 8) n64_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s8 : SliceProp true n64_R n64_T (0xffff,6,[3,2,1,0],false) :=
  mkSlice (w := 0) n64_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s9 : SliceProp true n64_R n64_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n64_B n63_B n63_L (by decide +kernel)
def n64_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,6,[4,3,2,1],true),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,7,[3,4,0,2],true),(0xf0f0f0f,8,[0,3,4,1],false),(0xf0f0f0f0,5,[4,3,0,1],true),(0xff00ff,7,[4,1,2,0],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff,6,[3,2,1,0],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
  · exact n64_s5
  · exact n64_s6
  · exact n64_s7
  · exact n64_s8
  · exact n64_s9
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(7,[]),(1,[(0,1,3)]),(1,[(2,1,3)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(2,0,3)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[]),(3,[]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(4,[]),(6,[]),(8,[]),(9,[]),(2,[]),(4,[(0,0,3)]),(1,[(1,2,3)]),(3,[(1,2,3)]),(6,[(0,1,3),(1,2,4)]),(3,[(1,2,3),(3,0,4)]),(8,[(0,2,3),(1,1,4)]),(9,[(0,0,1),(1,2,4)]),(1,[(1,2,3),(3,1,4)]),(2,[(3,1,2)]),(1,[(1,2,3),(0,0,4)]),(3,[(1,2,3),(0,1,4)]),(2,[(0,2,3)]),(3,[(1,2,3),(3,1,4)]),(1,[(1,2,3),(3,0,4)]),(2,[(2,2,3)]),(3,[(1,2,3),(1,0,1)]),(2,[(1,1,3)]),(3,[(1,2,3),(3,0,1)]),(3,[(1,2,3),(2,0,1)]),(3,[(1,2,3),(0,0,1)]),(3,[(3,0,1),(1,2,3)]),(2,[(3,1,3)]),(1,[(1,1,3)]),(3,[(1,0,2)]),(6,[(0,1,3)]),(4,[(0,0,3),(1,1,4)]),(3,[(1,0,2),(3,1,4)]),(3,[(1,0,2),(0,1,4)]),(1,[(1,0,1)]),(4,[(1,1,2),(0,0,3)]),(4,[(1,1,2)]),(9,[(0,0,1)]),(3,[(1,0,1),(3,2,4)]),(3,[(2,0,2),(1,1,4)]),(3,[(2,0,1),(3,2,4)]),(4,[(0,0,3),(1,1,2)]),(8,[(0,2,3)]),(3,[(2,0,2),(2,1,4)]),(3,[(0,0,1),(3,2,4)]),(3,[(3,0,1),(1,2,4)]),(4,[(0,0,3),(3,1,2)]),(1,[(2,0,1)]),(4,[(3,1,2),(0,0,3)]),(4,[(3,1,2)]),(4,[(3,0,3)]),(3,[(3,0,2)]),(6,[(2,1,3)]),(4,[(3,0,3),(1,1,4)]),(4,[(1,1,2),(3,0,3)]),(9,[(3,0,1)]),(4,[(3,0,3),(1,1,2)]),(8,[(2,2,3)]),(4,[(3,0,3),(3,1,2)]),(4,[(3,1,2),(3,0,3)]),(4,[(1,0,1)]),(8,[(1,0,3)]),(5,[(1,1,2)]),(3,[(3,1,2),(1,0,2)]),(2,[(1,0,1)]),(4,[(0,2,3),(1,0,1)]),(6,[(0,0,1)]),(4,[(1,0,1),(0,2,3)]),(4,[(0,2,3)]),(9,[(1,0,3)]),(4,[(1,0,1),(3,2,3)]),(4,[(3,2,3),(1,0,1)]),(6,[(3,0,1)]),(4,[(3,2,3)]),(4,[(2,0,1),(2,3,4)]),(8,[(3,0,3)]),(3,[(3,0,2),(2,1,4)]),(3,[(3,0,2),(1,1,4)]),(9,[(2,0,3)]),(2,[(2,0,1)]),(4,[(2,0,1)]),(4,[(2,0,1),(1,2,4)]),(6,[(1,0,3)]),(4,[(2,0,1),(2,2,4)]),(6,[(2,0,3)]),(3,[(0,0,2)]),(4,[(0,2,3),(2,0,1)]),(4,[(2,0,1),(0,2,3)]),(0,[(2,1,3)]),(4,[(2,0,1),(3,2,3)]),(4,[(3,2,3),(2,0,1)]),(3,[(0,1,2)]),(4,[(0,0,2)]),(4,[(0,0,2),(1,1,4)]),(3,[(0,1,2),(1,0,4)]),(6,[(0,0,3)]),(0,[(2,1,2)]),(2,[(0,0,3),(1,1,4)]),(8,[(3,0,2)]),(4,[(3,1,3)]),(2,[(0,0,3)]),(3,[(0,1,2),(2,0,4)]),(4,[(0,0,2),(3,1,3)]),(3,[(3,1,2)]),(4,[(3,1,3),(0,0,2)]),(1,[(3,1,3)]),(4,[(1,0,2)]),(3,[(1,1,2)]),(2,[(1,0,3)]),(4,[(1,0,2),(3,1,3)]),(3,[(1,1,2),(0,0,4)]),(4,[(3,1,3),(1,0,2)]),(3,[(1,1,2),(3,0,4)]),(2,[(1,0,3),(3,1,4)]),(8,[(3,0,2),(3,0,3)]),(4,[(1,0,2),(3,1,4)]),(4,[(2,0,2)]),(4,[(2,0,2),(1,1,4)]),(3,[(3,1,2),(1,0,4)]),(6,[(3,0,3)]),(9,[(2,1,3)]),(2,[(2,0,3)]),(3,[(3,1,2),(2,0,4)]),(4,[(3,1,3),(2,0,2)]),(4,[(2,0,2),(3,1,3)]),(3,[(2,1,2)]),(6,[(2,0,3),(2,1,4)]),(4,[(3,0,2),(2,3,4)]),(4,[(3,0,2)]),(4,[(3,0,2),(1,1,4)]),(3,[(2,1,2),(1,0,4)]),(2,[(3,0,3)]),(3,[(2,1,2),(2,0,4)]),(6,[(2,0,3),(1,1,4)]),(4,[(3,0,2),(3,1,3)]),(4,[(3,1,3),(3,0,2)]),(6,[(3,1,3)]),(4,[(3,1,3),(2,0,4)]),(4,[(0,2,3),(2,0,4)]),(6,[(0,0,1),(2,3,4)]),(4,[(0,2,3),(1,1,4)]),(8,[(0,0,3)]),(3,[(1,0,1),(0,2,4)]),(8,[(2,0,3)]),(1,[(1,1,3),(0,0,4)]),(6,[(3,0,1),(2,3,4)]),(4,[(3,2,3),(2,0,4)]),(8,[(3,2,3)]),(4,[(3,2,3),(1,1,4)]),(3,[(3,0,1),(2,2,4)]),(1,[(1,1,3),(3,0,4)]),(8,[(1,0,2)]),(4,[(1,1,2),(0,0,4)]),(4,[(3,1,2),(2,0,4)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[1,2,4,6,9,11,12,13,14,15,17,19,20,22,23,25],[0,3,5,7,8,10,16,18,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,4,16,64,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x800000,0x2000000]
def n64_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x10000,0x40000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 170 170 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w172,w176,w180,w186,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
def n64_d5_0 : List (List Nat) := [[w23,w109,w141,w170,w211,w220],[w109,w141,w170,w180,w206,w211],[w109,w141,w168,w170,w180,w220],[w109,w141,w170,w180,w184,w211],[w9,w24,w109,w141,w170,w180],[w109,w141,w169,w170,w180,w211],[w109,w141,w167,w170,w180,w211],[w39,w43,w141,w160,w180,w211],[w32,w52,w141,w160,w180,w211],[w141,w142,w160,w172,w180,w211],[w32,w141,w142,w160,w180,w211],[w26,w109,w141,w160,w161,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5_0 : LevelN true n64_T 5 n64_d5_0 :=
  levelStep_fast (nl := 1) (nx := n64_x4) (hintWords 32 12 [0x275c5701]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_d5_1 : List (List Nat) := [[w22,w76,w109,w141,w160,w211],[w141,w160,w172,w180,w186,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l5_1 : LevelN true n64_T 5 n64_d5_1 :=
  levelStep_fast (nl := 1) (nx := n64_x4) (hintWords 256 8 [0xaa]) n64_cfg n64_l4 n64_len4 rfl (by decide +kernel)
def n64_d5 : List (List Nat) := (n64_d5_0 ++ n64_d5_1)
theorem n64_l5 : LevelN true n64_T 5 n64_d5 := (LevelN_append n64_l5_0 n64_l5_1)
def n64_x5 := toC16 n64_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len5 : 14 = n64_d5.length := by decide +kernel
def n64_d6_0 : List (List Nat) := [[w23,w109,w141,w170,w180,w211],[w109,w141,w168,w170,w180,w211],[w9,w109,w141,w170,w180,w211],[w109,w141,w170,w180,w211,w220],[w24,w109,w141,w170,w180,w211],[w109,w141,w160,w180,w195,w196,w211],[w12,w109,w141,w160,w180,w196,w211],[w84,w109,w141,w160,w180,w211],[w90,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w189,w190,w211],[w11,w109,w141,w160,w180,w190,w211],[w109,w118,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_0 : LevelN true n64_T 6 n64_d6_0 :=
  levelStep_fast (nl := 14) (nx := n64_x5) (hintWords 256 8 [0x1a18181a00171700,0x1b1c1c1b01010119,0x191e1e1a1a1a1d1d,0x170019aa010101,0x20182018201f1f17,0x1bab1b011b202021,0xac011b0101010119,0x182222001717001b,0x1c011b15221c1818,0x2223230101191cad,0x1c0101011b222224,0x25262517001700ae,0xaf1cacaa19182518,0x271b1c1b19011c01,0x27001717001c281b,0x1bb001011b271818,0x1bae1b2b2a291b25,0x152d0202301b191b,0xb000b0200020231,0x1110b0b350c0236,0x3700000202001101,0x3536263626360038,0xb020c0b00020b00,0x2020011010111,0x20a2b3d3c00003b,0xb00020209154302,0x111000c02000b02,0x320b0b02020b1101,0xb0a]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6_1 : List (List Nat) := [[w68,w109,w141,w160,w180,w211],[w43,w141,w160,w180,w200,w211],[w52,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w197,w211],[w109,w132,w141,w160,w180,w211,w213],[w109,w132,w141,w160,w180,w192,w211],[w18,w109,w138,w141,w160,w180,w213],[w8,w18,w109,w141,w160,w180,w192],[w18,w109,w141,w142,w160,w180,w211],[w109,w141,w142,w160,w180,w211],[w18,w19,w109,w141,w160,w180,w211],[w19,w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_1 : LevelN true n64_T 6 n64_d6_1 :=
  levelStep_fast (nl := 14) (nx := n64_x5) (hintWords 256 8 [0x20c00000b0b02,0xb02020b11010111,0x4e4e3f3f090b0b3f,0x504f504f05001200,0xb1054d4f054f,0x207000b0b000513,0x20f11010111050b,0xb205050b02080d02,0xb004d3050305030,0x1110b0702050b00,0x70b020f020d0111,0x435d0c5c5b140206,0x135e0c5d435c4315,0x202005c02021543,0xb000b00000b5c5d,0x5f5d025d005db4b3,0xf02020d11010111,0xb0b005d0c02000c,0x101115c02005c00,0xc0c020d02020f11,0x686800]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6_2 : List (List Nat) := [[w20,w109,w141,w160,w198,w211],[w109,w134,w141,w160,w180,w198,w211],[w109,w110,w141,w160,w180,w211],[w109,w141,w160,w180,w187,w211],[w20,w26,w109,w141,w160,w211],[w26,w109,w128,w141,w160,w180,w211],[w109,w129,w141,w160,w180,w182,w211],[w21,w109,w141,w160,w180,w211],[w109,w131,w141,w160,w180,w193,w211],[w76,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w186,w211],[w103,w109,w141,w160,w180,w202,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_2 : LevelN true n64_T 6 n64_d6_2 :=
  levelStep_fast (nl := 14) (nx := n64_x5) (hintWords 256 8 [0x20202026e020002,0x2716e7070130200,0x6e02736e72020c02,0xb000202020c02,0x7000727572707002,0x200110101117500,0x75720b020f0b0002,0xb037c7e0b020b00,0x20b011101110b79,0x2020200000d020b,0xb50302020b02020b,0x202020c02021402,0x480828180797973,0x2020c0202030202,0x8a00008a00020b00,0x2020011010111,0x898a70700d0b0b02,0x79000b0b02020204,0x11103930b0b0b79,0xf000b02020b1101,0x9493939479790002,0x20000b7b6959472,0x286508600020200,0x202010202110b02,0x20b020b020d4d02,0x9e9d02]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6_3 : List (List Nat) := [[w74,w109,w141,w160,w180,w202,w211],[w109,w141,w160,w180,w199,w211],[w100,w109,w141,w160,w180,w183,w211],[w73,w109,w141,w160,w180,w183,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_3 : LevelN true n64_T 6 n64_d6_3 :=
  levelStep_fast (nl := 14) (nx := n64_x5) (hintWords 256 8 [0xa09f020200150e,0x2026e0002020002,0xb0202010202110b,0x10a502020b020f02,0xa602020015]) n64_cfg n64_l5 n64_len5 rfl (by decide +kernel)
def n64_d6 : List (List Nat) := ((n64_d6_0 ++ n64_d6_1) ++ (n64_d6_2 ++ n64_d6_3))
theorem n64_l6 : LevelN true n64_T 6 n64_d6 := (LevelN_append (LevelN_append n64_l6_0 n64_l6_1) (LevelN_append n64_l6_2 n64_l6_3))
def n64_x6 := toC16 n64_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len6 : 40 = n64_d6.length := by decide +kernel
def n64_d7_0 : List (List Nat) := [[w109,w141,w170,w180,w211],[w109,w141,w160,w180,w196,w211],[w87,w109,w141,w160,w180,w211,w220],[w24,w87,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w190,w211],[w67,w109,w141,w160,w180,w211,w220],[w24,w67,w109,w141,w160,w180,w211],[w109,w138,w141,w160,w180,w200,w211],[w8,w109,w141,w160,w180,w200,w211],[w18,w109,w132,w141,w160,w180,w211],[w18,w109,w141,w160,w180,w211,w213],[w18,w109,w141,w160,w180,w192,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_0 : LevelN true n64_T 7 n64_d7_0 :=
  levelStep_fast (nl := 40) (nx := n64_x6) (hintWords 256 8 [0x1701010017001700,0x1700170017001700,0x1818181818010118,0x119181818181815,0xad1901ac01ab01aa,0x2c002c002c00ae19,0x2c00020200002c00,0xb2c00020b020000,0x2d2d2d2d2c002c00,0x2d2d02022d2d2d15,0xc2d0b020c020b2d,0x2e02022e2d2d2d2d,0x12f11020102112f,0x2e0000022f2f2f2f,0xb0140213af022e02,0x2632320e0e130214,0x2634342626ad3326,0x13141413120202,0x2001402350035,0x320e0e32b13526,0xe260e260e0b000b,0x35350e0c0e0c0e35,0x353a2e393535160c,0x2350f3a103a,0x3a133a02b22b3a,0xc1010000b0b0000,0x3a3e3a15103a0c0c,0x3f10100d3a0e3a16,0x412b2bae402b2b3f,0x3a3a131202022b41,0x102b103f10103f13,0xb3a2e3a3a3a102b,0xb0b0b0b0b0b0b0b,0xb0b0b020b020b0b,0xb0b0b00020b0200,0x43434343430b0b0b,0x243434343020243,0x4343430c4300020c,0x211454402024443,0x4545450145110201,0x24402440b0b0245,0x130214b4140213b3,0x343246320e323232,0x1332143212020232,0x20b1402320b320b,0xe323232b547320b,0xc0e0c0e0b000b00,0x4947494448474742,0x490b0b02470a493f,0xb0b3f133f02b63f,0x100c0c10000b0b00,0x949324942494a49,0x413f4b3f103f3f3f,0x133f493f1202023f,0x49444949103f3f3f,0xbb74d000b050b00,0x505050552055105,0x24d4c4d534d074d,0xb02051305131202,0x82db8054d0b0205,0xc05052d502d502d,0x510505542d4d2d2d,0x1305524d0543514d,0xb0005144d050513,0x4c555655054d000b,0x714071412020255,0xb907550b02070b02,0x580757070707062d,0x715072d07070707,0x2d2d2d4d0c070c07,0x743555757070759,0x1407071313075558,0x20c430000000714,0x5a00000002430000,0xbb00ba0003005a00,0x5a000000000000,0x5a5f020244000000,0x5e5b43020243605f,0x5d00000002025b5e,0xa0061006100ba00,0x5b000002000002,0x620000000061135b,0x5ebc000000000000,0x615e5e60435e435f,0x202025e025b0202,0x6300bb005c000000,0x2145b0009006300,0x630000025b0000,0x64000000,0xbd5b435f435b0000,0x25e025b5b60635b,0x2020202]) n64_cfg n64_l6 n64_len6 rfl (by decide +kernel)
def n64_d7_1 : List (List Nat) := [[w18,w109,w138,w141,w160,w180,w211],[w8,w18,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w198,w211],[w20,w106,w109,w141,w160,w180,w211],[w20,w109,w141,w160,w180,w211,w216],[w26,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w182,w211],[w7,w20,w109,w141,w160,w180,w211],[w88,w109,w160,w180,w211],[w109,w141,w160,w180,w193,w211],[w20,w75,w109,w141,w160,w180,w211],[w102,w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_1 : LevelN true n64_T 7 n64_d7_1 :=
  levelStep_fast (nl := 40) (nx := n64_x6) (hintWords 256 8 [0xbf5bbe0013026552,0xc4313135b005b02,0x50554666654430c,0x13135b5b145bbc13,0xb005b000b5b0b00,0x435b520505526767,0x1202025b605b675b,0x43435f435f434343,0x214525b675b435b,0x5e145e14c1c05e00,0x435b000b0b000002,0x1202025e605e695e,0x430c0c4365584343,0x5e130707596a6a59,0x68681313bd141414,0x435b580707586a6a,0x32005e585e6a4343,0x320032003200,0xb02000032000202,0x320032000b320002,0x2026f6f6e6d6e6d,0x15020c0215c36ec2,0x26f6e136e130c6e,0x11020102116d6f02,0x213131313016d,0x1313021302131300,0x20b020f130e020b,0x157202c472740000,0x74000b0b00000072,0x136b6b6c7476746b,0x726b707772137272,0x7278726b0c0c700c,0x127202c202727273,0x7272797070797912,0x726b6b6b74746b79,0x7c000b0b00786f6b,0x132c7b7a7c7d7c03,0xb79157902131414,0x79c5797c0b0b020b,0x7b79797979727979,0x7b7b727b7b7b7c7c,0x620c790c79791579,0x1279127f7979737f,0x27977c679027902,0x2000b0b020b0b00,0x215c70c020c8015,0x211830102018311,0x2141410020b0b,0xb0b0b0b0b0b0d5b,0xb0b020b020b0b0b,0x808380830b0b0b0b,0x805b80c602026262,0x6262028302628014,0x1414025b5b14145b,0x3f003f003f000214,0x3f00020200003f00,0xb3f00020b020000,0x868586853f003f00,0xc0215c886020287,0x8614864d0c861502,0x102118587020287,0x4d14144d01851102,0x141414024d000002,0x20b140b020d4d02,0xc9898800020010,0x776b721502880088,0x881577880c0c0c77,0x791202028873888b,0x897789000b0b0079,0x141413777784898c,0x7772797972707013,0x8777727777778989,0x1515150b0b0b0b8c,0x138d131515151515,0xb0b0b0b0b0b0b13,0x8f8f8e0b0b0b0b0b,0x131313131313138e,0xb0b0b0b0b0b0b13,0xb0b0b020b020b0b,0xb0b0b00020b0200,0x64929192910b0b0b,0x20c0215ca920202,0x64921392130c9215,0x211916491020264,0x1313130191110201,0x130213130b0b0213,0xf130e0213131302,0xcb79930b0b020002,0xb000b0b79157902,0x909396930393000b,0x7979137272132c8d,0x158d79790c0c7979,0x1202027973799779,0x7279797979796b79,0x8d728d8d8d93938d,0x9764,0x650000000b,0x1100010001,0xb0000000c,0x1300000014,0x650000,0x9800,0x6565156565656500,0x9865656565656565,0x9899999999989898,0x989898]) n64_cfg n64_l6 n64_len6 rfl (by decide +kernel)
def n64_d7_2 : List (List Nat) := [[w43,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w202,w211],[w107,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w183,w211],[w108,w109,w141,w160,w180,w211],[w101,w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_2 : LevelN true n64_T 7 n64_d7_2 :=
  levelStep_fast (nl := 40) (nx := n64_x6) (hintWords 256 8 [0xb000000000000,0x1000000770000,0xcc000000110001,0xb000000120000,0xc0000,0x9a000077,0xb700,0x1577777777130000,0x7777157777777777,0x9a9a9b7713777777,0x131313131313139b,0x9c9c9c0e0e0e0e13,0x200cd520202529c,0x1313130bce00020b,0xe0e150e0e0e0e13,0x20e0e0e0e02020e,0xe0e0e0c0e0e020c,0x2119c520202520e,0x131313019c110201,0x1313131313100213,0xc0e0e1302521302,0xc020f52130e020c,0xb000000000000,0x10000006b0000,0xcf000000110001,0xc000000120000,0xb0000,0x6b,0x6b00000014000000,0x6b6b6b6b6b6b6b6b,0xa3a1a2a2a16b6b6b,0x10a31414a3a31414,0xa4a4a41010101015,0x200d058020258a4,0x1414a70bd100020b,0x2101010101010a7,0x20c021010101002,0x101010a7100c1010,0x211a45802025810,0x1414a701a4110201,0x140258a7140e02a7,0x20d58a702141414,0x10020c0c10100c,0xc0000000000,0x100010000001500,0x130000001100,0x140000000b00,0xb00,0x6f00000000,0x9ea8000000140000,0x9e9d9e6f9e6f9ea8,0x149d6f6f6f6f9e14,0x9d14149d9d14,0xc00000000,0x1000100000015,0x1400000011,0xb0000000b,19,0x87000000,0xa9a5a91300000000,0x13a513a587a587a5,0x13131387878787a5,0x1313131313]) n64_cfg n64_l6 n64_len6 rfl (by decide +kernel)
def n64_d7 : List (List Nat) := (n64_d7_0 ++ (n64_d7_1 ++ n64_d7_2))
theorem n64_l7 : LevelN true n64_T 7 n64_d7 := (LevelN_append n64_l7_0 (LevelN_append n64_l7_1 n64_l7_2))
def n64_x7 := toC16 n64_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len7 : 30 = n64_d7.length := by decide +kernel
def n64_d8_0 : List (List Nat) := [[w87,w109,w141,w160,w180,w211],[w67,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w200,w211],[w18,w109,w141,w160,w180,w211],[w106,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w211,w216],[w7,w109,w141,w160,w180,w211],[w75,w109,w141,w160,w180,w211],[w20,w109,w141,w160,w180,w211],[w109,w138,w141,w160,w180,w211],[w8,w109,w141,w160,w180,w211],[w109,w141,w160,w180,w211,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l8_0 : LevelN true n64_T 8 n64_d8_0 :=
  levelStep_fast (nl := 30) (nx := n64_x7) (hintWords 256 8 [0x15000b0b0b0c0c00,0x15151500aa161515,0x1500ab1515001111,0x1400141513001215,0xb0c000c0b0b1315,0xb000b000b000b,0xc0c0c0b000b000b,0x150c0c0c0c0c150c,0x2e0c150c0c0c0c0c,0x2e161616162e1616,0xb0b0b0b0bad2eac,0xb0b0b420b0b0b0c,0xb0b0bae0b0b0b11,0xb0b0b140b0b0b12,0xc0b0b0b0b0b0b13,0xb0b0b0b0b0b0b0b,0xc0c0c0c0b0b0b0b,0xc0c0c0c0c0c0c0c,0x4242424244424244,0xb0b0b0bb044af44,0xb0b0b4c0b0b0b0b,0xb0b0b0b0b0b0b12,0x2d4c2d4c0b0b0b0b,0xb0b150b2d122d12,0x2db22db10c0b0b0b,0xb0b110b12121212,0x4c4c4c4c4c0b0b0b,0xb121212120b120b,0xb0b140b0b0b13,0xc000c4315001212,0x60006060110015b3,0xb413000b0b0b1160,0xb0013b5140014,0xb6000600b000b,0xb00120b0b0b0b12,0x4312436043600b00,0x121243b743b64312,0x1212606060601212,0x6b13001413001212,0x13130015130c000c,0x131300111313006c,0xb0b0b12131300b8,0xb000b000b000b00,0x130b0b0b000b00,0x6f6b6c6b6c0b0b13,0x6f6b136b136bb96b,0x13131313136f6c6c,0xb0b0b0b0b131313,0xb0b0b0b0b0b0b0b,0xb0b0b0b0b0b130b,0xba7b627b7a7b7a0b,0xb150b7b147b137b,0x7a7a620c0b0b0b0b,0xb110b1314141362,0x1414137a0b0b0b0b,0xb0b0b0b0b120b13,0x1313000b140bbb,0x15140c000c7714,0x11141400841414,0xb12141400bc1414,0xb000b000b000b0b,0x13000b000b000b00,0x847784130b0b0b0b,0x14771377bd778777,0x1414138784848777,0xb0b0b1314141313,0xb0b0c0c0b0b0b0b,0x900b0b0bbe150b0b,0xbf0b0b0b110b0b0b,0xb130b0b120b0b0b,0xb0b0b0b0b0b0b0b,0xb0b0b0b0b0b0b0b,0x8d648d908d90130b,0x90648d138d138dc0,0x1313131313136490,0xb150b1515151313,0x1515150c150cc115,0xc0c0c1115151573,0x1315141514151315,0x73730c0c0c0c150c,0xbab9121212127373,0xc150c0c0c0cc0bd,0xc0c0c0c0c0c150c,0x1212120c0c0c0c15,0x1273737373127312,0x130b131313121212,0x540c0c0c0c0b13c2,0x1352b6b152545454,0x13130c130c131313,0x1313111313135413,0xc0c12131313c313,0xc0c150c0c0c0c0c,0xc0c0c0c150c0c0c,0x525454520c0c130c,0x1313135413131313,0xb14141413521313,0x140c130cc4140b14,0x1411141414591414,0xc12141414c51414,0xc0c0c0c150c0c0c,0x58b7b25859595959,0xc0c0c0c13141413,0xc0c130c0c0c0c0c,0x13585959580c0c0c,0x1458131314141459,0x34af0e0eac131414,0x1312121212343434,0x140b14c614131414,0x120e340e340b1414,0x140e140e130e120e,0x120c0e14140c0e15,0x1413141413121212,0x1334141414141411,0x1313131314141312,0x14141413]) n64_cfg n64_l7 n64_len7 rfl (by decide +kernel)
def n64_d8_1 : List (List Nat) := [[w24,w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l8_1 : LevelN true n64_T 8 n64_d8_1 :=
  levelStep_fast (nl := 30) (nx := n64_x7) (hintWords 256 8 [0xc7130b130b131313,0x15130c100c101313,0x1113131341131313,0x10ad131313141313,0x121241414141b010,0x1041131313131212,0x1013101210121041,0x1313121212121013,0x1213131313131313,19]) n64_cfg n64_l7 n64_len7 rfl (by decide +kernel)
def n64_d8 : List (List Nat) := (n64_d8_0 ++ n64_d8_1)
theorem n64_l8 : LevelN true n64_T 8 n64_d8 := (LevelN_append n64_l8_0 n64_l8_1)
def n64_x8 := toC16 n64_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len8 : 13 = n64_d8.length := by decide +kernel
def n64_d9_0 : List (List Nat) := [[w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l9_0 : LevelN true n64_T 9 n64_d9_0 :=
  levelStep_fast (nl := 13) (nx := n64_x8) (hintWords 256 8 [0x11111111ab0c0caa,0xb1b0afae12adac12,0xcb20c120c110c11,0x121111120cb40cb3,0xb612b51211111111]) n64_cfg n64_l8 n64_len8 rfl (by decide +kernel)
def n64_d9 : List (List Nat) := n64_d9_0
theorem n64_l9 : LevelN true n64_T 9 n64_d9 := n64_l9_0
def n64_x9 := toC16 n64_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len9 : 1 = n64_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 10 :=
  lowSearch n64_B n64_l9 (by decide +kernel)

def n81_T : Nat := 0x6e6e6e6e6e6e6e6e
def n81_R : List Nat := [0,1,2]
def n81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
def n81_Z : List SliceD := []
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by simp [n81_Z]
def n81_C : List (Nat × List (Nat × Nat × Nat)) := []
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [2,4,8,32,64]
def n81_QM : List Nat := [1,16,0x80]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 0 0 7 5 3 8 0x1249 0x7fff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d1_0 : List (List Nat) := [[w97,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l1_0 : LevelN true n81_T 1 n81_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n81_cfg (LevelN_nil true n81_T 0) rfl rfl (by decide +kernel)
def n81_d1 : List (List Nat) := n81_d1_0
theorem n81_l1 : LevelN true n81_T 1 n81_d1 := n81_l1_0
def n81_x1 := toC16 n81_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len1 : 1 = n81_d1.length := by decide +kernel
def n81_d2_0 : List (List Nat) := [[w96,w109,w141],[w32,w109,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l2_0 : LevelN true n81_T 2 n81_d2_0 :=
  levelStep_fast (nl := 1) (nx := n81_x1) (hintWords 2 64 [1]) n81_cfg n81_l1 n81_len1 rfl (by decide +kernel)
def n81_d2 : List (List Nat) := n81_d2_0
theorem n81_l2 : LevelN true n81_T 2 n81_d2 := n81_l2_0
def n81_x2 := toC16 n81_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len2 : 2 = n81_d2.length := by decide +kernel
def n81_d3_0 : List (List Nat) := [[w109,w141,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l3_0 : LevelN true n81_T 3 n81_d3_0 :=
  levelStep_fast (nl := 2) (nx := n81_x2) (hintWords 4 32 [0xe4]) n81_cfg n81_l2 n81_len2 rfl (by decide +kernel)
def n81_d3 : List (List Nat) := n81_d3_0
theorem n81_l3 : LevelN true n81_T 3 n81_d3 := n81_l3_0
def n81_x3 := toC16 n81_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len3 : 1 = n81_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 4 :=
  lowSearch n81_B n81_l3 (by decide +kernel)

def n82_T : Nat := 0x1afe1afe1afe1afe
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0x5555,3,[2,1,3],false) :=
  mkSlice (w := 0) n82_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s1 : SliceProp true n82_R n82_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n82_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s2 : SliceProp true n82_R n82_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n82_B n12_B n12_L (by decide +kernel)
def n82_Z : List SliceD := [(0x5555,3,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n82_s0
  · exact n82_s1
  · exact n82_s2
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800,0x1000]
def n82_QM : List Nat := [1,0x100,0x400,0x2000,0x4000,0x8000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d3_0 : List (List Nat) := [[w157,w160,w172,w180],[w109,w156,w157,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l3_0 : LevelN true n82_T 3 n82_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n82_cfg (LevelN_nil true n82_T 2) rfl rfl (by decide +kernel)
def n82_d3 : List (List Nat) := n82_d3_0
theorem n82_l3 : LevelN true n82_T 3 n82_d3 := n82_l3_0
def n82_x3 := toC16 n82_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len3 : 2 = n82_d3.length := by decide +kernel
def n82_d4_0 : List (List Nat) := [[w109,w157,w160,w180],[w109,w141,w160,w172,w180],[w71,w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l4_0 : LevelN true n82_T 4 n82_d4_0 :=
  levelStep_fast (nl := 2) (nx := n82_x3) (hintWords 8 21 [0x4550108]) n82_cfg n82_l3 n82_len3 rfl (by decide +kernel)
def n82_d4 : List (List Nat) := n82_d4_0
theorem n82_l4 : LevelN true n82_T 4 n82_d4 := n82_l4_0
def n82_x4 := toC16 n82_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len4 : 3 = n82_d4.length := by decide +kernel
def n82_d5_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l5_0 : LevelN true n82_T 5 n82_d5_0 :=
  levelStep_fast (nl := 3) (nx := n82_x4) (hintWords 8 21 [0x1249258630a09108,0x36d9]) n82_cfg n82_l4 n82_len4 rfl (by decide +kernel)
def n82_d5 : List (List Nat) := n82_d5_0
theorem n82_l5 : LevelN true n82_T 5 n82_d5 := n82_l5_0
def n82_x5 := toC16 n82_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len5 : 1 = n82_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 6 :=
  lowSearch n82_B n82_l5 (by decide +kernel)

def n102_T : Nat := 0x1efe1efe1efe1efe
def n102_R : List Nat := [0,1,2,3]
def n102_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n102_B n81_B n81_L (by decide +kernel)
def n102_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n102_s0
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n102_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l4_0 : LevelN true n102_T 4 n102_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n102_cfg (LevelN_nil true n102_T 3) rfl rfl (by decide +kernel)
def n102_d4 : List (List Nat) := n102_d4_0
theorem n102_l4 : LevelN true n102_T 4 n102_d4 := n102_l4_0
def n102_x4 := toC16 n102_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len4 : 1 = n102_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 5 :=
  lowSearch n102_B n102_l4 (by decide +kernel)

def n103_T : Nat := 0x1afa1afa1afa1afa
def n103_R : List Nat := [0,1,2,3]
def n103_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n103_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n103_B n16_B n16_L (by decide +kernel)
def n103_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n103_s0
  · exact n103_s1
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n103_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d4_0 : List (List Nat) := [[w109,w141,w160,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len4 : 1 = n103_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 5 :=
  lowSearch n103_B n103_l4 (by decide +kernel)

def n105_T : Nat := 0x3dcfffc03dcfffc
def n105_R : List Nat := [0,1,2,3,4]
def n105_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,0,8),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_B : baseOK n105_T n105_R n105_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s0 : SliceProp true n105_R n105_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n105_B n102_B n102_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s1 : SliceProp true n105_R n105_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n105_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s2 : SliceProp true n105_R n105_T (0x33333333,5,[3,0,2,4],false) :=
  mkSlice (w := 0) n105_B n103_B n103_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s3 : SliceProp true n105_R n105_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n105_B n81_B n81_L (by decide +kernel)
def n105_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[3,0,2,4],false),(0x5050505,4,[1,3,4],false)]
theorem n105_Z_ok : ∀ s ∈ n105_Z, SliceProp true n105_R n105_T s := by
  simp only [n105_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n105_s0
  · exact n105_s1
  · exact n105_s2
  · exact n105_s3
def n105_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)])]
def n105_t : Tabs := (n105_C.map (mkCut true n105_Z),[],[],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,22,23,24,25],[0,1,16,17,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_tp : TabsP true n105_R n105_T n105_t :=
  mkTabsP (cutsGood n105_Z_ok (by decide +kernel)) (by decide +kernel)
def n105_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000]
def n105_QM : List Nat := [1,2,0x10000,0x20000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n105_C16 := toC16 n105_t.cuts
def n105_K16 := toC16 (n105_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_cfg : DagCfg true n105_R n105_T n105_E n105_t 8 8 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n105_PM n105_QM n105_C16 n105_K16 := mkDagCfg n105_B n105_tp (by decide +kernel)
def n105_d6_0 : List (List Nat) := [[w109,w141,w160,w180,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l6_0 : LevelN true n105_T 6 n105_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xc0400000040,0x24912492492492c0,0xfac492]) n105_cfg (LevelN_nil true n105_T 5) rfl rfl (by decide +kernel)
def n105_d6 : List (List Nat) := n105_d6_0
theorem n105_l6 : LevelN true n105_T 6 n105_d6 := n105_l6_0
def n105_x6 := toC16 n105_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len6 : 1 = n105_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_L : LowN true n105_R n105_T 7 :=
  lowSearch n105_B n105_l6 (by decide +kernel)

def n115_T : Nat := 0x338833ff3f8f0070
def n115_R : List Nat := [0,1,2,3,4,5]
def n115_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_B : baseOK n115_T n115_R n115_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s0 : SliceProp true n115_R n115_T (0x5555555555555555,8,[4,5,2,3,1],false) :=
  mkSlice (w := 0) n115_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s1 : SliceProp true n115_R n115_T (0x1111111111111111,6,[3,5,2,4],false) :=
  mkSlice (w := 0) n115_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s2 : SliceProp true n115_R n115_T (0xf0f0f0f0f0f0f0f0,8,[1,3,4,5,0],true) :=
  mkSlice (w := 4) n115_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s3 : SliceProp true n115_R n115_T (0xff00ff00ff00ff,7,[0,1,5,2,4],false) :=
  mkSlice (w := 0) n115_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s4 : SliceProp true n115_R n115_T (0x5500550055005500,4,[4,5,2,1],false) :=
  mkSlice (w := 8) n115_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s5 : SliceProp true n115_R n115_T (0xf0f0f0f00000000,5,[1,3,4,0],true) :=
  mkSlice (w := 32) n115_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s6 : SliceProp true n115_R n115_T (0x2222222222222222,6,[3,5,2,4],false) :=
  mkSlice (w := 1) n115_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s7 : SliceProp true n115_R n115_T (0x4444444444444444,5,[4,2,5,3],false) :=
  mkSlice (w := 2) n115_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s8 : SliceProp true n115_R n115_T (0x8888888888888888,4,[4,5,2,3],false) :=
  mkSlice (w := 3) n115_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s9 : SliceProp true n115_R n115_T (0xa5a5a5a5a5a5a5a5,10,[4,0,5,3,1],false) :=
  mkEqSlice (src := 0) (dst := 2) n115_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s10 : SliceProp true n115_R n115_T (0x505050505050505,6,[4,3,5,1],false) :=
  mkSlice (w := 0) n115_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s11 : SliceProp true n115_R n115_T (0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false) :=
  mkSlice (w := 1) n115_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s12 : SliceProp true n115_R n115_T (0x5050505050505050,5,[1,4,5,3],true) :=
  mkSlice (w := 4) n115_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s13 : SliceProp true n115_R n115_T (0xa0a0a0a0a0a0a0a0,7,[1,3,4,5],true) :=
  mkSlice (w := 5) n115_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s14 : SliceProp true n115_R n115_T (0x11001100110011,4,[2,5,4],false) :=
  mkSlice (w := 0) n115_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s15 : SliceProp true n115_R n115_T (0xaa00aa00aa00aa,6,[1,5,2,4],false) :=
  mkSlice (w := 1) n115_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s16 : SliceProp true n115_R n115_T (0xaa00aa00aa00aa00,4,[4,5,2,1],false) :=
  mkSlice (w := 9) n115_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s17 : SliceProp true n115_R n115_T (0x555500005555,4,[5,2,1,3],false) :=
  mkSlice (w := 0) n115_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s18 : SliceProp true n115_R n115_T (0xaaaa0000aaaa,5,[5,2,1,3],false) :=
  mkSlice (w := 1) n115_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s19 : SliceProp true n115_R n115_T (0xaaaa0000aaaa0000,5,[1,3,2,5],true) :=
  mkSlice (w := 17) n115_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s20 : SliceProp true n115_R n115_T (0x55555555,6,[4,3,1,2],false) :=
  mkSlice (w := 0) n115_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s21 : SliceProp true n115_R n115_T (0x505050500000000,3,[1,4,3],true) :=
  mkSlice (w := 32) n115_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s22 : SliceProp true n115_R n115_T (0xa0a0a0a00000000,4,[1,3,4],true) :=
  mkSlice (w := 33) n115_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s23 : SliceProp true n115_R n115_T (0x101010101010101,4,[3,4,5],false) :=
  mkSlice (w := 0) n115_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s24 : SliceProp true n115_R n115_T (0xc0c0c0c0c0c0c0c,5,[4,0,5,3],false) :=
  mkSlice (w := 2) n115_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s25 : SliceProp true n115_R n115_T (0x1010101010101010,4,[4,5,3],true) :=
  mkSlice (w := 4) n115_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s26 : SliceProp true n115_R n115_T (0xc0c0c0c0c0c0c0c0,5,[3,4,5,0],true) :=
  mkSlice (w := 6) n115_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s27 : SliceProp true n115_R n115_T (0xcc00cc00cc00cc,6,[0,5,2,4],false) :=
  mkSlice (w := 2) n115_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s28 : SliceProp true n115_R n115_T (0x11111111,4,[4,3,2],false) :=
  mkSlice (w := 0) n115_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s29 : SliceProp true n115_R n115_T (0xcccccccc,6,[4,0,3,2],false) :=
  mkSlice (w := 2) n115_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s30 : SliceProp true n115_R n115_T (0xf000f000f000f,5,[0,1,4,5],false) :=
  mkSlice (w := 0) n115_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s31 : SliceProp true n115_R n115_T (0xf000f000f000f0,5,[4,5,0,1],true) :=
  mkSlice (w := 4) n115_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s32 : SliceProp true n115_R n115_T (0x500050005000500,3,[4,5,1],false) :=
  mkSlice (w := 8) n115_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s33 : SliceProp true n115_R n115_T (0xf0f00000f0f0,5,[3,1,0,5],true) :=
  mkSlice (w := 4) n115_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s34 : SliceProp true n115_R n115_T (0xf0f00000f0f0000,5,[5,1,3,0],true) :=
  mkSlice (w := 16) n115_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s35 : SliceProp true n115_R n115_T (0xf0f0f0f0,7,[1,3,0,4],true) :=
  mkSlice (w := 4) n115_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s36 : SliceProp true n115_R n115_T (0xf0f0f0f000000000,5,[1,3,4,0],true) :=
  mkSlice (w := 36) n115_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s37 : SliceProp true n115_R n115_T (0xff0000ffff0000ff,7,[0,5,2,3,1],false) :=
  mkEqSlice (src := 3) (dst := 4) n115_B n105_B n105_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s38 : SliceProp true n115_R n115_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n115_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s39 : SliceProp true n115_R n115_T (0xffff0000,5,[2,1,3,0],true) :=
  mkSlice (w := 16) n115_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_s40 : SliceProp true n115_R n115_T (0xf0f000000000000,4,[0,3,1],false) :=
  mkSlice (w := 48) n115_B n41_B n41_L (by decide +kernel)
def n115_Z : List SliceD := [(0x5555555555555555,8,[4,5,2,3,1],false),(0x1111111111111111,6,[3,5,2,4],false),(0xf0f0f0f0f0f0f0f0,8,[1,3,4,5,0],true),(0xff00ff00ff00ff,7,[0,1,5,2,4],false),(0x5500550055005500,4,[4,5,2,1],false),(0xf0f0f0f00000000,5,[1,3,4,0],true),(0x2222222222222222,6,[3,5,2,4],false),(0x4444444444444444,5,[4,2,5,3],false),(0x8888888888888888,4,[4,5,2,3],false),(0xa5a5a5a5a5a5a5a5,10,[4,0,5,3,1],false),(0x505050505050505,6,[4,3,5,1],false),(0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false),(0x5050505050505050,5,[1,4,5,3],true),(0xa0a0a0a0a0a0a0a0,7,[1,3,4,5],true),(0x11001100110011,4,[2,5,4],false),(0xaa00aa00aa00aa,6,[1,5,2,4],false),(0xaa00aa00aa00aa00,4,[4,5,2,1],false),(0x555500005555,4,[5,2,1,3],false),(0xaaaa0000aaaa,5,[5,2,1,3],false),(0xaaaa0000aaaa0000,5,[1,3,2,5],true),(0x55555555,6,[4,3,1,2],false),(0x505050500000000,3,[1,4,3],true),(0xa0a0a0a00000000,4,[1,3,4],true),(0x101010101010101,4,[3,4,5],false),(0xc0c0c0c0c0c0c0c,5,[4,0,5,3],false),(0x1010101010101010,4,[4,5,3],true),(0xc0c0c0c0c0c0c0c0,5,[3,4,5,0],true),(0xcc00cc00cc00cc,6,[0,5,2,4],false),(0x11111111,4,[4,3,2],false),(0xcccccccc,6,[4,0,3,2],false),(0xf000f000f000f,5,[0,1,4,5],false),(0xf000f000f000f0,5,[4,5,0,1],true),(0x500050005000500,3,[4,5,1],false),(0xf0f00000f0f0,5,[3,1,0,5],true),(0xf0f00000f0f0000,5,[5,1,3,0],true),(0xf0f0f0f0,7,[1,3,0,4],true),(0xf0f0f0f000000000,5,[1,3,4,0],true),(0xff0000ffff0000ff,7,[0,5,2,3,1],false),(0xff00ff,5,[0,1,4,2],false),(0xffff0000,5,[2,1,3,0],true),(0xf0f000000000000,4,[0,3,1],false)]
theorem n115_Z_ok : ∀ s ∈ n115_Z, SliceProp true n115_R n115_T s := by
  simp only [n115_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n115_s0
  · exact n115_s1
  · exact n115_s2
  · exact n115_s3
  · exact n115_s4
  · exact n115_s5
  · exact n115_s6
  · exact n115_s7
  · exact n115_s8
  · exact n115_s9
  · exact n115_s10
  · exact n115_s11
  · exact n115_s12
  · exact n115_s13
  · exact n115_s14
  · exact n115_s15
  · exact n115_s16
  · exact n115_s17
  · exact n115_s18
  · exact n115_s19
  · exact n115_s20
  · exact n115_s21
  · exact n115_s22
  · exact n115_s23
  · exact n115_s24
  · exact n115_s25
  · exact n115_s26
  · exact n115_s27
  · exact n115_s28
  · exact n115_s29
  · exact n115_s30
  · exact n115_s31
  · exact n115_s32
  · exact n115_s33
  · exact n115_s34
  · exact n115_s35
  · exact n115_s36
  · exact n115_s37
  · exact n115_s38
  · exact n115_s39
  · exact n115_s40
def n115_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(8,[]),(21,[]),(7,[]),(19,[]),(17,[]),(32,[]),(26,[]),(24,[]),(31,[]),(2,[(0,0,4)]),(2,[(2,0,4)]),(2,[(1,1,4)]),(2,[(3,1,4)]),(2,[(2,0,1)]),(33,[]),(39,[]),(5,[]),(2,[]),(37,[]),(13,[]),(0,[]),(3,[]),(29,[]),(1,[]),(35,[]),(9,[(1,0,3)]),(9,[(2,0,3)]),(10,[]),(14,[]),(2,[(0,0,4),(1,1,5)]),(29,[(1,1,2)]),(3,[(0,0,1)]),(31,[(0,2,3)]),(0,[(2,3,4)]),(38,[(0,0,1)]),(30,[(0,0,1)]),(20,[(2,1,2)]),(26,[(1,0,3)]),(14,[(1,0,1)]),(20,[(1,0,1),(2,1,2)]),(25,[(0,1,2),(1,0,3)]),(31,[(1,0,1),(0,2,3)]),(31,[(0,2,3),(1,0,1)]),(7,[(1,1,2)]),(31,[(0,2,3),(3,0,1)]),(10,[(2,1,3)]),(14,[(2,0,1)]),(0,[(1,0,3),(2,3,4)]),(7,[(1,0,3)]),(25,[]),(22,[]),(13,[(1,0,1)]),(11,[(1,2,3)]),(18,[]),(13,[(1,0,1),(1,2,3)]),(5,[(1,1,3),(0,0,4)]),(39,[(1,2,3),(0,1,4)]),(33,[(1,0,2),(0,1,4)]),(35,[(0,0,2),(1,1,4)]),(27,[]),(2,[(1,1,4),(0,0,5)]),(12,[]),(27,[(1,1,2)]),(19,[(1,2,3)]),(20,[(2,0,1)]),(20,[(1,0,1)]),(25,[(1,0,1)]),(13,[(1,2,3),(1,0,1)]),(27,[(1,1,2),(1,1,3)]),(29,[(2,0,2),(1,1,2)]),(24,[(1,1,3)]),(23,[]),(0,[(2,0,3)]),(0,[(1,0,3)]),(28,[]),(27,[(1,1,3)]),(1,[(1,1,3)]),(27,[(3,1,3)]),(35,[(0,0,2)]),(20,[]),(12,[(0,0,3)]),(26,[(1,1,2)]),(1,[(3,1,3)]),(39,[(0,1,3)]),(2,[(1,1,2),(0,0,4)]),(2,[(0,0,4),(1,1,2)]),(33,[(0,1,2)]),(13,[(1,1,2),(1,2,3)]),(13,[(1,2,3),(1,1,2)]),(5,[(2,0,3)]),(27,[(1,1,3),(1,1,2)]),(18,[(1,0,1)]),(33,[(2,1,2)]),(37,[(0,0,4),(1,1,2)]),(35,[(3,1,3),(0,0,2)]),(29,[(2,0,2)]),(2,[(1,2,3),(0,0,4)]),(2,[(0,0,4),(1,2,3)]),(2,[(0,0,4),(3,2,3)]),(27,[(3,1,2)]),(19,[(2,2,3)]),(7,[(2,1,2)]),(34,[(0,1,3)]),(18,[(3,0,1)]),(37,[(3,1,2),(0,0,4)]),(40,[(0,0,2)]),(29,[(1,0,2)]),(16,[]),(35,[(0,0,2),(3,1,3)]),(37,[(0,0,4)]),(36,[(0,0,3)]),(2,[(2,0,4),(1,1,5)]),(11,[]),(15,[]),(39,[(2,1,3),(1,2,4)]),(13,[(1,1,2)]),(11,[(1,0,3)]),(22,[(1,1,2)]),(35,[(2,0,2),(1,1,4)]),(29,[(2,1,2)]),(35,[(3,1,2),(2,0,4)]),(13,[(1,2,3)]),(26,[(3,0,3)]),(15,[(1,1,3)]),(31,[(3,2,3)]),(7,[(3,0,3)]),(15,[(3,1,3)]),(35,[(2,0,2)]),(34,[(2,1,3)]),(2,[(2,0,4),(1,1,2)]),(39,[(2,1,3)]),(40,[(3,0,2)]),(13,[(3,1,2)]),(35,[(3,1,3),(2,0,2)]),(11,[(2,0,3)]),(37,[(3,0,4)]),(22,[(3,1,2)]),(13,[(3,1,2),(1,2,3)]),(36,[(2,0,3)]),(38,[(3,0,1)]),(13,[(3,1,3)]),(6,[]),(35,[(1,1,2),(0,0,4)]),(36,[(1,1,3),(0,0,4)]),(34,[(1,2,3),(0,1,4)]),(13,[(1,0,2)]),(11,[(1,0,2)]),(13,[(1,0,2),(3,1,4)]),(40,[(1,0,1),(0,2,3)]),(22,[(1,0,2)]),(13,[(3,0,2),(1,1,4)]),(13,[(3,0,2)]),(11,[(2,0,2)]),(22,[(3,0,2)]),(13,[(3,0,2),(1,2,3)]),(13,[(1,1,2),(3,0,4)]),(11,[(1,0,3),(3,2,4)]),(13,[(3,1,2),(1,0,4)]),(11,[(2,0,3),(1,2,4)]),(35,[(1,1,2)]),(39,[(1,2,3)]),(40,[(1,0,1)]),(39,[(3,2,3)]),(33,[(1,0,2)]),(38,[]),(31,[(1,0,1)]),(5,[(1,1,3)]),(36,[(1,1,3)]),(6,[(1,1,3)]),(35,[(3,1,2)]),(6,[(3,1,3)]),(2,[(3,1,4),(2,0,5)]),(15,[(1,1,2)]),(15,[(1,1,2),(1,1,3)]),(25,[(3,0,1)]),(24,[(2,1,3)]),(30,[(3,0,1)]),(15,[(3,1,2)]),(29,[(2,1,2),(1,0,2)]),(33,[(3,0,2)]),(15,[(1,1,3),(1,1,2)]),(31,[(3,0,1)]),(2,[(1,2,3),(3,1,4)]),(2,[(3,1,4),(1,2,3)]),(2,[(3,1,4),(3,2,3)]),(30,[]),(34,[(3,2,3)]),(37,[(3,1,2),(2,0,3)]),(40,[(2,0,1)]),(37,[(2,0,3)]),(36,[(3,1,3)]),(13,[(0,0,1)]),(34,[]),(26,[(3,0,1)]),(40,[]),(26,[(1,0,2)]),(2,[(1,2,3),(2,0,1)]),(35,[(2,0,1)]),(36,[]),(35,[(1,0,1)]),(13,[(2,0,1)]),(13,[(2,0,1),(1,2,3)]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,1),(3,2,3)]),(6,[(3,1,2)]),(13,[(3,0,1)]),(37,[(1,1,2)]),(37,[(1,1,3)]),(35,[(0,0,3),(1,1,4)]),(35,[(0,0,3)]),(13,[(0,0,2)]),(35,[(3,0,3)]),(2,[(2,0,2),(1,1,5)]),(2,[(2,0,2)]),(13,[(2,0,2)]),(35,[(3,1,3)]),(37,[(3,1,4)]),(5,[(3,1,2)]),(13,[(0,1,2)]),(2,[(1,1,2)]),(2,[(1,1,2),(1,2,3)]),(2,[(1,2,3),(1,1,2)]),(13,[(2,1,2)]),(37,[(1,1,2),(1,1,3)]),(37,[(1,1,3),(1,1,2)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(37,[(3,1,2)]),(29,[(0,0,2)]),(5,[(1,1,2)]),(36,[(1,1,2)]),(35,[(3,1,3),(2,0,4)]),(36,[(3,1,2)])]
def n115_t : Tabs := (n115_C.map (mkCut true n115_Z),[],[[]],[4,5,6,16,17,18,19,23,24,25,26,27,28,29,32,33,34,35,36,37,38,39,40,41,44,45,51,55,56,57,60,61],[0,1,2,3,7,8,9,10,11,12,13,14,15,20,21,22,30,31,42,43,46,47,48,49,50,52,53,54,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_tp : TabsP true n115_R n115_T n115_t :=
  mkTabsP (cutsGood n115_Z_ok (by decide +kernel)) (by decide +kernel)
def n115_PM : List Nat := [16,32,64,0x10000,0x20000,0x40000,0x80000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x8000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def n115_QM : List Nat := [1,2,4,8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x40000000,0x80000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n115_C16 := toC16 n115_t.cuts
def n115_K16 := toC16 (n115_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_cfg : DagCfg true n115_R n115_T n115_E n115_t 234 234 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n115_PM n115_QM n115_C16 n115_K16 := mkDagCfg n115_B n115_tp (by decide +kernel)
def n115_d3_0 : List (List Nat) := [[w59,w196,w231,w235],[w133,w196,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l3_0 : LevelN true n115_T 3 n115_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n115_cfg (LevelN_nil true n115_T 2) rfl rfl (by decide +kernel)
def n115_d3 : List (List Nat) := n115_d3_0
theorem n115_l3 : LevelN true n115_T 3 n115_d3 := n115_l3_0
def n115_x3 := toC16 n115_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len3 : 2 = n115_d3.length := by decide +kernel
def n115_d4_0 : List (List Nat) := [[w59,w196,w211,w222,w231],[w126,w196,w221,w231,w235],[w6,w126,w196,w211,w231],[w133,w196,w211,w222,w231],[w126,w196,w211,w225,w231],[w17,w126,w196,w231,w235],[w60,w196,w211,w231,w235],[w60,w196,w211,w231],[w59,w160,w196,w222,w235],[w4,w59,w160,w196,w222],[w133,w160,w196,w222,w235],[w4,w133,w160,w196,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l4_0 : LevelN true n115_T 4 n115_d4_0 :=
  levelStep_fast (nl := 2) (nx := n115_x3) (hintWords 256 8 [0x2cebeb2729ea28ea,0xebea2a2a2b2b2c]) n115_cfg n115_l3 n115_len3 rfl (by decide +kernel)
def n115_d4_1 : List (List Nat) := [[w4,w60,w160,w196,w211],[w135,w180,w194,w231,w235],[w135,w145,w180,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l4_1 : LevelN true n115_T 4 n115_d4_1 :=
  levelStep_fast (nl := 2) (nx := n115_x3) (hintWords 2 64 []) n115_cfg n115_l3 n115_len3 rfl (by decide +kernel)
def n115_d4 : List (List Nat) := (n115_d4_0 ++ n115_d4_1)
theorem n115_l4 : LevelN true n115_T 4 n115_d4 := (LevelN_append n115_l4_0 n115_l4_1)
def n115_x4 := toC16 n115_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len4 : 15 = n115_d4.length := by decide +kernel
def n115_d5_0 : List (List Nat) := [[w126,w196,w211,w221,w222,w231],[w17,w126,w196,w211,w222,w231],[w126,w196,w211,w231,w235],[w59,w160,w196,w211,w222],[w126,w160,w196,w221,w222,w235],[w4,w126,w160,w196,w221,w222],[w6,w126,w160,w196,w211,w222],[w133,w160,w196,w211,w222],[w126,w160,w196,w211,w222,w225],[w17,w126,w160,w196,w222,w235],[w4,w17,w126,w160,w196,w222],[w126,w160,w196,w210,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l5_0 : LevelN true n115_T 5 n115_d5_0 :=
  levelStep_fast (nl := 15) (nx := n115_x4) (hintWords 256 8 [0x23eeedec23ebea28,0x2b2b2b2b252aef27,0x2aefebf1f02b2b2b,0x2b232d2b2b27272a,0xf2000006ea000006,0xecf32823ebf228f3,0x6ed000600310000,0xf5f41d001d000000,0xf523eff4ee]) n115_cfg n115_l4 n115_len4 rfl (by decide +kernel)
def n115_d5_1 : List (List Nat) := [[w16,w126,w160,w196,w211,w222],[w60,w160,w196,w211,w222,w235],[w60,w160,w196,w211,w222],[w4,w126,w160,w196,w211,w235],[w141,w180,w196,w221,w231,w235],[w6,w141,w180,w196,w211,w231],[w141,w180,w196,w211,w225,w231],[w17,w141,w180,w196,w231,w235],[w140,w180,w196,w211,w231,w235],[w27,w141,w196,w211,w231,w235],[w27,w140,w160,w196,w211,w222],[w60,w87,w180,w211,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l5_1 : LevelN true n115_T 5 n115_d5_1 :=
  levelStep_fast (nl := 15) (nx := n115_x4) (hintWords 256 8 [0x303f6f021000626,0xf6232a23f1232a,0xee40ec234140ebf6,0x4643272b3aef4238,0xf021]) n115_cfg n115_l4 n115_len4 rfl (by decide +kernel)
def n115_d5_2 : List (List Nat) := [[w60,w87,w180,w211,w231],[w4,w60,w87,w160,w180,w211],[w24,w87,w140,w180,w231,w235],[w4,w25,w135,w160,w180,w222],[w135,w160,w180,w194,w222,w235],[w4,w56,w135,w160,w180,w222],[w135,w145,w160,w180,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l5_2 : LevelN true n115_T 5 n115_d5_2 :=
  levelStep_fast (nl := 15) (nx := n115_x4) (hintWords 256 8 [0x2a2a2af12a432b2b,0xf8f7f62a2a2a]) n115_cfg n115_l4 n115_len4 rfl (by decide +kernel)
def n115_d5 : List (List Nat) := (n115_d5_0 ++ (n115_d5_1 ++ n115_d5_2))
theorem n115_l5 : LevelN true n115_T 5 n115_d5 := (LevelN_append n115_l5_0 (LevelN_append n115_l5_1 n115_l5_2))
def n115_x5 := toC16 n115_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len5 : 31 = n115_d5.length := by decide +kernel
def n115_d6_0 : List (List Nat) := [[w126,w196,w211,w222,w231],[w2,w126,w196,w211,w222],[w126,w160,w196,w211,w221,w222],[w17,w126,w160,w196,w211,w222],[w126,w160,w196,w211,w222,w234],[w126,w160,w196,w211,w222,w235],[w4,w126,w160,w196,w211,w222],[w135,w160,w180,w196,w211,w222,w235],[w4,w135,w160,w180,w196,w211,w222],[w141,w180,w196,w211,w221,w222,w231],[w17,w141,w180,w196,w211,w222,w231],[w141,w180,w196,w211,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_0 : LevelN true n115_T 6 n115_d6_0 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 256 8 [0x2121212121252121,0x2621212121212121,0x23eb27ea27212126,0x2621212327232323,0x2323ec2323212126,0x2123212126262123,0x606060621062306,0x2321212124062406,0x2321232123212e23,0x623062f062f2321,0x1d232323230623,0x6000006ed001d30,0x1d0006ea,0xf00023efee001d,0x6000600f11d00,0x1d2300f2001d0000,0x6eb000600,0x230023f4f31d001d,0x600000606232500,0x2300001d,0x25230023f60000f5,0x2321232123212323,0x62b23ec232bf8f7,0x1d001df3ee260626,0x23232323f9232300,0x26260621232321f9,0xf923231d00001d06,0x2323232323252323,0x232323f923f4ef23,0x1d36040021370132,0x2339000038000400,0xfa41263240ea3a04,0xeb23fc423226fb23,0x2b43ec2b43fd273a,0xfe37372a40404440,0x453737454502021f,0x3727274444fdfaff,0x637232337]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6_1 : List (List Nat) := [[w141,w160,w180,w196,w221,w222,w235],[w4,w141,w160,w180,w196,w221,w222],[w6,w141,w160,w180,w196,w211,w222],[w141,w160,w180,w196,w211,w222,w225],[w17,w141,w160,w180,w196,w222,w235],[w4,w17,w141,w160,w180,w196,w222],[w141,w160,w180,w196,w210,w211,w222],[w16,w141,w160,w180,w196,w211,w222],[w140,w160,w180,w196,w211,w222,w235],[w27,w141,w160,w196,w211,w222,w235],[w27,w141,w160,w196,w211,w222],[w4,w141,w160,w180,w196,w211,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_1 : LevelN true n115_T 6 n115_d6_1 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 512 7 [0x11de2320be808ee,0x3f070f27d811e005,0x3d084237e8d9e642,0x3d80006130e9ea3a,0x136001d7f0044604,0x7f91a0021,0x1180000000006432,0x23e40006]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6_2 : List (List Nat) := [[w87,w126,w180,w211,w231,w235],[w60,w87,w160,w180,w211,w222,w235],[w60,w87,w160,w180,w211,w222],[w4,w87,w126,w160,w180,w211,w235],[w87,w141,w180,w220,w231,w235],[w87,w141,w180,w211,w226,w231],[w24,w87,w141,w180,w231,w235],[w87,w140,w180,w211,w231,w235],[w27,w87,w141,w180,w211,w231,w235],[w87,w130,w160,w180,w211,w222,w226],[w24,w87,w130,w160,w180,w222,w235],[w24,w87,w140,w160,w180,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_2 : LevelN true n115_T 6 n115_d6_2 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 512 7 [0xa88640151005440,0xa85443218a854ec,0xac562b158aca452,0xac562b81404562b,0x185623168ac562b,0x4020181c05ee21,0xa846237c08c9a03,0x206231508e0423,0x1148a402040df204,0x100562b2c1608440,0x100ae4020160b040,0x100805920100b058,0x804022d9680440,0x8040201008562b,0x15cae57208080440,0x10046572b95c8040,0xac56572b9148a40,0x8ae5730410ae57,0x8040201009fc02,0x1480402158ac0402,0x84e02014108002,0x1480402011000402,0x15c80607f900ae43,0x20857]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6_3 : List (List Nat) := [[w89,w141,w160,w180,w211,w222],[w27,w87,w140,w160,w180,w211,w222],[w4,w141,w160,w190,w220,w222],[w141,w160,w181,w190,w211,w222],[w25,w135,w160,w180,w211,w222],[w4,w135,w160,w180,w218,w222],[w135,w160,w180,w194,w211,w222],[w55,w135,w160,w180,w211,w222,w233],[w55,w135,w160,w180,w222,w235],[w24,w135,w160,w180,w211,w222,w228],[w56,w135,w160,w180,w211,w222],[w4,w135,w160,w180,w220,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_3 : LevelN true n115_T 6 n115_d6_3 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 512 7 [0x1500223000000201,0x8e0021118080467,0x1cc0804021cce676,0x6398006473,0x420000800fc00,0x100000000180006,0x72001c0000800,0x1000064a0000c01,0xe47296828103a00,0xe472041d0100804,0x840200020e60a04,0x180000030040000,0xe8003a000000c97,0x70001c8000800,0x1118e06d06,0xe47236830100823,0x26d343a020c80836,0x4638020e8749a,0x9802000012c0001,0x44200000040c01,0xe40238008100204,0x40801000000206,0x84430702275381d,0xe60e04020100839,0x41c8107439]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6_4 : List (List Nat) := [[w135,w145,w160,w180,w211,w222],[w24,w135,w160,w180,w222,w235],[w57,w135,w160,w180,w211,w222],[w27,w135,w160,w180,w211,w222],[w135,w136,w160,w180,w211,w222],[w135,w160,w180,w181,w211,w222],[w132,w141,w180,w211,w231,w235],[w4,w132,w141,w160,w180,w211,w235],[w18,w141,w180,w220,w231,w235],[w18,w141,w180,w211,w226,w231],[w18,w24,w141,w180,w231,w235],[w18,w27,w141,w180,w211,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_4 : LevelN true n115_T 6 n115_d6_4 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 512 7 [0x18023a000000000,0x40000108044c01,0xe00239008100221,0xda10368427d3c01,0xac08361c8e40804,0xe8082115a251489,0x180226008040204,0x40801108000001,0x47039008e00204,0xcc7001020049a01,0x180032000040033,0x800000000c00,0x8c0021000e00004,0x800030cc0006,0x472011c0040238,0x840226008187001,0x408011c8040000,0xc87239008100239,0xc00030040000,0xe40000030e40c00,0x8001c8e00000,0x1000402000100021,0x10cf02c1610c8640,0x10c8643572b88643,0x11406b021a315e43,0x29966a65310080ae,0x1014ca6202994ca6,0x2d40440201014c40,0x80402010094c02,0x2b88a02011000402,0x2988040532988040,0x2994ca6532956ca6,0x10080a6]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6_5 : List (List Nat) := [[w60,w109,w141,w180,w211,w231,w235],[w60,w109,w141,w180,w211,w231],[w4,w60,w109,w141,w160,w180,w211],[w24,w109,w140,w141,w180,w231,w235],[w109,w141,w180,w203,w211,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l6_5 : LevelN true n115_T 6 n115_d6_5 :=
  levelStep_fast (nl := 31) (nx := n115_x5) (hintWords 512 7 [0x2994c402040480a6,0x2994c4321c088643,0x2994ca6532994ca6,0x2941206a6]) n115_cfg n115_l5 n115_len5 rfl (by decide +kernel)
def n115_d6 : List (List Nat) := ((n115_d6_0 ++ (n115_d6_1 ++ n115_d6_2)) ++ (n115_d6_3 ++ (n115_d6_4 ++ n115_d6_5)))
theorem n115_l6 : LevelN true n115_T 6 n115_d6 := (LevelN_append (LevelN_append n115_l6_0 (LevelN_append n115_l6_1 n115_l6_2)) (LevelN_append n115_l6_3 (LevelN_append n115_l6_4 n115_l6_5)))
def n115_x6 := toC16 n115_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len6 : 65 = n115_d6.length := by decide +kernel
def n115_d7_0 : List (List Nat) := [[w126,w160,w196,w211,w222],[w135,w160,w180,w196,w211,w222],[w141,w180,w196,w211,w222,w231],[w2,w141,w180,w196,w211,w222],[w141,w160,w180,w196,w211,w221,w222],[w17,w141,w160,w180,w196,w211,w222],[w141,w160,w180,w196,w211,w222,w234],[w141,w160,w180,w196,w211,w222,w235],[w4,w141,w160,w180,w196,w211,w222],[w87,w126,w180,w211,w222,w231],[w2,w87,w126,w180,w211,w222],[w87,w126,w160,w180,w211,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_0 : LevelN true n115_T 7 n115_d7_0 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x88401d108844221,0x844621100844021,0x844821120843a23,0x3ac48ea1088c4224,0x3b846ed0ebb03a21,0x1846f07788c461d,0x804232108044201,0x844201108046400,0xc80232008c80232,0xcc0c06000000c01,0x184206198004200,0x186821030840c21,0x4232190004235,0x740021000840021,0xd800040e8100036,0x661d198004623,0xc84223793c44623,0x844c3219099d421,0xcc64261e8d07a32,0xc84c32130c84226,0x984c1e130986426,0xfc423e1f0f83c26,0x844621118847e21,0x3cc4e1e108984c1e,0x9c4e3b1388de827,0x783c26130783c23,0x7876231dbd47623,0x183c3b0f0784c26,0x180c060311c0c47,0x187606030180c06,0x8c90230f0783c3b,0xbc4647240180ceb,0x11c6606030506a14,0x11c46471791c5e23,0x184648240188e2f,0xbc0c230308c0c23,0x185e06118185e06,0x3b00001118ec7623,0x4000040000,0x200000740001,0x19e606000000c1f,0x740049000000000,0x3d8001d000000000,0x7c00046f7,0x3a01000003e01,0x9400000180006,0x8c00f9000740000,0x200003b40001,0x19e800030000036,0x3a00000000000,0x1dc0000bedf41d,0x40000198000200,0x8c0001000003a00,0xc00000180c3b,0x1d258000000,0x1f800000000023,0x3bc461f00075fa00,0x8c080478810461f,0x7c023200875fc32,0x186e3b7a8ec6e1f,0x1309802010980c26,0x3fc0021000749821,0x3a000ebe9ed00,0xec462311c04463b,0x980c32008046501,0x744200000840c26,0xee0223118740000,0x3c866230fbc0461f,0x140a3b1d88c0833,0xee02237dbdc9c4e,0x847a21190844223,0x846421108844221,0xc8a2211088442ea,0x846451191446451,0x1c0e211081c0e21,0x844221108844207,0x1c4221108844221,0x844221108844207,0x1c4221108844221,0x8e0423118844207,0x844207038844623,0x180c06030184223,0x180c06030840c23,0x844221120184806,0x8c0c14118506406,0x3ac4648030186621,0x189006118184606,0x2010230308c0c48,0x8c42231088c4208,0x840c21030844621,0x8c4623118184206,0x8c9a04118104604,0x134004d2688c46ef,0x8446231188c9a00,0x41206231088c4223,0x1c0c2b11c08462b,0x8400211188c0e06,0x8c46238288c4600,0x20a23]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_1 : List (List Nat) := [[w4,w87,w126,w160,w180,w211,w222],[w87,w141,w180,w211,w220,w222,w231],[w24,w87,w141,w180,w211,w222,w231],[w87,w141,w180,w211,w231,w235],[w2,w87,w141,w180,w211,w220,w222],[w2,w24,w87,w141,w180,w211,w222],[w87,w139,w160,w180,w211,w220,w222],[w24,w87,w141,w160,w211,w220,w222],[w87,w141,w160,w180,w220,w222,w235],[w4,w87,w141,w160,w180,w220,w222],[w87,w141,w160,w180,w211,w222,w236],[w5,w87,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_1 : LevelN true n115_T 7 n115_d7_1 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x8c46210014ca600,0x42060381c0c21,0xcc47051188c4200,0x3c046530208c6623,0x8c46232994c4623,0x8c46231188c4623,0xfc80401188e0a23,0x154aa4201150043f,0x15058322a0c84221,0x15042562b01ca82c,0x84ac562a15ca821,0x1508054831508021,0x15004022b1500402,0x15c0457208080c06,0xc864571601c5857,0x8ae5410884a854,0x8ae4f2a15c0507,0x15c7e3f2e970ae02,0x15042572b8844257,0x420be572b95cbc21,0x100804003018ae57,0x88a50013d4a002,0x18404502b808a040,0x80402308080402,0x5ca443294088602,0x8c452291008057,0x8050921988a402,0x15c81062015c2e52,0x188c40201188c508,0x8c457850080445,0x89e63201888002,0x180402040080462,0x18ca062a0180c02,0x180c06010180406,0x18cc06031200c32,0x180c060319c0c08,0x804542a19c0c67,0x15c0c06010180406,0x1980c06010180c02,0x180c48190180c08,0x18a802010184606,0x180c06030180c68,0x2f97cd206,0,0x1800000300c001d,0x20000c54,0xa854020000800,0xa00000000054,0x1500000360000600,0x100805020000a06,0x10462321010984c,0x19e0c54338100804,0x10080410810da67,0x74080402010a804,0x1504221021500804,0x1389c04020100854,0x150a8541188c8454,0x1b000542a0140a54,0,0x40000190006400,0x2010080600,0x400020000002,0x40202000040200,0x402010080454,0xa02020144200,0x8c4602270100400,0x802000000402]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_2 : List (List Nat) := [[w24,w87,w130,w160,w180,w211,w222],[w24,w87,w141,w160,w180,w211,w222,w226],[w87,w141,w160,w180,w211,w222,w226],[w0,w87,w141,w160,w180,w211,w222],[w24,w87,w141,w160,w180,w211,w222,w235],[w24,w87,w141,w160,w180,w222,w235],[w4,w24,w87,w141,w160,w180,w222],[w87,w141,w160,w180,w209,w211,w222],[w15,w87,w141,w160,w180,w211,w222],[w87,w140,w160,w180,w211,w222,w235],[w27,w87,w141,w160,w180,w211,w222,w235],[w27,w87,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_2 : LevelN true n115_T 7 n115_d7_2 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0xc3a00000000000,0x30000c00,0x600042c0005,0xc57000000000,0x42cc005860140000,0x14be052b9500000,0x40201130b402,0x46423118040001,0x80507010080202,0x840000010080402,0x80a05028000400,0x805,0x3008000000,0x400010006432,0x1b00002000140000,0x5c0402000000000,0x14085730074464d,0x1500804861808241,0x13098040208c4654,0x420be57304344623,0x140a0510884ae5f,0x140a05028143a05,0x140a050297c0a21,0x14a80502814a805,0x17cae23118149c5d,0x2000288cba05,0x464010288c4601,0x144657028080e05,0x800,0xa02020140405,0xc000400c380204,0x1c0802190040204,0x808010100807,0x80404000000a00,0x8c4623118100805,0x8040200000ce54,0x8040201009fc02,0xc04171188c0402,0x80402014240402,0x8041d868100402,0x8080201008090f,0x84086d2685c0402,0x80004851821eff,0x40000000000000,0x180032190000003,0x800000000400,0x1b00021000080005,0x4000000,0x8000317c0002,2]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_3 : List (List Nat) := [[w4,w87,w141,w160,w180,w211,w235],[w87,w141,w160,w180,w181,w211,w222],[w141,w160,w190,w211,w220,w222],[w141,w160,w180,w190,w211,w222,w235],[w4,w141,w160,w180,w190,w211,w222],[w4,w67,w141,w160,w180,w220,w222],[w24,w67,w141,w160,w180,w222,w235],[w27,w67,w141,w160,w180,w211,w222],[w67,w141,w160,w180,w181,w211,w222],[w135,w141,w160,w180,w211,w222,w235],[w4,w135,w141,w160,w180,w211,w222],[w135,w160,w180,w211,w218,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_3 : LevelN true n115_T 7 n115_d7_3 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0xc0405028140a02,0x4140a0502c040805,0x80a05020080417,0xd800,0x6400190000000,0x80002018000200,0x62a0180000,0x100005010000005,0xc40c00010004200,0x106200000c40c1d,0x32020c40831,0x18621d189cc6204,0x100c04030180000,0x1d0e806030000006,0x10001d021ccea06,0x1000000e8000004,0x1008000e800e600,0x122004020100804,0x1e4f078000100004,0xcc66030200c6402,0x1ec0c04030cc667a,0x1f00804020100804,0x10001d00010007d,0x100804020cc0800,0x186403018cc0833,0x44400733e818f67b,0x330e9f4e600,0x1e0f004020d8661d,0x1fc0804198cc0a79,0x1008331b0122004,0x100804419f4fa33,0x1009103f810a804,0x100883021750683,0x17c08041b20d0604,0x175128a44974087c,0x1b0d80102174087d,0x1cd83200804d801,0x1b0086c361b0106c,0x7d36168d804,0x1b06633361680000,0xd80000168d804,0x1b0026c009b00111,0x20d85a009b00232,0x1b0d8834181cd86c,0x10d8832d1b0d883,0x10086c021b0fa6c,0x10023226810043b,0x7c4638482407001,0xe4080402010464d,0x46404190e47038,0x100204020100804,0x11c66333d0cc661f,0x10424c020980804,0x100804198109804,0xc80201198106604,0xe03e011c8cc6638,0x988e32190e46601,0xcc4233270848e26,0x147604020100836,0x8c7090480e06c53,0xe808041d08ca61f,0x13866331c8e07039,0x52233020106636,0x100232008c80232,0x40801020100832,0x2440232008e40836,0x100804020c92232,0x100801020046604,0xe52691490c92221,0x44204020100804,0x2547312020100204,0x10080402010721d,0x446040244c0804,0x4008cc0804]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_4 : List (List Nat) := [[w55,w135,w160,w180,w211,w222],[w135,w160,w180,w211,w222,w228],[w135,w160,w180,w211,w220,w222],[w24,w135,w160,w180,w211,w222],[w135,w160,w180,w211,w222,w233],[w135,w160,w180,w211,w222,w235],[w4,w135,w160,w180,w211,w222],[w4,w141,w160,w180,w200,w220,w222],[w24,w141,w160,w180,w200,w222,w235],[w27,w141,w160,w180,w200,w211,w222],[w141,w160,w180,w181,w200,w211,w222],[w132,w141,w180,w211,w222,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_4 : LevelN true n115_T 7 n115_d7_4 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x847433008100801,0xd84201198e84201,0xd874211b0d80314,0xcc02331b0d80236,0xc8023a008c84636,0x1002361d0046401,0x46401190106404,0x10083a1d260741d,0xe932984c0e9303a,0x762a1d1d010083a,0x106c3a8b010744b,0xc8023200a400238,0xc86601190046401,0x8c0233008cc7033,0x24070901c2407033,0xcc70331c0e12038,0xcc0221008cc7038,0xce2e234a88c4238,0xcc0221198cc7038,0xe07033258cc4201,0xcc0204008d86633,0x840c33198e00833,0x104200000840c21,0x100032020100804,0x752a398c0100800,0x100c06000000c39,0x800198180806,0x18e821030840c04,0x100804108104275,0x42041b0000800,0x100804020100021,0x4604024640804,0xd80004000cc0804,0x64361b0023436,0xcc0c21000840c33,0x4221108100800,0x8c6c33000cc6c36,0x21030844206,0x45c463a020107421,0x180c0000018461d,0x190a21030840c04,0x100800108844287,0xe80021000840821,0x840c041b0ea3604,0x744200000840c21,0xcc703819c543a95,0xcc6600198006433,0x840c06000000c23,0xcc0c33108184206,0xcc0021000cc0c21,0x840021000844206,0x6600108846621,0xcc66381c0cc6623,0x106633000100036,0xe120901c0844221,0x10080411935e223,0xe470381cc580804,0x100804020106404,0x1008901c240711c,0x1e866331c0e00804,0x106604198e06638,0x100821020100804,0xe070398d8100804,0x100804020840839,0x100833020123a04,0xcc0804020100804,0xcc711e1c8cc7004,0xe04238198e06439,0x47c72211c0cc7021,0xd86639108e46638,0xe120901c0100804,0x44c083a1194de423,0xe470381c8d87404,0x100838480e12038,0xe06638198e07090,0xe46c3a02464083a,0x1008331c8e47038,0x100809048cc0804,0x464084e0201008a1,0x29008a350a840804,0x2854204020114204,0x10091b021300836,0x114aa644a2912a6,0x8a4020100809,0x180006000c80001,0,0x2400a7000100004,0x11d001314a00,0x30cc0006,0x400001929c0004,0xc000047c004e,0xca1030000006,0x29c0000508000000,0x1000a1000000000,0xf85800020001200,0xb06632380b0fa3e,0xb05832160c85832,0x1ec58ac560b05832,0xc86478161f5582c,0xb0642c190b0642c,0xb0f62c561ec5832,0x230faad3eab4faac,0x1f4f67b561f5187d,0x1e51879901e518ac,0x2b090ac561ecf6ac]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_5 : List (List Nat) := [[w2,w132,w141,w180,w211,w222],[w132,w141,w160,w180,w211,w222,w235],[w4,w132,w141,w160,w180,w211,w222],[w18,w141,w180,w211,w220,w222,w231],[w18,w24,w141,w180,w211,w222,w231],[w18,w141,w180,w211,w231,w235],[w2,w18,w141,w180,w211,w220,w222],[w2,w18,w24,w141,w180,w211,w222],[w18,w24,w141,w160,w211,w220,w222],[w18,w141,w160,w180,w220,w222,w235],[w4,w18,w141,w160,w180,w220,w222],[w18,w141,w160,w180,w211,w222,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_5 : LevelN true n115_T 7 n115_d7_5 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x198ccb019198ccb0,0x121608c582c560b0,0x120ccac562b090b0,0x19866320a1986448,0xc8cc32330c8cc32,0x19890323c1986466,0xc8cc32330c8cc32,0x23118b2462c91866,0x918793ca31188c,0xc6403190100802,0x10c0632018c89a78,0x2c0f6b0219e64079,0x1f0fa7c3e9f0f87b,0x1e5188c464851879,0xc64320180c6521,0x1f5607b3dac06403,0x1e6428c461f4fe7f,0x1e4a678020cc0a05,0x230f321461fcfe79,0x95aa3201015a3f,0x2566090485004a3,0x2412091628c5832,0x2412a304a8c1209,0x1014722519001209,0x804095180804a3,0x2d00414010180c09,0x2568ad049715a3f,0x254632160b16809,0xa46025a28c1209,0x24040204a9546b4,0x241209518241209,0x1968b4922956809,0x4808602219400406,0x2d00440011008040,0x96e02010096e02,0x2988678530080402,0x970b85a10080b4,0x1e0040221ae17002,0x29a48b42048880a6,0x94cb85300804b8,0x10004025c2d24a02,0x9700252ae480b8,0x180406010097002,0x180c06590181206,0x2940c06010180406,0x197606330180c32,0x28d7606048180c06,0x80c020300804a3,0x180406010240c06,0x180c06030196406,0x240c06030c80c66,0x180c06518080406,0x1c80000002954abc,0x31000000000,0x140ca3018000005,0x10087c260140800,0x48946a652acce404,0x100809022954cbb,0x1008040228c0804,0x2f54604518100809,0x138080451a8c1209,0x28d46a559810087f,0xf80051a8c0a05,0x6400000000000,0x2010080600,0x400020000002]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_6 : List (List Nat) := [[w5,w18,w141,w160,w180,w211,w222],[w18,w24,w141,w160,w180,w211,w222,w226],[w18,w141,w160,w180,w211,w222,w226],[w0,w18,w141,w160,w180,w211,w222],[w18,w24,w141,w160,w180,w211,w222,w235],[w18,w24,w141,w160,w180,w222,w235],[w4,w18,w24,w141,w160,w180,w222],[w18,w27,w141,w160,w180,w211,w222,w235],[w18,w27,w141,w160,w180,w211,w222],[w4,w18,w141,w160,w180,w211,w235],[w18,w141,w160,w180,w181,w211,w222],[w2,w58,w109,w141,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_6 : LevelN true n115_T 7 n115_d7_6 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x80602000080400,0x4020100804a3,0xa02020141200,0x80404011fc0400,0x28c0000020080000,0x8f80202a940ab4,0x864020000800a7,0x80523010080602,0x240000010080402,0x80a05028000400,0x805,0x800320000c0000,0xa00000000400,0x80400001fc0002,0x10f84c0281168a5,0x28d4604021c8e404,0x2994b2452a994aa5,0x140a05028141209,0x140a05028141205,0x2900a7f02a940a09,0x2d14605028154605,0x925048114aa5,0x1f00000000000002,0x6400018000000,0x100000000080006,0x81200010000a00,0x80004000194a00,0xc0405028140a02,0x140a04020164205,0x1fc0002,0x32528000000,0x180000010000403,0x5000000ca3,0x1200020000a02,0x2e81e025d0080002,0x8ca6501024120f,0x180c6619198cc06,0x400402080241208,0x24640f529a0d048,0x3d4a09]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_7 : List (List Nat) := [[w58,w109,w141,w160,w180,w222,w235],[w109,w141,w180,w211,w227,w231],[w109,w126,w141,w180,w211,w231,w235],[w60,w109,w141,w160,w180,w211,w222,w235],[w60,w109,w141,w160,w180,w211,w222],[w4,w109,w126,w141,w160,w180,w211,w235],[w20,w109,w141,w180,w211,w231,w235],[w4,w20,w109,w141,w160,w180,w211,w235],[w109,w141,w180,w202,w211,w222,w231],[w2,w109,w141,w180,w202,w211,w222],[w109,w141,w160,w180,w202,w211,w222,w235],[w109,w141,w180,w211,w229,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_7 : LevelN true n115_T 7 n115_d7_7 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x1814a0f080400804,0x3d4c32192946c36,0x2412c2612994a0f,0xcc04c4190080a05,0x241202048240433,0x80402198086602,0x240402010240402,0xc98832620258809,0x2588c40100822c4,0x24120904b100402,0x241209010081209,0x1000411048240402,0x240402049002202,0x81002010081202,0x100a0a6011014c40,0x2994c4321c088643,0x298a45262a994ca6,0x3c1ea62010080a6,0x94ca65300804a6,0x298a527932980440,0x2994ca653298a4a6,0x214ca55b2994ca6,0x2512681824080f,0xc80201000000201,0x10101c0e02,0x81205020100a03,0x180c104301341205,0x49d4aa652a954aa5,0x140803942954ca5,0x88728010140905,0x29804402010c8050,0x3c804007948a4a6,0x804436280804c5,0x32d96436510c8645,0x10d96cb53148a4a6,0x32d96cb659148a17,0x100a000332d4acc,0xc86432138c86432,0xc81e0f200088002,0x3c1e2c200b02032,0x1c1e0f6783d9ecf,0x400402080b08040,0x181e0f07808040f,0x3c0c06010180406,0x1200c06030185e06,0x3040c32030080c02,0x181e06031980c06,0x80410031940c08,0x1000136803c9a06,0x1486402000080013,0x86633010cc6602,0x81e02080086632,0x80411010080402,0x3ca432290c82202,0x1480402089482052,0x3c2252010082252,0x4404020883c2010,0x442211010082211,0x82240088088002,0x80402088082202,8]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_8 : List (List Nat) := [[w54,w109,w160,w180,w211,w222],[w27,w109,w138,w141,w160,w180,w211,w222],[w109,w141,w180,w183,w211,w222,w231],[w2,w109,w141,w180,w183,w211,w222],[w109,w141,w180,w211,w231,w232],[w109,w141,w180,w220,w231,w235],[w109,w141,w180,w211,w214,w222],[w109,w141,w180,w211,w226,w231],[w24,w109,w141,w180,w231,w235],[w109,w140,w141,w180,w211,w231,w235],[w109,w141,w179,w180,w211,w231,w235],[w27,w109,w141,w180,w211,w231,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_8 : LevelN true n115_T 7 n115_d7_8 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x1c0e08028100805,0xc0a1d1e0f03a08,0x142010080400a04,0x140804028100a04,0x140a05028140818,0x1c1007040100a04,0x400e08028100805,0x1408040281d8208,0x140805080402010,0xc80605002940004,0x86427190c94a00,0xc864d56a9000440,0x101aad51633c580f,0xb012d56a9008040,0x9c0410080401240,0x35404026a8402202,0x80c02030188040,0x180c2f030400c06,0xc80c32030080c02,0x1940c06031980c06,0x80410031940c09,0xcc6602198fc0406,0x81209010241202,0x804090103c0410,0x240402010081202,0x3c2010078241209,0x441209010081209,0x241209048440402,0x240402048241209,0x81209010081209,0x440440010441202,0x81002010240440,0x1008040201020c40,0x1008040911008040,0x10080406e9008040,0x1ad4c40201008040,0x3748040201014c45,0x10080dd6ea994cdd,0x3754c40079008040,0x10080406ea994ca6,0x10080de201008040,0x1008040201008040,0xfc4e40201008040,0x2480096f9004e40,0x1008040201001209,0x401240049001209,0x241209049002040,0x241209081008010,0x241210080402009,0x241209678248040,0x241209048241209,0x1008010200248009,0x241209049008010,0xcc0433838088008,0x29a4602198cc0433,0x80402078082002,0x440402010440402,0x40200f5316cc0a6,0x44221101008220f,0x29820a6088440402,0x454c11010094ccf,0x100041108a980402,0x440402089002202,0x3801002010082202,0x3dc00f7003c8040,0x2994c0f709008040,0x42114a50783c1e0f,0x22880a6451011440,0x298800f07902488a,0x2988040201001e40,0x2994c0f07a988a60,0x298c040204a41e0f,0x1014c0f532994c0f,0x94c4020369b040,0xa1243011000440,0x804400890c8040,0x10080405310e54a6,0x100a411010082240,0x1002211201008617,0x442329201480402,0x448040200448027,0x1008040011008a40,0x2994c40201414c02,0x1488652531008040,0x10004022009d4ca6,0x3c80a6201008040,0x10080a65300804a6,0x1014ca6531008040,0x1008040532980402,0x10c04402000880a6,0x101b0020110ca452,0x44804020100800f,0x1021440530440402,0x1002211200464a40,0x45b040201008060,0x1002202200094c11,0x30448040]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7_9 : List (List Nat) := [[w2,w24,w109,w130,w141,w180,w211,w222],[w109,w130,w141,w160,w180,w211,w222,w226],[w24,w109,w130,w141,w160,w180,w222,w235],[w24,w109,w140,w141,w160,w180,w222,w235],[w109,w141,w160,w180,w203,w211,w222,w235],[w27,w109,w140,w141,w160,w180,w211,w222],[w27,w109,w127,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l7_9 : LevelN true n115_T 7 n115_d7_9 :=
  levelStep_fast (nl := 65) (nx := n115_x6) (hintWords 512 7 [0x40050b030180c66,0x3cc032080080210,0x3b2a94c341f0c,0x14a0000008001d,0x54a00878c82e09,0]) n115_cfg n115_l6 n115_len6 rfl (by decide +kernel)
def n115_d7 : List (List Nat) := (((n115_d7_0 ++ n115_d7_1) ++ (n115_d7_2 ++ (n115_d7_3 ++ n115_d7_4))) ++ ((n115_d7_5 ++ n115_d7_6) ++ (n115_d7_7 ++ (n115_d7_8 ++ n115_d7_9))))
theorem n115_l7 : LevelN true n115_T 7 n115_d7 := (LevelN_append (LevelN_append (LevelN_append n115_l7_0 n115_l7_1) (LevelN_append n115_l7_2 (LevelN_append n115_l7_3 n115_l7_4))) (LevelN_append (LevelN_append n115_l7_5 n115_l7_6) (LevelN_append n115_l7_7 (LevelN_append n115_l7_8 n115_l7_9))))
def n115_x7 := toC16 n115_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len7 : 115 = n115_d7.length := by decide +kernel
def n115_d8_0 : List (List Nat) := [[w141,w160,w180,w196,w211,w222],[w87,w126,w160,w180,w211,w222],[w51,w87,w160,w180,w211,w222],[w87,w141,w180,w211,w222,w231],[w2,w87,w141,w180,w211,w222],[w87,w141,w160,w180,w211,w220,w222],[w24,w87,w141,w160,w180,w211,w222],[w87,w141,w160,w180,w211,w222,w233],[w87,w141,w160,w180,w211,w222,w235],[w4,w87,w141,w160,w180,w211,w222],[w141,w160,w180,w190,w211,w222],[w67,w141,w160,w180,w211,w220,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_0 : LevelN true n115_T 8 n115_d8_0 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x80301d0f8783c1d,0x74401d0c0743aea,0x74281d0e851d614,0x7c3a1f0e87c3a20,0x743c3c0f074761d,0x78381e0e078381e,0x743ced1dbb03c3b,0x74781d1e0743018,0x3bc3aee0e8ec3a3c,0x3c9e23b1d875e01d,0xc828200a0c8423b,0xc84221190504220,0x8064ea100603a21,0xc830320c0c84021,0x8442211088c6418,0x8042201085c2e21,0x844221118844621,0x844621120844821,0x84402110bd048f3,0x3d446231088c4220,0x2006220b80c46f6,0x802e210b8200617,0xc46030b80c2e03,0x7406080181c0623,0xc4403108800620,0x1c10230185c0622,0x200e08038200e08,0x8042070b8202e07,0x8c4621118844021,0xf816141908c2e17,0x1407c3f280f9d850,0xf89e3e278f8a03e,0x3cc640a1f01c0e0a,0xc80e320b81c6407,0x280e071901c6407,0xfdee3f0501c0e07,0x28144f2793c9ef8,0x3e49e4f050280e07,0x280e070513c9e4f,0x1201048040289e0a,0x209e08040201008,0x28144f0413c104f,0x3b438480a050280a,0x70901c241903848,0x21e848279209e48,0x2090082405c1048,0x191f464041201048,0x13c9e4f2793c9efb,0x180004020109e4f,0xf0003c000000c00,0xc004a000100000,0x9400018009400,0x18ac5603150006a,0x74401d00000401d,0x61f8320e9ac0804,0xf0066b190000600,0xc540e9a8a817,0x18ce06020180c00,0x1c0c080001c0008,0x74a8fa033dcac06,0x1fa000e810781d,0x10001d00151fa3c,0x3fca8fe021503a1d,0x404a9000013ca804,0x9200018009e00,0xf0c0320000c0049,0xca041d018002e03,0x1c0007030200018,0x740a3c7e8001006,0x41401048193c001d,0x1800361b0d89e6d,0xf0003c000000c00,0x1040005000140000,0x740c572b818be00,0x1800a200e8000020,0x18be1d300740a1d,0x140c57028180000,0x14aefb033e0ae06,0x74dc6e373f4001d,0x160f06028003a00,0x80033198ccbf08,0xf0003c000000400,0x80050001a80000,0xa000018000400,0x8de6f011400003,0x744623000004623,0x8c04021185c3a6a,0x6000c08c6423,0x4171180c4632,0x8de02378080c00,0x200402278089e02,0x8c0e02040000e00,0x89e1d118004600,0x8c9e4f0013c001d,0x40001091188c0402,0x743a028508e0a00,0x80402010100804,0x89850013c4a002,0x8045028008a004,0x8a002018080402,0x8de6f011400403,0x5c2e170b85dea17,0x15004022a05c0804,0x806020c42c6417,0x1bc04170b80c2e32,0x8ce0202008de02,0x89e027c93cc402,0x200407010200462,0x41808fe021300e02,0x74985401008a907,0x1521b0c0e80a0002,0x109e04870089e4f,0xc0b0e278089e4f,0x14060528014a005,0xc8a8030280ca832,0x80e05038081005,0x4140b0f2a0740a08,0x438044f278143a54,0x140405198cc664f,0x138a005791400a02,0x14a005029400a05,0x8de6f010080a02,0x142e170b85dec17,0x15004022a014a854,0x8de0537808de02,0x89e02278080405,0x15210052a3fca805,0x438044f029500402,0xce0030e93c9e54,0xc06180e80c301d,0xc3a030c00c0618,0x74061d01874061d,0x1c006030e9c02870,0x50e01438050e014,0x7428140e9c0e214,0x1c83a72390762072,0x74061d01874ee1d,0x1de25113b80c3a03,0x10d804360f00804,0x10d91039010d86c,0x1b0086c021b0086c,0xcd8043600cd804,0x2090481021b0086c,0x10081d361b03a81,0x1b0066c190100804,0x20c3a844180c0804,0x100804411b0d881,0x10d804360200804,0x1d50274412040e04,0x1b00804020740883,0x74d883020d8d804,0x10080402010086c,0x10d880020122604,0x21b06604]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_1 : List (List Nat) := [[w24,w67,w141,w160,w180,w211,w222],[w67,w141,w160,w180,w211,w222,w233],[w67,w141,w160,w180,w211,w222,w235],[w4,w67,w141,w160,w180,w211,w222],[w135,w141,w160,w180,w211,w222],[w135,w160,w180,w211,w222],[w141,w160,w180,w200,w211,w220,w222],[w24,w141,w160,w180,w200,w211,w222],[w141,w160,w180,w200,w211,w222,w233],[w141,w160,w180,w200,w211,w222,w235],[w4,w141,w160,w180,w200,w211,w222],[w132,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_1 : LevelN true n115_T 8 n115_d8_1 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x1b0066c019b0086c,0xcd8031b0d8d804,0x1b00e5d041b06436,0x174080436020ba07,0x1b066361b1b06c36,0x1b078361b2006c33,0x1b0e46c360d8d85d,0x1b0086c021b0d836,0x214ba5d0e8d8d836,0x10085d0e9b0d81d,0x1b03a860e9803a5d,0x214ba0402174ba6c,0xd8ba5d43a150a5d,0x1b03a0444010086c,0xd8bb1402174d81d,0x1b1166c278cc6604,0x1b0666c391b0d85a,0x1b0b46c199b0666c,0x10d80336010d833,0x230b48b45968066c,0x5c3a840ea30d86c,0x1b0643319968b433,0x1b0b403198ccd803,0x169165a45969166c,0x20b45a19968665a,0x2300e5a041b00e6c,0x168661d199b1186c,0xcc668d360ccd833,0x10d836198ccb45a,0xcc665a020cc666c,0x1008040213c0804,0x100804024440804,0x100804020100804,0x100804018100804,0x5c2e5a45a2cb403,0x20c0804020102e17,0xc08320220cb45a,0x169165a018100804,0x168b40402010088b,0xccb4332d1e86633,0x100804020101004,0x4500804020100807,0x103a0441968b483,0x100915020100804,0x100804020100833,0x20c0804020cc0804,0xccb4040200cb403,0x1686483019680683,0x20b4072d01cb408,0x20c665a8b20c665a,0x1008041b0cd061d,0x168088b0213c6633,0x106633024486604,0x20c085a020100804,0x5c2e172d22d165a,0x169065d02010ba17,0x169165a45969065a,0x168665a2d22c0804,0x174091302174b433,0xcd06832d1690636,0x506433020100804,0x7464321e8f46414,0xc830320e860643c,0x50648f190606418,0xc828321e8f47a3d,0x803a18190f03a20,0x7c30321e07c3032,0x60643c0fa3c643c,0x507a141e8751e8f,0x50283d0a0f4283d,0x74781d1e0747a71,0x23e311747a3c3a3c,0x61d6200a0f47a14,0x46d1f1a0c4643020,0x507a141e8511e18,0x50283d0a0f4283d,0x23e3a208e0807a71,0x23e411f47a3c411e,0x9030241206,0x11c020f00809,0x100804020100804,0x100800020003a04,0xca10ea89421f,0x180c00000180c00,0x100033030100c04,0x1d01206048180800,0x10081600024ea06,0x800020100809,0x100009000240836,0x100000020100004,0x100800020000800,0x100804020000800,0x2940804908100804,0x800198100800,0x746c360007c6c36,0x181200048186600,0x6c00020100033,0x241236000100004,0xcc00331b0d80009,0x240c09048194a36,0x4746c3c1b0240000,0x1148361b0d80000,0x194a1d1e2954804,0x180000030180000,0x2141206048180806,0x246c16000250e06,0x240809020100009,0x100036020001200,0x2900036000d80036,0x240c041b2924404,0xcc1200000240c09,0xcc660000478663c,0x29c661f0ea883a33,0x6600528cc66a7,0x180000032946633,0x181206030000006,0x246606198240c09,0x186600048006606,0x24000919a940009,0x1209198241200,0xcc003319a940033,0x66a7000cc6600,0x6600020006600,0xd8663353a9c6604,0x240833198000800,0x2954ea85429c1209,0x47c091702295521f,0x100804020100804,0x1142a753a840804,0x7c080402010081d,0x1008045429d50a7,0x29d4e04020100804,0xcd4e33539e86633,0x100804020106604,0x100804022a80809,0x2854ea750c880804,0x100804020101204,0x100804020100923,0x100804020100804,0x106604020100804,0x100804020100804,0x29c3ea119a9c0833,0x254e33538754233,0x28412a719a9c12a7,0xcd4e09508cd4f24,0x28466a1020100804,0x2a14e04020106c33,0xcd4aab0fa954ea8,0xcc6604024806718,0x29d42a4020114833,0x29d50a75429d42a7,0x2a0080453aa00804,0xcd4e33538cd4ea7,0x29009210229066aa,0x1008a153a9d4236,0x28408a7022840804,0xc6604020100833,0xc806ac018c83018,0xc64030a0c82803,0xc80632018c80632,0xc8e4031900d5803,0xc80632018c80618,0x2b090ac0e80c6403,0x4955848561215848,0x1c83a720eab24c48,0x4a24e793c874e41d,0x79]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_2 : List (List Nat) := [[w18,w141,w180,w211,w222,w231],[w2,w18,w141,w180,w211,w222],[w18,w141,w160,w180,w211,w220,w222],[w18,w24,w141,w160,w180,w211,w222],[w18,w141,w160,w180,w211,w222,w233],[w18,w141,w160,w180,w211,w222,w235],[w4,w18,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w217,w222],[w58,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w222,w227],[w109,w126,w141,w180,w211,w222,w231],[w2,w109,w126,w141,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_2 : LevelN true n115_T 8 n115_d8_2 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x524a321f0c8a03e,0xf95a3e568f81814,0x24120d1f2947caa,0xc812323c0241a3e,0x29464aa191e06478,0x241a0d048241a0d,0x29412a504ca81329,0x2941a09048241a09,0x241aaa52aaa56aa,0x121740d550341a09,0x29490ba242e890ba,0x2a974aa5d29574ba,0x120901c240341a0d,0x2c890140a0524c48,0x2954a48552956448,0x1e09078242949078,0x29658a55292154a5,0x2a94aa552a954b2d,0x74001d1e0014aaa,0x100006000180072,0x1c8e400390100004,0x6000a0000600,0x240ca3002f40014,0x24003c000240c09,0xc83a3c020103a16,0x28c063c190000600,0x1800000328c3abd,0x17406048180806,0x240c09032e80009,0x58120904cb00d29,0x4b82c00970001204,0x241204000240009,0x28c093051cbc08a3,0x294013251cc400a5,0x6000a0000600,0x1c83a000e8f00014,0xd86c00030000c00,0xe405001c80a00,0xc7832002940072,0x197400190740600,0x4b800ba030240009,0x4cd4a00048240a16,0x240ca552cd40134,0x141200000240c09,0x2943a3c528143a3c,0x181205030000006,0x265a06950240c05,0x2f81209970001205,0x4de6c05000240009,0x3a3c002967005,0x40001000e41d,0xe4005e8006633,0xc00a501000e402,0x94a00018002800,0x240000048081209,0x804a53c0757a1d,0xc80003000c94aa5,0x80c000000806a5,0x94a02010240409,0x12005280804a5,0x12000482404ba,0x2940009012941209,0x294040252a954a00,0x2966a00988014aa5,0x1e0a0020482404a5,0x804020149c9a02,0x1f00404010100804,0x80602010080402,0x2fc04720100c0472,0x1354a4d3c29404bf,0x28c0402519e00804,0x1e0640201808644d,0x1004bf012fc0403,0x4ad54b8010097602,0x974025c0095402,0x114a09012e80409,0x804a39bcd8092f,0x240531010254aa3,0x4ec04a55528e7539,0x2a804a5528114a04,0x1c80a720280c0b3b,0x1406a3190140605,0x2404ba028c94603,0x28c12055d0081205,0x2940a0951cd40b3c,0x1e0a005554ec04a5,0x80a0202ca0a605,0x140a05028cc6633,0x2fd7e02010140405,0x28c0aa5299e14a02,0x946020128c0aa3,0x1404bf02afc04bf,0x1404aa012a80402,0x9473802a8e60a3,0x28e7602528154602,0x1008040c0114aaa,0x100804020100804,0x100804020580804,0xc08040200c0804,0x3040804020100804,0x24641d04b041209,0x100804020106404,0xc08040200c0832,0x241209080402010,0x240804020100809,0x100804020101004,0x2582c1080258207,0x100804020101204,0x4c0803020100809,0x100804080242009,0x100810020100804,0x100811020100810,0x140805020140605,0xc0a030784c0a03,0x140e0904014640f,0x101e03028201e07,0x241205048242605,0x3c22050883c2005,0xd86c051b0600a10,0xd86c05078141205,0x140a05028242c05,0x24120f1b0146c05,0x3c0a0919074120f,0xc8c032028c81e0f,0x240a090482412a5,0x3c120f048141e09,0x241e09028267a0f,0x154a09528240a09,0x5c040f078167c0f,0x80402198cc0433,0x254a02198cc0402,0x80402198086602,0xc04040100c0402,0x240409048080802,0x30c64c31902464a5,0x442211010086411,0xc22110100c0432,0x81202048081202,0xa7e11048080409,0x1c0408010240411,0x254a09038081002,0x4412020102412a5,0x440602088081209,0x442202012942210,0x442202020081e11,0x241209048240404,0x140123e048501233,0x1de632190c81209,0x241209190c86407,0xc86432190241209,0x1c1209190c86432,0x1c1c09048241207,0x242009048240e07,0x2412090483c1209,0x401209048267e11,0x1c0e07038241219,0x2412090381c1209,0xc80e32038c80e07,0x1c0e090381c6407,0x241209048241207,0x1c0e09048241209,0x2954b4052a941209,0x29412090381c12a5,0x201032043001009,0x214a090402174a5,0x2410a5040201008,0x2412095d0217408,0xc828a5198c94a09,0x1206433048714a48,0x120644804021e848,0xc812a5192954a09,0x29464a51930064c0,0x241008041214a32,0x4f54ac104b054aa5,0x294220908a942009,0x214a32528201010,0x206408190206408,0x254a09528241032,0x2954aa552a9412a5]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_3 : List (List Nat) := [[w109,w126,w141,w160,w180,w211,w222,w235],[w4,w109,w126,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w201,w211,w222],[w13,w109,w141,w160,w180,w211,w222],[w20,w109,w141,w180,w211,w222,w231],[w2,w20,w109,w141,w180,w211,w222],[w20,w109,w141,w160,w180,w211,w222,w235],[w4,w20,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w215,w222],[w109,w141,w144,w160,w180,w211,w222],[w109,w141,w160,w180,w202,w211,w222],[w109,w141,w160,w180,w211,w222,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_3 : LevelN true n115_T 8 n115_d8_3 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x1414a02022940802,0x2942e177a85c9a04,0x3194ac001b0006a5,0x3d4aa50131d8e02,0x4f81ea50201008a5,0x254a09080080410,0x29408020481004a5,0xc94aa55285e8541,0x29680a55300c6403,0x2954a070401c10a6,0x50d4aa5528254a09,0x300074352a954aa5,0x29420090481406c0,0x24121008a940a10,0x1c0e081900c0632,0x2954a0952a941208,0x1466a5020154b43,0x5dec1729810a0a5,0x31c04c652a954a17,0x114a0552a9404c7,0x294200f02a940810,0x5c2010528082202,0x2954aa552a954aa5,0xc3a0552a9686a5,0x200a07028d80605,0x146c1d028d86c05,0x100a03028100a03,0x146c05028140a05,0xc3a030400c1036,0x3c060307814061d,0x3c06030280c0a04,0x20061d018740605,0x1c0e080281c1007,0x200e05038141008,0x1c2e080781c1005,0x1408130e83c1205,0x4c0a130e83c0a13,0xc06050e8743a1d,0x3c22050883c2005,0xc060f0283c0a10,0x100603020100804,0x3c08030180c0604,0x100804038100804,0x10081d020100808,0x1008030180c1204,0xc2004020102204,0x1006040180c061d,0x7406040200c0803,0x100604018100604,0x740608018200803,0x1006030200c3a03,0x200610018400603,0x1008040201c1007,0x100ec1040400e08,0x40201d020100804,0xc80804020102010,0xc86433191407c32,0x2412091f0c82833,0x40640f1901c0e07,0xc82032078c82032,0x381c10190446411,0xc81c0e0381c0e07,0xc812321901c0e32,0xc86432048c864c9,0x381c32190c86432,0x1c1209070380e07,0xc80e320481c0e07,0x380e071901c6407,0x247e090701c0e07,0x3812a504a94123f,0x5118ca5070240e07,0x380e07073194ac6,0x1200c0803038900e,0x180c06240181006,0x180c08030200c06,0x389006240180c06,0x183848240181c0e,0x1200c14199200c33,0x181008032954a32,0x19090c1033049048,0x2942206089202006,0x1206406041200c10,0x180c48033340c06,0x2940cc9033240cc9,0x2941008040194a32,0xc81032040c81032,0x194a06528194a08,0x1354ac6632940ca5,0x8080426810a002,0x5c04c7638094aa5,0x8200f020101ec8,0x89a32268002002,0xf0984d020080004,0xd80026aa42e17,0x13464a50b85d4a6c,0x32c2e17018c80632,0x180e0665b1a88c6,0x1200049309807,0x3194aa552d154ac6,0x40a610098000b45,0x200008044a605,0xc8060319000d86c,0x90301c0e06,0x14a6c6a2a954a09,0x2940a330214c0850,0x3202e0263b1c04a5,0x80410028100805,0x5d4a535585c2e10,0x2949c4e633194a17,0xc061701a958d45,0xc08030200c0803,0x1006040b00c0804,0xc08040180c0803,0x100604018100803,0x740609018200608,0xc06040180c0803,0xc08040180c1e04,0x1c10030800c2003,0x100804020100e08,0x1c0804020100808,0x100ec1040400e08,0x240804020100809,0x242604020100804,0x100603018401210,0x400804080100804,0x140804088100804,0xc0a36018140617,0x140805018140805,0x146c36028200a07,0x140a05028141216,0xc060f028d80a36,0x20060801814080f,0xc0a030e80c1203,0x7406a5018141e03,0x1c0a07038200a03,0x14080f048141008,0x140603028241213,0x401e11028441e10,0x200e05038200e08,0x1c2e080781c1005,0x240a090483c1205,0x142e0f02a9412a5,0x1b0006c0e8001e0f,0xc8006c001b0001d,0x301d190003a00,0x600020000600,0x1b0006c001b00004,0xc80c0f07818d800,0xc8641d190000032,0x3c061d020000600,0x74641d1903c641d,0x1006030000006,0x3c0c07030200007,0x51c0d46078181e06,0x1e0f0984c000f,0x3a000e84c0013,0x813020001e0f,0x443a11000403a03,0x9a20fa403c2000,0x80433198086617,0x600433198080402,0x8040f010400433,0x80802018080402,0x82211010100403,0x40200f0e8c83a32,0x442202010c8220f,0x440802018086411,0x440411010440403,0x5242211010082202,0x81002088082202,0x401e07010200407,0x442202010441e10,0x12c2209010440409,0x442211010081e11,0x10220301010040f,0x442202]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_4 : List (List Nat) := [[w109,w138,w160,w180,w211,w219,w222],[w109,w138,w141,w180,w211,w222,w231],[w2,w109,w138,w141,w180,w211,w222],[w109,w138,w141,w160,w180,w211,w220,w222],[w109,w138,w141,w160,w180,w211,w222,w233],[w109,w138,w141,w160,w180,w211,w222,w235],[w109,w141,w160,w180,w183,w211,w222],[w109,w141,w160,w180,w211,w222,w223],[w8,w53,w109,w160,w180,w211,w222],[w8,w109,w141,w180,w211,w222,w231],[w2,w8,w109,w141,w180,w211,w222],[w8,w24,w109,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_4 : LevelN true n115_T 8 n115_d8_4 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x140805028140a05,0x103005020100a04,0xc0805028140a05,0x100a04028100605,0x141e05040140e05,0x101e040180c0a0f,0x1c1010028400b4a,0x100a04020140e08,0x202007040100603,0x100a04020140ec1,0x402010080100603,0x100a04028100804,0x3c7c0f018100604,0xc8640f078f81e33,0x34cb832191700e07,0x3c2010079706432,0x1c1e0f080c8b810,0x3c20100803c1e07,0x241e0f07d181e09,0x3c1e100801c0e07,0x401e100883e9211,0x1c0e070383c1e19,0x1c0e32038c81e0f,0x400e07080402007,0x1c0e0f0381c6407,0x401e100803c1e07,0x1c0e0f078404ed2,0x40200f080401e0f,0x1201e100381c1e0f,0x201032041a0100f,0x20900f040209048,0xbc1048040201008,0x3c1e0f608218208,0x3c9068199a0900f,0x120d008041206433,0x3cd04819334d032,0x4064680803d82c1,0x51c5ea507b0582c1,0x201008528bc900f,0x40220f089202010,0x201008190206410,0x2020080430582c1,0x401ec16083c1032,0x30420c1080405ed2,0x10081d36000d800,0x100804028100a1d,0x9030241206,0x407804078101e09,0x3c0804020402010,0x100808018100632,0x14080507b042007,0x402004020100a05,0x1b0006c000102004,0x1408050e8743a1d,0x81209010402004,0x41a81d048000009,0x741ea5028400402,0x2943a13000142200,0xc641d080403aa5,0x200e08693480632,0x4020100e8403a07,0x83a1d020140805,0x13408040b8100404,0x80804020140805,0x2941f480780982c1,0x3c200201040080f,0xc81e0402011a804,0x3041e106080c0803,0x3c08070201010c1,0x142005a5810081d,0x740005028100804,0xd8000e9b0006c,0x3a000e800006c,0x600020000600,0x1b0006c001b00004,0xc80cd56a818d800,0xc8641d190000032,0xc8061d098000600,0x40641d080740804,0x1006030000006,0x100c07030200007,0x5340d4c6a8198206,0x10001d020100010,0x3a00080000804,0x80401800121d,0x443a11000402013,0x80810020402000,0x80433020080817,0x600433020080402,0x80404010100404,0x80802018080402,0x82211010100403,0x1008100e8c83a32,0x442202010402210,0x442202018082011,0x100411010440403,0x440411010082202,0x200407010200402,0x442004020400e02,0x242210088082202,0x442011048082202,0x402204020080802,0x80804088080602,0x16940f020100804,0x100804020140804,0xc0603020100804,0x100a05020100804,0x200a080283c0a05,0x101e05078141e05,0x140805080142005,0x103005020100a04,0x140805028140a05,0x100a070401c1004,0x3041010038200a04,0x402005020100a07,0x1000805020142010,0xf88010200cc803e,0x53020092003c2010,0x1c0e40048402040,0x402240088402040,0x1c8007038408010,0x1000e40190c9ac10,0x10064326b9006432,0x408010201008040,0x358800720359ac40,0x1002010038c80e32,0x400e100801c0e07,0x3580e0703b580e07,0x402010081008010,0x359ac0703b59ac10,0x408040081008010,0x19582c1609000e40,0x304ca08043058208,0x20100860994ca08,0x19410c1043041008,0x304ca1060b058265,0x3049065609946665,0x1969ac16099490c1,0x194100832a9582c1,0x4182113284582c1,0xc89065041949032,0x194ca65240c99a65,0xc8ca1032840ca65,0x20cac1608206408,0x202008083041008,0x40201060994cac1,0x3c0865609958210,0x140a00361b0003c,0x4030101206,0x400810020100809,0xc060f018100803,0x1008080381c1032,0x74201008040080f,0x141e04028740804,0x1008040203d8210,16]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_5 : List (List Nat) := [[w109,w141,w160,w180,w208,w211,w222],[w14,w109,w141,w160,w180,w211,w222],[w1,w24,w109,w141,w160,w180,w211,w222],[w109,w141,w178,w180,w211,w222,w231],[w109,w141,w180,w211,w220,w222,w231],[w10,w109,w141,w180,w211,w222,w231],[w24,w109,w141,w180,w211,w222,w231],[w109,w141,w180,w211,w231,w235],[w2,w109,w141,w178,w180,w211,w222],[w2,w109,w141,w180,w211,w220,w222],[w2,w10,w109,w141,w180,w211,w222],[w2,w24,w109,w141,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_5 : LevelN true n115_T 8 n115_d8_5 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x146c030280c2e05,0x146c33028200a07,0x14080501814663c,0x140a05028100a03,0x200608080142205,0x3c0a030b80c2e03,0x140605020400603,0xc2003028400603,0x140e08038200611,0x1c0a080401c0e08,0x3c0e08028200e05,0x30c1e090281da408,0x40200509814120f,0xc0a10088442005,0x440a11088400a03,0x440a11088140810,0x1008040200c0610,0xc0603020100603,0x1c08040203c0803,0x100804040100804,0xc060902010083c,0x100811020100803,0xc06030b80c2004,0x100604018100604,0xc0803020f00604,0xc1004018100604,0x1006170185c0608,0xc2003018100603,0x100e08038200611,0x202007040100804,0x400804020100ec1,0x100804020402211,0x1803a13000080811,0x4c001d088740417,0x182010001b0d800,0x240000048181209,0x9b01d028100805,0xc80603190086633,0x29420100101c0e02,0x743a100100820a5,0x360201d0e8403a1d,0x369b4d96c8414ad8,0x25b65c139707e27,0xf81214048cc1209,0x24120904824a009,0x3c2010078241209,0x24120908294b810,0x1c1209048241209,0x241209038246409,0x294200f080401e09,0x2412090482420a5,0x3c1209048241209,0x269c11048241209,0x241219080241209,0x241209038240e09,0x241209048242009,0x241209048241209,0x40200f080401209,0x294120904824120f,0x1d08074203dce809,0x10081293a1d08009,0x40803e201008040,0x408010199007c40,0x370800920371b840,0x1008010048fcd609,0x408007200c82010,0x3702010080400e10,0x2412dc6e02412dc,0x3c2010080248010,0x3701210048401210,0x2412406e0241209,0x40214f081008010,0x408009200408040,0x408011080448010,0x1000e0903901b810,0x100124060b058210,0x248009200506609,0x1000e0904900a03e,0x1001209048c81207,0x1002209049002009,0x241209200401209,0x241209039002407,0x37c8027200fc4f50,0x1008009048248009,0x1002040081008040,0x241240049001209,0x408040080241209,0x241209080402010,0x248009048241209,0x24120904b3c1209,0x401209048241209,0x1001240200408040,0xf99e09608248009,0x33c7c0f07b3c660f,0xc81e076781c1e0f,0x33c1209048402010,0x459f510883c1e10,0x241ecf0c8401e10,0x3e10a0f0781c1207,0x214b809429710a5c,0x3c2010078265485,0x241e0f08214b810,0x247e600483c1e09,0x361b01007840200f,0x3c1e090483c1e10,0x33c1209080401209,0x241e09080254a09,0x3601e100803c1209,0x241e0f0803c2152,0x3e4f40f6c03c2009,0x1e8807a3d100f440,0x100804020102567a,0x101c44008901c433,0x5e8817a01008040,0x45c4e207900800f,0x5c8040a9b89c411,0x38aa40f2053c800f,0x102a8e27104422e2,0x10022407103eaa40,0x101c4110cb8c80e2,0xbd826860845c440,0x294100917b0574c1,0x29412a50482182ba,0x2582c160b0412c1,0x1a05e68320bc1209,0x514a333429412b2,0x2466090e2949068,0x3041e0952a954a68,0x2420a5340401ec1,0x201248528214aa5,0x305820f04a954a09,0x304121052a94200f,0x29420096c2941ec1,0x2958210080441211,0x29412a507b0412c1,0x198210608402009,0x3040cc1030180c06,0x18ca06030180c06,0x200cc1030200cc1,0x3e80c1060b058206,0x1d40c063a9940c65,0x1940c650301a5806,0x198206608189006,0x194a65031940c33,0x305826532b054a06,0x2182c1030200c48,0x3054ac1080402010,0x305b006608198265,0x3058265030400c10,0x304ca1060b04cac1,0x3040c11608440c10,0x30432c160b041065,0x19582c1328718208,0x2582c160b058265,0x304ca656082582c1,0x304cac1328241209,0x1218265609942833,0x20ca0860b04ca1c,0x304caa56082490c1,0x44ca1160b04cac1,0x1945e65320bc20c1,0x1954aa55299412b2,0x40ca1032994ca65,0x195820952a941265,0x242010080418265,0x25c8e472304cac1,0x1958265608401210,0x1810060c8181006,0x3600c06030180c19,0x180c0603019b006,0x181e0f07b040cc1,0x1200c33030cc0c48,0x5581006041809006,0x2954a0f60b040c48,0x40220608b602006,0x21cd006343ec0c10,0x180d2d0321c0c06,0x400c680303c0cc1,0x305820f528180ca5,0x2941e106c360200f,0x1820e4723918206,0x36020d8608400ca5,0xc1]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_6 : List (List Nat) := [[w109,w141,w160,w180,w211,w222,w232],[w109,w141,w160,w178,w211,w220,w222],[w109,w141,w160,w178,w180,w211,w222,w235],[w109,w139,w141,w160,w180,w211,w220,w222],[w24,w109,w141,w160,w180,w211,w220,w222],[w24,w109,w141,w160,w211,w220,w222],[w109,w141,w160,w180,w220,w222,w235],[w4,w109,w141,w160,w180,w220,w222],[w109,w141,w160,w180,w211,w222,w236],[w5,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w222,w224],[w24,w109,w130,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_6 : LevelN true n115_T 8 n115_d8_6 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x86633010cc7802,0x86633010080402,0x81e020800812a5,0x100403010080402,0x241202020080602,0x401e0952a941202,0x440402528441e10,0x440403010c82211,0x81202048080611,0x441202010240409,0x20040901044054e,0x240e02040080e02,0x2412a5078254a10,0x81209088240402,0x3c2210088100411,0x81e11088440402,0x2404040884c0404,0x100805020f00a09,0x100a05020140805,0x140a05028141e05,0x140805020140805,0x3c0ac1048258204,0x100a04020140a0f,0x402010080100804,0x100805028241205,0x258204020100805,0x10260504b058210,0x142005098102604,0x140805020100810,0x109804020100804,0x1401e02020100802,0x100a0402a940804,0x10081d079342e0f,0x414cc10130404e5,0x24080460a99820f,0x820d80203c0804,0x1008d80203c2002,0x154a04020241e04,0x140a04020100a10,0x3f03a0036000d800,0x1008040e8100800,0x181209030000004,0x100804048000009,0x402010018103a04,0x100800000180c10,0x740800020100004,0x418204023042010,0x103a04020103ac1,0x400810080100804,0x1ac0000000000004,0xc00030003a00,0x2000080001204,0x400000006c,0x58000000000012e,0x18000000e8580000,0x6030000006,0x2605000182006,0x100010000400804,0x400010080101200,0x4c0000000000000,0x140c00030002600,0x2404098000813,0xd8fd0004c0013,0xd80036000086c,0x1b0006c,0x305820636000d800,0x805020100a06,0x142010080400800,0x180000030140c04,0x1182c1030418206,0x400a04020140804,0x3f80800020000804,0x100804020100804,0x125e04020100804,0x100804020100804,0x305cc04020100804,0x114a4c35a95ccc1,0x41cce6080100804,0x39982e6020100804,0x399cc040201008c1,0x305ccc17353c20c1,0x11b004020100804,0x10120408399cc10,0x100804020100804,0x100804020100810,0x100804020640804,0x1008e6020400804,0x399cc1073041cc10,0x41cc1004b99cce6,0x100804080402009,0x39a260435811fe42,0x1fe420452811ce04,0x400804020100930,0x399cee773011cc04,0x10081052938d6a5,0x39dcc10733982010,0x399820402399cee6,0x3c20e60839820e6,0x402010733982010,0x1b2000008011cc04,0x1b0006c00010d800,0x131000100000,0x1b0006c001b0006c,0x600020000600,0x14a02088440404,0x440804020114a00,0xc0032020440402,0x2018100800,0x80404010100406,0x1002010440411,0x807010100004,0x2000440004,0x1008020101008d8,0xc0404088080804,0x80602020080802,0x4022030100c2211,0x80e02038081002,0x4c0410088240408,0x80804088081211,0x80804010402204,0x80433020080901,0x4c80433020080402,0x80404010100404,0x2940411088080402,0x400804082949c6b,0x82202088080411,0x80411010100411,0x100810010440411,0x402202088082210,0x80804010100411,0x8043302008083c,0x2940433020080402,0x80404010100404,0x80802018080402,0x81209010100403,0x10081004a954a09,0x402202088082210,0x442202018082011,0x100409010240403,0x440411010081202,0x482207010200402,0x240e020e0441002,0x241213098102004,0x81209088240402,0x82210088240411,0x82011020100404,0x100404020440404,0x742636098d82604,0x4c001d0984c0003,0x74260f0983c2613,0x1d013ab84c1e13,0x2041d001b0006c,0x240c00000746c36,0x141200000240c09,0x403ac3080140804,0x4eac0f028140000,0xfac04c2613]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_7 : List (List Nat) := [[w24,w109,w141,w160,w180,w211,w222,w226],[w109,w141,w160,w180,w211,w222,w226],[w0,w109,w141,w160,w180,w211,w222],[w24,w109,w141,w160,w180,w211,w222,w233],[w24,w109,w141,w160,w180,w211,w222,w235],[w24,w109,w141,w160,w180,w222,w235],[w4,w24,w109,w141,w160,w180,w222],[w109,w141,w160,w180,w209,w211,w222],[w15,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w212,w222],[w109,w141,w160,w180,w207,w211,w222],[w109,w140,w141,w160,w180,w211,w222,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_7 : LevelN true n115_T 8 n115_d8_7 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x4cc0130104c6602,0x40260209b1c0557,0x80013098001e13,0xda06100804c2013,0x74d800360026636,0x3601e0f079803ac3,0x4c2609030240c0f,0x240009000002613,0x141eda02b680a00,0x1012da02b61b404,0xcc0433820080000,0xcc0402010080433,0x8200219cd00433,0xc040201008040f,0x80802018080802,0x2949860528082211,0x8041107840200f,0x440403010c82211,0x82202088080611,0x442202010440411,0x200411010440551,0x3c0e02040080e02,0x822020884c2610,0x8080204845b011,0x8040f08b602209,0x80802078442211,0x2613010102209,0xc0004000100003,0x4c06000184c2600,0x1c0007010200032,0x4c0a10098001002,0x1b20a000884c040f,0x1b0006c000ccd800,0x135000cc0000,0x1b0006c001b0006c,0xa5010442202,0x82205080400aa5,0x140c00000082202,0x82202010140411,0x440013000140411,0x440a02028000400,0x2e00000000000,0x200018001d,0x2202000001200,0x2600002942000,0x13000000800,0x1b000a5,0xa5002940000,0x180000030194aa5,0x2000680000000,0xada6d0000000,0x254a00020000013,0x5c1e02020100400,0x1004c1608089a0f,0x400402080101e04,0x4d8080483294080f,0xd800020100804,0x103a0f020101e6c,0x305820402368c004,0x18080660b041e10,0x100804020101e09,0x142005000100009,0x140a04020101eda,0x340c0d01b01008d0,0x1008da683a5a158,0x4020d06d041a004,0x180090720a954aa5,0x29408e90236a2804,0x1020049b9f24404,0x36808040201008da,0x294986052b69d2e9,0x10095908369b410,0x369b4e96d3a5b460,0x3db4d86d549b00f,0x369b4106d01008da,0x3601204020254a10,0x3c20050283c1eda,0x140a10028240a19,0x142005080140a05,0x40200902b680ada,0x3601eda048402005,0x141e05028140a05,0x4020da02ba40a0f,0x400a0f6d0400a10,0x2240a8984014200f,0x2240ada02ba40a36,0x15b40544ce00a36,0x1814ada74ba5b410,0x36820da6d0414a4e,0x3681eda6d3a5b4e9,0x1420da6d041b4d8,0x31c0a36198146709,0x2940a36198142205,0xc0a040280c0a33,0x140a05028140805,0x458ec7088400a11,0x3c1e0552a954aa5,0x400a03028c81e03,0x442011088400a10,0x1d8e0802b1c22c7,0x458e05038141011,0x454a11078442205,0x1408135283c1205,0x4c0a13528400a13,0x4c2605080442210,0x401205088442005,0x402205088440a04,0x102804020100604,0x100818018100804,0x106404018100604,0x100812038100804,0x1008040e0200804,0x1008090201008a5,0x100811020100804,0x100804850102004,0x100804020100804,0x100804022940804,0x3042204020100804,0x114aa552a9422c1,0x402211080100804,0x100804608458211,0x458211080442204,0x414a04020100804,0x100804020402211,0x1008041e0100811,0x100804020100804,0x100804020580804,0xc08040200c0804,0x440804020100804,0x243a1d048441209,0x106404020100804,0x442003020100803,0x101209048242011,0x100808020100804,0x401211038100804,0x100809020258211,0x100804048100804,0x4012110484c0804,0x100804020100804,0x100804080100811,0x14663c028100811,0x142205048146c33,0xc0a090b0146c33,0x140805018140805,0x400a11028140a05,0x743a09088241211,0xc81e030783c0a09,0x400a10080140605,0x241209048402211,0x141011038241005,0x242205088240a07,0x40120504b60220f,0x240a13028241204,0x242209028241210,0x442005048240a10,0x440a040804c0a11,0x80802080440a11,0x1008028585c0404,0x8040402010084d,0x136b4a5010442202,0x822040201008a5,0x804030205c2202,0x100402020109a17,0x442e04010100802,0x10081108846a611,0x56c08040ed640811,0x440804020102204,4]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8_8 : List (List Nat) := [[w109,w141,w160,w179,w180,w211,w222,w235],[w27,w109,w141,w160,w180,w211,w222,w235],[w27,w109,w141,w160,w180,w211,w222],[w4,w109,w141,w160,w180,w211,w235],[w109,w141,w160,w180,w181,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l8_8 : LevelN true n115_T 8 n115_d8_8 :=
  levelStep_fast (nl := 115) (nx := n115_x7) (hintWords 512 7 [0x8080402008084c,0x1008a502010a0a5,0x754a4d0ba940804,0x440411013940804,0x298235408a980402,0x100402048100811,0x36008a5020100804,0x36008a5088080411,0x804a5020100804,0x2940802020100404,0x440804020102204,0x5c9a02020100404,0x80411088089a17,0x1008046c011b002,0x2942202010440804,0x27204024301204,0x1800804ad9b0006c,0x442355088440402,0x100804088180806,0x800a501009b004,0x102204020080804,0xc0004088100804,0x600020000800,0xcab8030000cc032,0x180e00038181000,0x102600020100008,0x400009528100004,0x1210098002211,0x1b0011536000d90d,0x4e8012300000d800,0x1b0006c001b00000,0x2940cc763818d800,0x1800804a5a940000,0x2206080442210,0x3040c04030182200,0x29422d8033602206,0x2000020100800,0x440810000442211,0x440a05028140a04,0x440a11010142205,0x440a11028440a02,0x4380a12020440404,0x140405020100a04,0x127605020100a02,0x140405028140a05,0x5e8602088440402,0x100a04020142f45,0x440411010100402,0x80402028080805,0x3c0a04020100a02,0x100804020080404,0x22c6c001b21e00,0x24800001b0006c,0x80001800013c,0x1b0006c000100003,0x31d8e0636000d800,0xc820a5000014a06,0x400610080000600,0x402211080402010,0x180c11000002206,0x1c0c080001c0008,0x402206638198e06,0x402613000442006,0x20130004c0010,0x2010000442211,0x242013000102604,0x402000088440800,0x402211]) n115_cfg n115_l7 n115_len7 rfl (by decide +kernel)
def n115_d8 : List (List Nat) := (((n115_d8_0 ++ n115_d8_1) ++ (n115_d8_2 ++ n115_d8_3)) ++ ((n115_d8_4 ++ n115_d8_5) ++ (n115_d8_6 ++ (n115_d8_7 ++ n115_d8_8))))
theorem n115_l8 : LevelN true n115_T 8 n115_d8 := (LevelN_append (LevelN_append (LevelN_append n115_l8_0 n115_l8_1) (LevelN_append n115_l8_2 n115_l8_3)) (LevelN_append (LevelN_append n115_l8_4 n115_l8_5) (LevelN_append n115_l8_6 (LevelN_append n115_l8_7 n115_l8_8))))
def n115_x8 := toC16 n115_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len8 : 101 = n115_d8.length := by decide +kernel
def n115_d9_0 : List (List Nat) := [[w87,w141,w160,w180,w211,w222],[w67,w141,w160,w180,w211,w222],[w141,w160,w180,w200,w211,w222],[w18,w141,w160,w180,w211,w222],[w109,w126,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w204,w211,w222],[w20,w109,w141,w160,w180,w211,w222],[w51,w109,w141,w160,w180,w211,w222],[w109,w138,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w219,w222],[w8,w109,w141,w160,w180,w211,w222],[w53,w109,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l9_0 : LevelN true n115_T 9 n115_d9_0 :=
  levelStep_fast (nl := 101) (nx := n115_x8) (hintWords 512 7 [0x70140a0c0502814,0x6078150c3a82a18,0x13c3050278543015,0x5dd6180b8281418,0x5c30170c3b02e18,0x70143c2785c2e4f,0x289e0a0e028380a,0xf1de3c053b89eed,0x3c89e4f1e3c49ef0,0x2c28150a0509ef3,0x5028f40a050280b,0x5028140a0502814,0x60280b058502814,0x5c30170c05c3017,0x5016144005c2e80,0x2c280b0a02c280b,0x1c9ea72059c42814,0x3e10080393dd00f6,0x58280c0605100f9,0x3ec28fa0a0591c3c,0xf11c140a0502814,0x51408e1e280788e,0x30280c0a030280c,0x501814060501814,0x5828150a030e214,0x2802cfe503f42cfc,0x5028140a0502814,0x5430a0803fd4014,0x341a18808603018,0x60e4180a0502872,0x3430aa0c1c95472,0x602c181e058780d,0x2a8303c550f0303c,0x701a1c068701a16,0x3606aa81035540d,0x5a0caa8285a0816,0x5812aa8441d54aa,0x5830320a0582832,0x3ac3018190501215,0x246418190606432,0x5864160e8246409,0x30064c0193006409,0x5812180b0c94a32,0x243809090242409,0x2612160b0242e17,0x42d4a1904c282c16,0x2412320ca942c09,0x242c320b05c3a32,0x5c64171905c6417,0x2e81209048254a32,0x2ea1809528257409,0x242c090b024130d,0x2961f0e52a9412a5,0xc2e030180c2e03,0xc781d018200607,0xc2a170c00c3a3c,0x502e140185c0614,0xc68031a00c6803,0x5c3a030400c1034,0x5c06170185c3a16,0xc3a030e80c3a17,0x200e0803820061d,0x48101701848061c,0x5c0e08038200e08,0x742e180e81c2e08,0x3203a170e8f03a3c,0xe221d0b80e201d,0x5c3a17018643a17,0xc990170bb203203,0x606414190543018,0x582c320c0c82814,0xc8240e090383032,0x6030320b85c3a3c,0x64643c0c060643c,0xc832c60c0c87818,0x386418190c86418,0x60648e0e8c8640e,0x32464c919324641d,0xc8640e070c99232,0xc82c170e85c3a16,0x31864171905c6417,0x1201c48071201c1d,0x3a264889038900e,0x74781d1e074781d,0x5c06c68ac518cc6,0xc28030a0502e03,0xc2e17018543017,0x4806120905c1017,0x582e09388702e08,0x5c2e038b05c2e03,0x5c0617528640717,0xdd8173900c32a5,0xc0e030b80c2e03,0x242c030b0740608,0xd9c036700d9c03,0x5c12030400c10a5,0xc3a160b8742e03,0x20061d01a94061d,0x1c10070401c1007,0x240e170405c0e08,0x29412a5048581216,0xd8300f5285c2ea5,0x606414078606c14,0x3c1e320c0d86436,0xd83032470d86436,0xc86c32078d86c0f,0x3c300f0c0606436,0x581e1c078481e12,0x3c2c1d0c03e301d,0x3e32180c83c2e17,0xc81e0f19065a418,0x4682e170e8c83a32,0xc82e320b83c3032,0x3c1e0f2403c3ad2,0x470911b079201e0f,0x4783a0f0ec741e0f,0xda40f8f83da41d,0x1006170180c0617,0xf0063c0200c0803,0x600604018100604,0xc2e030a00c2a17,0x100604018502e14,0x5c0617018200608,0xc2e048d05c2e03,0x30c06100b85c0617,0x1010070401c1003,0xc24030e0200e04,0x202e07040481017,0x5c7804020f00e17,0xf02e170185c0616,0x5c30040830d8610,0xc3210020400810,0x6008190185c2017,0xc830040a0102804,0x1024c10c0103018,0x4803a16020718212,0x5c2e040b0743004,0x403004908403204,0x600832020606419,0x23808320235808c1,0x100804020103032,0x359acc1020c80810,0x60641d1907464c1,0x30c21220b85c2e04,0x305acc16b3042032,0x30646d660b040804,0x424a04020742124,0x102004080403ac3,0xc28140b80c2e03,0x5c06150c05c0614,0x4806120405c0617,0xc78170b80c3808,0xc3017078582e17,0x65a8170185c2e19,0xc2e030180c2e03,0xc7836018200607,0xc1e031b00c6c3c,0xc1003040d80636,0xc2e0f0185c0617,0x5c06d49105c2e17,0x1c10070401c1003,0x5c1017038200e08,0x5da80f1e0f01e07,0x1a80f0b83da817]) n115_cfg n115_l8 n115_len8 rfl (by decide +kernel)
def n115_d9_1 : List (List Nat) := [[w109,w141,w160,w180,w211,w222,w230],[w1,w109,w141,w160,w180,w211,w222],[w109,w141,w180,w211,w222,w231],[w2,w109,w141,w180,w211,w222],[w109,w141,w160,w178,w180,w211,w222],[w109,w141,w160,w180,w211,w220,w222],[w10,w109,w141,w160,w180,w211,w222],[w24,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w222,w233],[w3,w109,w141,w160,w180,w211,w222],[w109,w141,w160,w180,w211,w222,w235],[w4,w109,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l9_1 : LevelN true n115_T 9 n115_d9_1 :=
  levelStep_fast (nl := 101) (nx := n115_x8) (hintWords 512 7 [0xc2e030180c2e03,0xc7833018200607,0xc66031980c663c,0x542e18018cc0611,0x5c28030b80c2803,0xc2e030400c1014,0x6406c30185c0617,0xc32030b8443219,0x200e08038203219,0x2032070401c1007,0xc24030c8200e19,0xf186c31e0481019,0xc2c170c8442219,0x44323c0b85c0617,0xc2e039330c3211,0x442e1908c9d8617,0x5c6614088506618,0x482219088643232,0x742c110c8442411,0x6022170e8602217,0x442ec30c0442ec3,0xcc64330b8c83217,0xcc641163b1c2217,0xc8663219860648e,0x31c2233088446633,0xc83a320e8c822c7,0x5c22191905c64c3,0x31c22c7088643219,0x642211638458e11,0x4a03ac30e8443211,0x4422190c844221d,0x5028140a3b42819,0x5029020a0502814,0x5028140a0502814,0x4302412090482412,0x5e46178d85e2417,0x4824120c8643219,0x4b2572a948482412,0x4824120c8643219,0x665a190c8482412,0x482412090483219,0x6432140a0642419,0x6432190c8643219,0x4824120c8643219,0x70e2140b851dc1c,0x50381481870e214,0x43428190a064281c,0x5e48178e05e2617,0x4c25f2e0c8643219,0x6432190c8643331,0xd83a361e0743219,0x581236048243a72,0x5830360a0582836,0x742c36048501215,0x2941e361b03c1216,0x2e812090e8d83a36,0x24301d0b8742c09,0xf01e090e8741217,0x254a1d1e2941e1d,0x48121c048481216,0x3c120f048241209,0x265cba948254a09,0x243616078582c09,0x654a1604cc94a19,0x581e1604ccc2c16,0x3e680f528254a09,0x3d4083c023bc94a5,0x3f008160237008c1,0x100804020120872,0x1030040a0103004,0x3718204618102014,0x4742c3c1e05982dc,0x5c08189a8f00804,0x30d86100b8f03004,0x1182dc60b718210,0x1024040e3058204,0x30654dc60849821c,0x5809330b058212f,0x30c21370dcda6f36,0x1020160b01020c3,0x103210024e42138,0x580819024ec213a,0x1028040a0502c04,0x5c3a16020543016,0x242c040c0742e04,0x581212020482416,0x5808160b024e21c,0x58093c08064081a,0x103a041e0743210,0x101204048118272,0x100804020583a16,0x2582040e8102004,0x74121d0e8258209,0x403ac3080f00804,0x1008c1048241209,0x2660c1958258209,0x4c26130b0102c09,0x400810080254a09,0x5026141b0602604,0x4c2e3c0c04c3036,0x481e1c098627a17,0x6a6f360e03c2413,0x4fe7c19098582c0f,0xd9e0490cb628013,0xd81e0f42bd86c3c,0x3c6d05393f46c16,0xd892366c03c6c36,0xf078161e03c1e87,0xf1b00f928f01e16,0x3c1e8707859b128,0x362580f6c03c1e0f,0x4e6f360b03c1f31,0x3db016a0b602613,0x3c4a0d8a203e8742,0x31d8e117b8cc2e33,0xce0c727f0cd4a11,0x44223319b0c6650,0x602214088606633,0x29422c7638442833,0x5d86c38f2947817,0x4430a55284422a5,0x31c2217528602217,0x458e11638458e11,0x6422110c8443211,0x29424110c8442411,0x44321952d054ac3,0x2943219528654a16,0x4e8234552a942211,0x583211a32968011,0x2428140b0cc2c09,0x5812150c0586614,0x24301d0b8242e1d,0x641212048481219,0x51d8616048643209,0x642c11a430c2c09,0x44e4330e8cc781d,0x742c33048441209,0xcc661d198741216,0x441209088cc2211,0x75861d048743a09,0x2412a5088454a17,0x441211048441209,0x30c12090c8443209,0x2942c110c8242c09,0x1414a1108a943219,0x1022f80205c08f2,0x41ca0ff0214008c7,0x102004020100804,0x1028040c0100811,0x458ec7088500818,0x10091f0bc502f0e,0x629210088442017,0x442e170c0102e04,0x304080408b1c22c7,0x64232d0cb882211,0x1024040c845c411,0x1270049a0482219,0x5282011088428742,0x5329616024e80816,0x64094d088643210,0x469a19088643204,0x602014088502018,0x402e110b8403011,0x482212088642218,0x469c100b0443211,0x443219080582140,0xcc2e3379940334d,0xcca01163b1c22f9,0x40200f19c20a100,0x31c221008844200f,0x3c2f150bc3c22c7,0x4022110803c2010,0x458e11638458e11,0x4432110c84422c7,0x42880f084e4200f,0x5342219080402211,0x643210]) n115_cfg n115_l8 n115_len8 rfl (by decide +kernel)
def n115_d9 : List (List Nat) := (n115_d9_0 ++ n115_d9_1)
theorem n115_l9 : LevelN true n115_T 9 n115_d9 := (LevelN_append n115_l9_0 n115_l9_1)
def n115_x9 := toC16 n115_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len9 : 24 = n115_d9.length := by decide +kernel
def n115_d10_0 : List (List Nat) := [[w109,w141,w160,w180,w211,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_l10_0 : LevelN true n115_T 10 n115_d10_0 :=
  levelStep_fast (nl := 24) (nx := n115_x9) (hintWords 512 7 [0x51d6140a851d415,0x55d8140a8502412,0x6428150a05428ed,0x1c42412388502a14,0x3d1e6f278bc1deee,0x48e2197bbd832f5,0x642471091c42471,0x3edf4127c865f012,0x6432ff7f065fafc,0x660300]) n115_cfg n115_l9 n115_len9 rfl (by decide +kernel)
def n115_d10 : List (List Nat) := n115_d10_0
theorem n115_l10 : LevelN true n115_T 10 n115_d10 := n115_l10_0
def n115_x10 := toC16 n115_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_len10 : 1 = n115_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n115_L : LowN true n115_R n115_T 11 :=
  lowSearch n115_B n115_l10 (by decide +kernel)


def raw : Nat := 3713275064142987376
def wit : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n115_T) (V := 13) (p0 := 4) (p1 := 7) (p2 := 23) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n115_B n115_L h hlt

end PEqualNP.Outside.V_meta_127835__k13

theorem PEqualNP.Outside.V_meta_127835__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3713275064142987376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3713275064142987376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127835__k13.upper, PEqualNP.Outside.V_meta_127835__k13.lower⟩
