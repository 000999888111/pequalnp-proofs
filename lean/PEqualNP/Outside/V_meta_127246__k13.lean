import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127246__k13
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 13889313184910721216
def w2 := 14757395258967641292
def w3 := 17361641481138401520
def w4 := 868082074056920076
def w5 := 3472328296227680304
def w6 := 17506321826814554866
def w7 := 14902075604643794638
def w8 := 17216961135462248174
def w9 := 2459565876494606882
def w10 := 18085043209519168250
def w11 := 723401728380766730
def w12 := 8102099357864587376
def w13 := 5497853135693827148
def w14 := 9838263505978427528
def w15 := 4919131752989213764
def w16 := 11574427654092267680
def w17 := 5787213827046133840
def w18 := 12731870419501494448
def w19 := 16927600444109941482
def w20 := 14178673876263027908
def w21 := 11719107999768421026
def w22 := 3038287259199220266
def w23 := 18374966859414961920
def w24 := 15046755950319947984
def w25 := 17651002172490708212
def w26 := 17072280789786094828
def w27 := 14468034567615334600
def w28 := 3617008641903833650
def w29 := 12153149036796881064
def w30 := 6076574518398440532
def w31 := 18229723555195321596
def w32 := 16204198715729174752
def w33 := 15914838024376868060
def w34 := 1082006320581971716
def w35 := 18422818335611355050
def w36 := 1080880403494997760
def w37 := 70369817935872250
def w38 := 14754017507706719424
def w39 := 18394107449893519172
def w40 := 18445336677350834170
def w41 := 1083695196212432650
def w42 := 12587190073825341102
def w43 := 18378344610675883788
def w44 := 17510262536618963712
def w45 := 18226345803934399728
def w46 := 12316969972951591662
def w47 := 17365019232399323388
def w48 := 6147507294877799760
def w49 := 18442521884633399280
def w50 := 3688504376926679856
def w51 := 14699973487531969536
def w52 := 57421771435671756
def w53 := 12249977906276641280
def w54 := 18014673391583296000
def w55 := 1084258154755919628
def w56 := 13522827173100698538
def w57 := 18432388630850633676
def w58 := 3674993371882992384
def w59 := 68680942305411316
def w60 := 18374698578577722112
def w61 := 280375465148160
def w62 := 18377512271783528970
def w63 := 18228593240061835512
def w64 := 17940362863843014904
def w65 := 18374686483949813760
def w66 := 345656545701004492
def w67 := 18446462603027742720
def w68 := 633891319966337228
def w69 := 269328809260276
def w70 := 792913910066904832
def w71 := 68949223142651124
def w72 := 17650733891653468404
def w73 := 18431262713763659720
def w74 := 1083132237668945672
def w75 := 56295854348697800
def w76 := 3963228146148325120
def w77 := 18391304545645562378
def w78 := 14702009817426823176
def w79 := 55385441540818116
def w80 := 17870556004450629632
def w81 := 69806859392385272
def w82 := 17582321230185296896
def w83 := 17650732843681447936
def w84 := 14411738713266636800
def w85 := 13892690936171643084
def w86 := 14123503939001304064
def w87 := 55169937261723844
def w88 := 18389041707765399552
def w89 := 864704322795998208
def w90 := 18446463479201071308
def w91 := 18442240478376099840
def w92 := 281406257299440
def w93 := 3377751260921868
def w94 := 6124988953138320640
def w95 := 17294086455919964160
def w96 := 6123863036051346684
def w97 := 12176793295623334140
def w98 := 18158790778715962368
def w99 := 17577817561837401072
def w100 := 14973571339666640844
def w101 := 18374967890207113200
def w102 := 67555025218437360
def w103 := 18389322083230547712
def w104 := 18446742978492890880
def w105 := 71776119077928960
def w106 := 17361376567555522560
def w107 := 264913582878960
def w108 := 18446687779573189836
def w109 := 71776995251257548
def w110 := 3689292520605548544
def w111 := 18442520853841248000
def w112 := 3689348595698578176
def w113 := 17361640450346250240
def w114 := 225176545447116
def w115 := 1085086035472220160
def w116 := 18446727516610621680
def w117 := 879609302220
def w118 := 18446743707205675690
def w119 := 18446744069414584320
def w120 := 14757395255531667456
def w121 := 3689348743731784362
def w122 := 3689348741441135138
def w123 := 18446743704342364160
def w124 := 18446462598732840960
def w125 := 18422818331321958400
def w126 := 66992066674950382
def w127 := 14757394966896495616
def w128 := 57421771422302208
def w129 := 6148914689804861440
def w130 := 71777214277877760
def w131 := 18446742974197923840
def w132 := 18446742978476179200
def w133 := 17216961131453612032
def w134 := 1012762419733073422
def w135 := 1026210852590
def w136 := 4551519824092217130
def w137 := 17555862178641408930
def w138 := 18374967954631622400
def w139 := 733007751850
def w140 := 18446743853807226060
def w141 := 71776995247915212
def w142 := 4557430798603140906
def w143 := 17361641274171506880
def w144 := 14757394965764540552
def w145 := 18446744000408776430
def w146 := 295493749964
def w147 := 17411181832965255584
def w148 := 17339123139398922400
def w149 := 18446650250148948650
def w150 := 18446650245854003200
def w151 := 18446743708620619520
def w152 := 66992066659352576
def w153 := 18389322297992282112
def w154 := 281470681743360
def w155 := 18379752002755231744
def w156 := 18374967950353367040
def w157 := 18441958921796059136
def w158 := 18422818334185269930
def w159 := 18379752007033487104
def w160 := 18446743708631760810
def w161 := 13895224249615958208
def w162 := 890881895062834188
def w163 := 1102835786690989902
def w164 := 18446518820712624930
def w165 := 886096747448503372
def w166 := 18446556061516125440
def w167 := 75062284438732
def w168 := 18429010879589711808
def w169 := 18446531872260308736
def w170 := 4597119466114662348
def w171 := 18432388626559008768
def w172 := 14757394382794312704
def w173 := 1095216660480
def w174 := 57702146900819916
def w175 := 18446742978492825600
def w176 := 18446518892869189632
def w177 := 13527612320434006698
def w178 := 18389322302270537472
def w179 := 18446743854662877132
def w180 := 876186697932
def w181 := 57421990479003852
def w182 := 17348130476094714048
def w183 := 13889313185719185648
def w184 := 17361641477096079360
def w185 := 13889313391069151472
def w186 := 17216961134316923562
def w187 := 17578661999602102512
def w188 := 6148914617935742020
def w189 := 18446743850371252224
def w190 := 3689348741726352162
def w191 := 13892690884632035532
def w192 := 17149969068787297792
def w193 := 23925738092625920
def w194 := 71776849222369450
def w195 := 3746770585305219072
def w196 := 18374966855136706560
def w197 := 1296775004620324864
def w198 := 18441958926089912302
def w199 := 18441958926074314496
def w200 := 1229782937960972288
def w201 := 57421774858276044
def w202 := 66992070667988718
def w203 := 6144129543616877892
def w204 := 14762180403150192640
def w205 := 3684563667122271010
def w206 := 18427603483229880234
def w207 := 13890439101997695172
def w208 := 6182410724573992396
def w209 := 18389322229259435810
def w210 := 3689348813882916864
def w211 := 18432388630837264128
def w212 := 4557430887737720832
def w213 := 4539697694678990592
def w214 := 18446674533894045888
def w215 := 18446674529599094784
def w216 := 18446686903399861248
def w217 := 17564306556793713600
def w218 := 18446518678120772352
def w219 := 18446687775278235648
def w220 := 225176545394688
def w221 := 17578661998793638080
def w222 := 14757170958595522764
def w223 := 18432388629994982604
def w224 := 14757170082422246604
def w225 := 14757451553103989964
def w226 := 18388477864458649392
def w227 := 3732415143318664140
def w228 := 3746769490960921344
def w229 := 12302614527228248064
def w230 := 17307597460963651632
def w231 := 18441958924659370666
def w232 := 12302614530091559594
def w233 := 54044020174749888
def w234 := 18374967735588290508
def w235 := 18427603481803795114
def w236 := 17361588498421825728
def w237 := 18432388626572378316
def w238 := 71776995234545664
def w239 := 18446743854649507584
def w240 := 71776338104549376
def w241 := 18446743197519511296
def w242 := 17348130476082130944
def w243 := 1084258154755133184
def w244 := 52636623814918314
def w245 := 6129774100756845824
def w246 := 18442521884617670400
def w247 := 18441958925804695278
def w248 := 6144129543331660868
def w249 := 12316969974092459758
def w250 := 13889366167627284672
def w251 := 17294087486712115200
def w252 := 1080880467919507200
def w253 := 15982393049595305420
def w254 := 3689330050029789730
def w255 := 14974415773995368448
def w256 := 281251638476748
def w257 := 14355442855575552
def w258 := 876173328588
def w259 := 13902824189954408688
def w260 := 13889313181676863488
def w261 := 3472328299461538032
def w262 := 18446687779573137408
def w263 := 18446518897164091392
def w264 := 18216212550151634124
def w265 := 922126094231669964
def w266 := 18446726485818470400
def w267 := 18229723554386857164
def w268 := 868082077290777804
def w269 := 14757451334060670924
def w270 := 17361376567555584240
def s0_T := 7668058320836127338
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
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w0,w1,w3],[w0,w1],[w4,w0,w2],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w6],[w7,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w8,w3],[w9,w2,w3],[w2,w3,w10],[w11,w2,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w12,w2],[w13,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w14,w2,w3],[w15,w2,w3],[w16,w2,w3],[w17,w2,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w0,w18],[w19,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w8,w3],[w15,w0,w3],[w0,w1,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w20],[w21,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w16,w0,w2],[w11,w0,w2],[w0,w1,w2],[w4,w0,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T := 1934888513964743386
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (255,4,[1,0,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(255,4,[1,0,2],false),(65280,4,[0,1,2],false),(39321,4,[0,2,3],false),(52428,3,[0,2,3],false),(61680,3,[3,0,1],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(2,1,3)]),(1,[(0,1,2),(1,0,3)]),(0,[(0,1,0)]),(2,[]),(1,[]),(3,[]),(0,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(4,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s7_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 12 12 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[4,5,2,6,3,7,10,0,12,13,14,11,1,8,9,15],[16,17]]
def s7_d_3 : List (List Nat) := [[w22,w2,w3,w23],[w1,w19,w3,w23],[w22,w1,w3,w23]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [29111]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w14,w0,w2,w3,w23],[w16,w0,w2,w3,w23],[w17,w0,w2,w3,w23],[w0,w1,w2,w3,w23],[w0,w1,w3,w23],[w5,w0,w3,w23]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 22 [6004162147155716162,992678193]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 6 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 6) (nx := s7_x_4) (decHints s7_P 28 [6578386876458681368,50138692486345057,526]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T := 1736164148113840152
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16]
def s8_QM : List Nat := [1,2,4,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s8_d_2 : List (List Nat) := [[w14,w8,w3],[w0,w2,w6],[w0,w2,w24],[w0,w2,w25],[w0,w18,w2],[w0,w26,w3],[w13,w0,w3],[w0,w27,w3],[w28,w0,w3],[w11,w17,w2],[w2,w19,w3],[w22,w2,w3],[w29,w2,w3],[w30,w2,w3],[w4,w5,w0]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 15 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w14,w0,w2,w3],[w0,w2,w8,w3],[w9,w0,w2,w3],[w15,w0,w2,w3],[w16,w0,w2,w3],[w0,w2,w3,w10],[w11,w0,w2,w3],[w17,w0,w2,w3],[w0,w1,w2,w3],[w0,w2,w3,w31],[w4,w0,w2,w3],[w5,w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 15) (nx := s8_x_2) (decHints s8_P 18 [12734510242861429248,28423090]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 12 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 12) (nx := s8_x_3) (decHints s8_P 12 [204618808509216]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T := 2170205185142300190
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16]
def s9_QM : List Nat := [1,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_1 : List (List Nat) := [[w8,w3]]
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w8,w3],[w2,w8,w3],[w8,w3],[w9,w2,w3],[w15,w0,w3]]
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 5 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 5) (nx := s9_x_2) (decHints s9_P 5 [274960]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T := 3182967604875373612
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32]
def s10_QM : List Nat := [1,2,16,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w2,w32],[w33,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w2,w8,w3],[w9,w2,w3],[w16,w2,w3],[w17,w2,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T := 570277004552308714
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43605,5,[1,2,0],false) := mkEqSlice (src := 0) (dst := 3) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(43605,5,[1,2,0],false),(3855,4,[0,3,1],false),(39321,4,[0,2,3],false),(13107,3,[0,3,2],false),(52428,4,[0,2,3],false),(21845,4,[1,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,2)]),(1,[(0,2,0)]),(2,[]),(0,[(1,2,1),(0,0,3)]),(3,[]),(4,[]),(5,[]),(1,[(0,2,1)]),(4,[(1,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 11 11 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,6,7,0,8,4,13,14,15,12,3,33,11,18,19,10],[16,17,25,2,5,9,20,21,22,23,24,26,27,28,29,30],[31,32]]
def s11_d_3 : List (List Nat) := [[w34,w0,w2,w23],[w27,w3,w23,w35],[w36,w0,w27,w23],[w37,w36,w0,w2],[w36,w0,w38,w23]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 5 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w2,w3,w25,w23],[w0,w2,w3,w23,w39],[w15,w2,w3,w23,w35],[w2,w3,w10,w23,w35],[w0,w27,w3,w10,w23],[w0,w27,w3,w23],[w28,w0,w3,w10,w23],[w36,w0,w2,w10,w23],[w0,w2,w3,w23,w40],[w37,w0,w2,w3,w23],[w41,w0,w2,w3,w23],[w0,w42,w2,w3,w23],[w0,w2,w3,w23,w43],[w0,w2,w3,w44,w23],[w4,w36,w0,w2,w23],[w0,w2,w3,w45,w23],[w0,w46,w2,w3,w23],[w0,w2,w3,w47,w23],[w48,w0,w2,w3,w23],[w0,w38,w3,w23,w49],[w0,w38,w3,w23],[w50,w0,w3,w23,w49],[w36,w0,w2,w23,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 5) (nx := s11_x_3) (decHints s11_P 38 [1853612275551902467,2324744929821304490,563054608945]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 23 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w15,w0,w2,w3,w23],[w0,w2,w3,w10,w23],[w0,w2,w3,w23,w35],[w4,w0,w2,w3,w23],[w0,w51,w2,w3,w23],[w52,w0,w2,w3,w23],[w0,w2,w3,w23,w49],[w36,w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 23) (nx := s11_x_4) (decHints s11_P 160 [2185188308268619045,8133571314215621190,4622578134334637236,4482337562416591536,6751234263438337313,72391510214053892,13839018720333857056,3826987737040424976,2441269933985939473,7791550357313434547,1455577476268494338,12716758157729247522,0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 8 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 8) (nx := s11_x_5) (decHints s11_P 24 [8215469794984571428,47307725058688]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T := 13744632839234567870
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,128]
def s12_QM : List Nat := [1,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 3 6 2 4 1365 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w17,w8],[w15,w10]]
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w8,w3],[w15,w0,w3],[w0,w2,w10],[w17,w0,w2]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 4 [272]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T := 13613463498602101996
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,10,11,12,13,15],[0,1,4,8,9,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,32768]
def s13_QM : List Nat := [1,2,16,256,512,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 11 [4472604523765962464]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T := 574780672900204538
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (43605,4,[2,1,0],false) := mkEqSlice (src := 0) (dst := 3) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s14_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s14_d_4 : List (List Nat) := [[w53,w0,w2,w3,w23],[w0,w2,w3,w23,w35]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 5 [132128]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 2 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 2) (nx := s14_x_4) (decHints s14_P 18 [144171698001813984,1970782]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T := 1941081057943100144
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[0,1,2],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,512,2048,4096]
def s15_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w0,w2,w3,w54]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w16,w0,w2,w3,w23],[w0,w2,w3,w10,w23],[w11,w0,w2,w3,w23],[w17,w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [2619949983008]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 18 [3315216543158313696,31530498]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T := 859637695904615406
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,2)]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,256,512,2048]
def s16_QM : List Nat := [1,16,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,4,5,2,3,6]]
def s16_d_3 : List (List Nat) := [[w55,w0,w2,w23],[w56,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w2,w3,w23,w57],[w58,w0,w2,w3,w23],[w36,w0,w2,w23]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 8 [1140855584]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 15 [3829500051569116129,25312]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T := 272740215884937160
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (65535,6,[2,3,1,0],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (252645135,6,[0,4,3,1],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (1431633920,5,[1,2,3],false) := mkSlice (w := 16) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3435973836,6,[2,0,4,3],false) := mkSlice (w := 2) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(65535,6,[2,3,1,0],false),(252645135,6,[0,4,3,1],false),(202116108,4,[0,4,3],false),(1431633920,5,[1,2,3],false),(1347440720,3,[1,3,4],false),(2852170240,3,[4,1,2],true),(2863311530,6,[1,2,3,4],false),(1145324612,3,[2,3,4],false),(3435973836,6,[2,0,4,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,3,2),(1,4,0)]),(1,[(3,0,3),(0,4,1),(3,5,2)]),(2,[(0,2,1)]),(1,[(0,2,1),(1,0,4)]),(2,[]),(3,[]),(4,[]),(3,[(3,1,2)]),(0,[(0,3,2),(1,4,0)]),(3,[(1,1,2),(0,0,3)]),(2,[(2,2,1)]),(5,[]),(3,[(1,0,1)]),(1,[(3,0,3),(0,4,1)]),(1,[(3,0,3),(2,4,1)]),(6,[]),(0,[(1,3,0),(0,2,4)]),(3,[(0,0,1)]),(6,[(0,0,2)]),(0,[(1,3,0),(0,2,4),(3,0,1)]),(0,[(1,3,0),(3,0,1)]),(3,[(2,0,2)]),(6,[(0,1,0)]),(7,[]),(3,[(0,0,2)]),(0,[(2,3,0),(3,4,2)]),(3,[(0,0,2),(1,3,1)]),(2,[(0,2,1),(1,0,3)]),(3,[(1,1,2)]),(0,[(0,3,2)]),(0,[(3,3,2)]),(8,[(0,3,2)]),(6,[(3,1,2)]),(6,[(0,2,3)]),(6,[(2,2,3)]),(8,[(2,3,2)]),(0,[(1,3,0)]),(1,[(0,2,1)]),(1,[(2,2,1)]),(0,[(2,3,0)]),(0,[(2,2,0),(2,2,1)]),(0,[(2,2,0)]),(3,[(2,0,1)]),(0,[(0,2,1)]),(0,[(2,2,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(8,[]),(1,[]),(6,[(2,0,1)]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,8,9,10,12,13,14,15,19,22,23,24,25],[0,1,2,4,5,11,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,256,512,1024,4096,8192,16384,32768,524288,4194304,8388608,16777216,33554432]
def s17_QM : List Nat := [1,2,4,16,32,2048,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 51 51 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[4,5,2,11,6,10,0,15,24,7,21,29,47,16,31,48],[37,33,3,18,30,28,32,43,50,35,41,51,52,53,71,12],[17,65,70,76,36,38,92,93,45,54,8,56,57,66,72,75],[78,44,55,58,61,63,64,67,68,69,73,85,94,42,59,20],[23,25,74,77,34,80,81,88,90,100,101,46,60,62,27,89],[95,98,99,13,79,82,83,84,86,87,39,96,97,40,102,103],[106,107,108,113,114,9,14,26,91,104,105,109,110,111,112,115],[116,117,118,119,120,49,1,19,22]]
def s17_d_3 : List (List Nat) := [[w59,w2,w3,w60],[w61,w36,w27,w51],[w2,w45,w23,w62],[w2,w63,w23,w62]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 4 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w36,w2,w64,w65,w23],[w66,w3,w64,w23,w67],[w14,w38,w3,w65,w23],[w68,w3,w25,w23,w67],[w69,w59,w2,w3,w23],[w70,w2,w3,w25,w23],[w2,w3,w25,w60,w23],[w71,w2,w3,w25,w23],[w71,w2,w3,w23],[w2,w3,w72,w25,w23],[w27,w51,w3,w73,w67],[w74,w27,w2,w23,w67],[w75,w76,w2,w3,w67],[w76,w27,w51,w3,w67],[w36,w27,w51,w23,w67],[w27,w51,w3,w65,w23],[w61,w27,w51,w3,w23],[w36,w27,w2,w65,w23],[w61,w36,w27,w2,w23],[w61,w36,w51,w2,w10],[w52,w11,w45,w23,w67],[w11,w2,w45,w65,w23],[w51,w2,w3,w23,w62],[w52,w2,w3,w23,w77],[w52,w2,w3,w23,w62],[w78,w2,w3,w23,w62],[w79,w2,w3,w23,w62],[w61,w52,w4,w36,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 4) (nx := s17_x_3) (decHints s17_P 16 [2027114341004996806,699205562412060]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 28 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w36,w2,w64,w23,w67],[w2,w3,w80,w64,w23,w67],[w81,w2,w3,w64,w23,w67],[w2,w3,w64,w65,w23],[w14,w38,w3,w23,w67],[w14,w2,w3,w65,w23,w49],[w36,w14,w2,w3,w65,w23],[w2,w25,w23,w49,w67],[w2,w3,w82,w25,w23,w67],[w59,w2,w3,w25,w23,w67],[w2,w3,w83,w25,w23],[w69,w2,w3,w25,w23],[w2,w3,w25,w65,w23],[w61,w2,w3,w25,w23],[w36,w15,w2,w3,w65,w23],[w61,w36,w15,w2,w3,w23],[w84,w27,w2,w3,w23,w67],[w27,w2,w3,w23,w73,w67],[w75,w27,w2,w3,w23,w67],[w76,w27,w2,w3,w23,w67],[w27,w51,w3,w23,w67],[w36,w27,w2,w23,w67],[w27,w2,w3,w65,w23],[w61,w27,w2,w3,w23],[w36,w51,w2,w10,w23,w67],[w51,w2,w3,w10,w65,w23],[w61,w51,w2,w3,w10,w23],[w2,w47,w10,w23,w67],[w36,w85,w2,w10,w23,w67],[w36,w2,w10,w65,w23],[w61,w36,w2,w10,w23],[w86,w20,w2,w3,w23,w67],[w87,w20,w2,w3,w23,w67],[w20,w2,w3,w65,w23],[w52,w11,w51,w3,w23,w67],[w11,w51,w2,w45,w23,w67],[w11,w2,w45,w23,w67],[w11,w51,w2,w3,w65,w23],[w52,w11,w2,w3,w23,w88],[w52,w11,w2,w3,w65,w23],[w2,w3,w23,w62],[w52,w89,w0,w3,w23,w67],[w89,w0,w2,w3,w65,w23],[w61,w89,w0,w2,w3,w23],[w52,w4,w0,w47,w23,w67],[w52,w4,w0,w3,w23,w90],[w52,w4,w0,w3,w23,w88],[w52,w4,w36,w0,w23,w67],[w52,w4,w0,w3,w65,w23],[w61,w52,w4,w0,w3,w23],[w4,w36,w0,w2,w65,w23],[w61,w4,w36,w0,w2,w23],[w52,w0,w3,w45,w23,w67],[w0,w2,w3,w45,w65,w23],[w61,w0,w2,w3,w45,w23],[w0,w85,w51,w3,w23,w67],[w61,w0,w51,w2,w3,w49],[w61,w36,w0,w51,w2,w3],[w0,w2,w3,w47,w23,w90],[w0,w2,w3,w47,w23,w88],[w0,w2,w3,w47,w65,w23],[w61,w0,w2,w3,w47,w23],[w61,w52,w36,w0,w2,w3],[w36,w0,w38,w2,w23,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 28) (nx := s17_x_4) (decHints s17_P 320 [2957813822353707264,1360725886845063708,16160061141170266876,4611902771639036992,7219919748903150142,17618635708845794380,14294660815590122625,5417564549432930772,17765968407270974077,6153625683828168240,2243489502457967889,12478168509910991538,2450166680500677924,4764892874187746091,1018919474364876480,13678033304339753771,14795751199557928274,35128492356857173,3612974464468451857,4527614142681658383,17403333022058603388,1234655857785315680,4916806971948254146,15380057863852142397,14060041438814660532,16239552760889946616,3629150492767167777,14047313706220901202,1228382690049110]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w0,w38,w2,w3,w23,w91],[w92,w0,w38,w2,w3,w23],[w0,w38,w2,w3,w65,w23],[w61,w0,w38,w2,w3,w23],[w0,w85,w2,w3,w65,w23],[w61,w0,w85,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 28) (nx := s17_x_4) (decHints s17_P 6 [11323714628]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ s17_d_5_1)
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 s17_l_5_1)
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5 : 70 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := [[w2,w3,w64,w23,w67],[w14,w2,w3,w23,w49,w67],[w36,w14,w2,w3,w23,w67],[w14,w2,w3,w65,w23],[w2,w3,w25,w23,w67],[w15,w2,w3,w23,w49,w67],[w36,w15,w2,w3,w23,w67],[w15,w2,w3,w65,w23],[w61,w15,w2,w3,w23],[w27,w2,w3,w23,w67],[w51,w2,w3,w10,w23,w67],[w52,w2,w3,w10,w23,w67],[w36,w2,w10,w23,w67],[w2,w3,w10,w65,w23],[w61,w2,w3,w10,w23],[w20,w2,w3,w23,w67],[w11,w51,w2,w3,w23,w67],[w52,w11,w2,w3,w23,w67],[w11,w2,w3,w65,w23],[w89,w0,w2,w3,w23,w67],[w93,w0,w2,w3,w23,w67],[w52,w4,w0,w3,w23,w67],[w4,w36,w0,w2,w23,w67],[w4,w0,w2,w3,w65,w23],[w61,w4,w0,w2,w3,w23],[w52,w0,w51,w3,w23,w67],[w0,w51,w2,w3,w45,w23,w67],[w0,w2,w3,w45,w23,w67],[w89,w0,w51,w2,w3,w23,w67],[w0,w51,w2,w3,w23,w49,w67],[w36,w0,w51,w2,w3,w23,w67],[w0,w51,w2,w3,w65,w23],[w61,w0,w51,w2,w3,w23],[w52,w0,w2,w3,w47,w23,w67],[w0,w2,w3,w47,w23,w67],[w52,w0,w2,w3,w23,w90],[w52,w0,w2,w3,w23,w88],[w52,w36,w0,w2,w3,w23,w67],[w52,w0,w2,w3,w65,w23],[w61,w52,w0,w2,w3,w23],[w0,w38,w2,w3,w23,w49,w67],[w0,w38,w2,w3,w23,w67],[w36,w0,w2,w23,w49,w67],[w0,w2,w3,w65,w23,w49],[w61,w0,w2,w3,w23,w49],[w0,w2,w3,w23,w91,w49],[w92,w0,w2,w3,w23,w49],[w36,w0,w85,w2,w3,w23,w67],[w0,w85,w2,w3,w23,w67],[w36,w0,w2,w3,w65,w23],[w61,w36,w0,w2,w3,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 70) (nx := s17_x_5) (decHints s17_P 1351 [2314885401432564226,147495087373295648,2216581643493965857,179370209173177374,5382032606837612546,2450314525245770748,54113878094782528,13918850844784214558,18166998495831073054,18167716763196399794,144713463617102034,8072142002071928864,17595834363046694146,12494711551340405777,3461245219398044748,16366696987159961630,5833585617219459936,16160623426010096131,1357483594792808496,11212663909957153294,13158152647152462259,16243396602834068259,10444900391086594494,15363277370020929077,14906313136670902018,144680486131057335,9042532608639548,6655472710505872642,12990828838760134415,17041342279627304,4039601653260755714,2464668571953595168,2463997432492515635,4704325371714274048,4448220476158640398,649660751888300864,1101486416354036659,15470394938287038708,3642332112560239407,12841365810970758674,3330911887409520885,3850851524730601185,12416671920736393487,16149925985776544851,16235752768591765281,2450523354889847329,1742361025579065376,15128154164997697544,180451994413097456,4251405792518159,18032959234979536898,153138882857337073,7715160878065233167,17429596987328688353,2508771902968951392,4747175699689828955,14042330385829069844,2451088582233881803,230860061495320902,211917694112088578,7057668530855870767,162132751827280624,2603646009012368398,3454531527432613698,18097202896383906083,12890142139717201094,6899249793649286959,18109553685836132689,1089397842869817682,3315545831708185425,17523519087328686307,296684294028668881,3387272128957259295,1204222659337126916,14002521316908818708,17303393322662830155,12948714343914294610,16353190147325491395,3687519772633817804,9444914498350094466,5841154376668286955,4549769423656137502,15006006879035003888,4900481603753742341,1386866750013833760,13416475285320642867,6788423285659546528,3724937647925490235,3612752164034920947,17734947445320974862,3617022873292714370,7871464436423388013,11795951770062495547,11593729162890785555,17576200605116840499,1531017135847908482,2306410486193734419,10588016464207684096,10589162578367477311,2248900611242405892,2531641345381176080,12838288100923487667,1376609700853033786,10615922434709349107,4774927091886146899,3551847120348914466,4557996059062389427,2234951249222194245,9079630408533001,17317167426044952802,9507710971630141315,17704613432510191155,2517782387249863584,2202701779919068124,3716583846005281115,18071145471422945621,58503946776370]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 51 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w14,w2,w3,w23,w67],[w15,w2,w3,w23,w67],[w2,w3,w10,w23,w67],[w11,w2,w3,w23,w67],[w4,w0,w2,w3,w23,w67],[w0,w51,w2,w3,w23,w67],[w52,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w49,w67],[w36,w0,w2,w3,w23,w67],[w0,w2,w3,w65,w23],[w61,w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 51) (nx := s17_x_6) (decHints s17_P 597 [2163382590713693969,3171026723189927963,8610161543427985424,121627005720538736,11169210543938474139,17806680641326124443,702598859180175377,780442472869323009,1278349878705495041,16244786019760708716,12682419184501333511,8478132567821060,16149910473361195537,9200722897807296,17591588047565152289,2319270386755433635,2450523608261386272,18428641851758936576,10023037279396826992,124042511189062023,13297872648812404107,15568662555157826440,9331665904368128501,39436300557794481,579573512923021515,1426429388020239307,2233815703739396979,2279018421662449916,13464368576090681629,3521148738508369921,1946628278340696606,17307344392388993164,1126816860194513088,12991547975464502333,3779668476058416132,13606201515888992308,1011814588666332160,4629925040719396939,3827966435481743584,3434862071815270431,14129045972869398801,341363665512898055,3188757173904651278,13019145365404629760,12723958379378424580,15856064928236425220,4629782883735756944,13745510465249611740,7776902740454501139,7716549676024837809,13669463579916450651,13668622455268942320,17158168514129146037,14186739122285240795,13623366547534044858,16559989979854]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 11 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 11) (nx := s17_x_7) (decHints s17_P 44 [9133630383604199617,15111777648673649009,15326225748011897264,2295669302397826232,230281489]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T := 2012576792965946350
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (39321,4,[0,3,2],false) := mkEqSlice (src := 0) (dst := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(13107,4,[0,3,2],false),(39321,4,[0,3,2],false),(65280,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1),(3,0,2)]),(0,[(3,0,1)]),(2,[]),(1,[(1,0,1)]),(3,[]),(1,[(3,0,2)]),(1,[]),(0,[]),(4,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s18_QM : List Nat := [1,16,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,4,10,11,7,8,9,1,2,5,6,12]]
def s18_d_3 : List (List Nat) := [[w53,w8,w3,w23],[w94,w8,w3,w23]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 3 [2048]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w8,w3,w23],[w53,w0,w2,w3,w23],[w94,w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 20 [151435746209563161,737795]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 26 [13219232589057757969,1691070943526929]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T := 551699372617238440
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(3855,4,[3,0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,256,512,1024]
def s19_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2]]
def s19_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 9 [530162477046752]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T := 551963255407966120
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (2863311530,6,[2,1,4,3],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (65535,6,[2,3,0,1],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (4042264335,6,[0,1,2,3],false) := mkEqSlice (src := 2) (dst := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (4278190335,6,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(572662306,4,[2,3,4],false),(3855,4,[3,0,1],false),(252641280,4,[3,0,1],false),(2852170240,3,[4,1,2],true),(3435921408,4,[0,2,3],false),(808464432,3,[0,3,4],false),(2863311530,6,[2,1,4,3],false),(3435973836,6,[0,2,3,4],false),(65535,6,[2,3,0,1],false),(4042264335,6,[0,1,2,3],false),(4278190335,6,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(3,0,3)]),(7,[(3,1,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,8,9,10,12,13,14,15,19,21,23,24,25,26],[0,1,2,4,6,11,16,17,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,256,512,1024,4096,8192,16384,32768,524288,2097152,8388608,16777216,33554432,67108864]
def s20_QM : List Nat := [1,2,4,16,64,2048,65536,131072,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,3,4,8,5,6,10,7,9,13,14,15,11,12]]
def s20_d_6 : List (List Nat) := [[w4,w0,w3,w23,w67],[w0,w2,w3,w23,w49,w67],[w36,w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 63 [16357845705112487393,3472521883302236944,1662215428599980768,531952659618345284,38346288042086]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 3 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 3) (nx := s20_x_6) (decHints s20_P 48 [1158855659326083409,1302688251355218194,9224410010236230400,19234]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T := 2303626359948713976
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (61455,5,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(21845,4,[2,3,1],false),(43690,4,[1,2,3],false),(13107,4,[2,3,0],false),(52428,4,[0,2,3],false),(61455,5,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12],[0,1,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096]
def s21_QM : List Nat := [1,2,4,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[4,0,1,2,3,5,6]]
def s21_d_5 : List (List Nat) := [[w0,w2,w95,w3,w23],[w0,w2,w3,w23,w49]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 20 [3607971403934146849,7210036]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 2 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 2) (nx := s21_x_5) (decHints s21_P 24 [4846754050154242337,6636355]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T := 272471935047697352
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,256,512]
def s22_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [53216]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T := 2016517502770355196
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (52275,4,[0,2,1],false) := mkEqSlice (src := 1) (dst := 3) s23_B s10_B s10_L (by decide +kernel)
def s23_Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[2,3,0],false),(65280,3,[2,1,0],true),(52275,4,[0,2,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,2,1)]),(2,[(0,0,2)]),(4,[]),(3,[(3,2,1)]),(2,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,1,0)]),(5,[]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096]
def s23_QM : List Nat := [1,2,1024,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,6,14,15,4,5,16,7,17,18,19,11,8],[20,22,23,9,10,21,24,12,25,26,13,27,28]]
def s23_d_3 : List (List Nat) := [[w96,w2,w3,w23],[w97,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w53,w2,w3,w31,w23],[w58,w53,w2,w3,w23],[w36,w53,w2,w3,w23],[w94,w2,w3,w31,w23],[w58,w94,w2,w3,w23],[w36,w94,w2,w3,w23],[w29,w2,w3,w31,w23],[w30,w2,w3,w31,w23],[w58,w0,w3,w31,w23],[w36,w0,w2,w31,w23],[w0,w2,w3,w98,w23],[w55,w0,w2,w3,w23],[w0,w2,w3,w99,w23],[w50,w0,w2,w3,w23],[w0,w2,w100,w3,w23]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 10 [69558427984]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 15 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w53,w2,w3,w23],[w94,w2,w3,w23],[w0,w2,w3,w31,w23],[w0,w2,w3,w23,w57],[w58,w0,w2,w3,w23],[w0,w2,w3,w23,w49],[w36,w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 15) (nx := s23_x_4) (decHints s23_P 145 [10973134048999184864,12991279228791949281,6559970288827909297,1018695372726013968,14644374185340774067,3750989694905877571,12840889606641230884,3693856256267854782,3760858636449238962,14051530051699139084,4766975238470906801,34]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 7 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 7) (nx := s23_x_5) (decHints s23_P 26 [10547713245656911888,25652371236369187]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T := 2232130624925867770
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096]
def s24_QM : List Nat := [1,4,256,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,3,2]]
def s24_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 7 [129443437536]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T := 864141364252511230
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[0,2,3],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048]
def s25_QM : List Nat := [1,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w0,w2,w3,w23]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 11 [2166761652007998944]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T := 279223039523028960
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (168430090,4,[3,4,1],false) := mkSlice (w := 1) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (15728880,4,[1,0,4],false) := mkSlice (w := 4) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (3342387,4,[4,0,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (4278190335,6,[0,2,1,3],false) := mkEqSlice (src := 3) (dst := 4) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (858993459,6,[3,0,4,2],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (16711935,6,[1,4,2,0],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(168430090,4,[3,4,1],false),(15728880,4,[1,0,4],false),(2290649224,4,[2,3,4],false),(1431655765,7,[1,2,3,4],false),(11141290,4,[1,2,4],false),(808464432,4,[0,3,4],false),(3342387,4,[4,0,2],false),(2863267840,3,[3,2,1],true),(4278190335,6,[0,2,1,3],false),(2863311530,7,[1,2,3,4],false),(858993459,6,[3,0,4,2],false),(4042322160,6,[1,0,3,4],false),(16711935,6,[1,4,2,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,2,3)]),(4,[]),(5,[]),(3,[(3,2,3)]),(3,[(0,1,3)]),(6,[]),(3,[(2,1,3)]),(3,[(1,0,3)]),(1,[(1,0,2)]),(3,[(1,0,3),(3,2,4)]),(7,[]),(3,[(3,0,3),(1,4,2)]),(8,[]),(1,[(3,0,2)]),(0,[(3,2,1)]),(9,[(3,0,3),(3,2,3)]),(3,[(0,1,3),(1,4,2)]),(3,[(2,1,3),(1,4,2)]),(9,[]),(3,[(3,0,1)]),(3,[(1,0,2)]),(10,[]),(9,[(3,0,3)]),(3,[(3,0,3)]),(3,[(2,1,2)]),(11,[]),(9,[(1,2,3)]),(12,[]),(9,[(3,2,3)]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25],[0,1,2,3,4,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,16777216,33554432]
def s26_QM : List Nat := [1,2,4,8,16,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 33 33 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,1,5,8,3,15,21,13,6,4,24,28,30,33,34],[17,7,9,10,35,36,37,38,39,29,32,11,14,16,40,41],[26,42,43,44,45,46,48,49,51,31,12,18,19,20,22,23],[25,27,47,50,52,53]]
def s26_d_5 : List (List Nat) := [[w0,w2,w3,w101,w57,w67],[w102,w0,w2,w3,w103,w67]]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 5 [135200]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 2 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w5,w0,w2,w3,w23,w67,w104],[w105,w5,w0,w2,w3,w23,w67],[w0,w2,w106,w3,w23,w57,w67],[w107,w0,w2,w3,w23,w57,w67],[w102,w0,w2,w3,w23,w67,w108],[w0,w2,w106,w3,w23,w67,w108],[w105,w0,w2,w3,w23,w67,w108],[w109,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w103,w67],[w102,w110,w0,w2,w3,w23,w67],[w110,w0,w2,w106,w3,w23,w67],[w107,w110,w0,w2,w3,w23,w67],[w110,w0,w2,w3,w23,w67,w104],[w105,w110,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w111,w67],[w0,w2,w106,w3,w23,w67,w104],[w105,w0,w2,w106,w3,w23,w67],[w0,w2,w3,w23,w101,w67],[w107,w105,w0,w2,w3,w23,w67],[w112,w0,w2,w3,w23,w67,w104],[w0,w2,w113,w3,w23,w67,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 2) (nx := s26_x_5) (decHints s26_P 214 [3531719318258593957,12903939945100519682,13889535728364294179,1234267859614564864,2288130096488260098,4747106342774509889,2327025243011420177,2026655232030937376,6582895627301208369,9367784305050386976,15159980776955675739,85904706590743808,6926573618946269790,2571593733281688834,9457040248608396051,8769]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 21 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w5,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w57,w67],[w0,w2,w3,w23,w67,w108],[w110,w0,w2,w3,w23,w67],[w102,w0,w2,w3,w23,w67],[w0,w2,w106,w3,w23,w67],[w107,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w67,w104],[w105,w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 21) (nx := s26_x_6) (decHints s26_P 482 [3738024938601205984,1288083232878764256,2454780661698124000,2368949342456373553,1301859482704589371,94823467637089294,1360668871406527201,12835278866954198548,16231327383575243561,423773076207362368,13489492617592897761,9520892328503950515,16226816980635753908,2378218503911047425,1572285345801573569,16216123146512718894,4018174263328379061,3316072140039275404,1009419852844248583,16152406822823792130,16171366002471264292,18304513311898787875,11179025197193784065,1011009602478453539,2162205971709960194,16154658260833283010,554470657221331155,4229458400546683790,15863966761042589746,16956874285008677717,4261038627666940501,15222592568341832770,9376684812229796377,1019661683736124960,3753211753547827801,14596415252919869958,11725736025511274910,4774981852457445673,1021686872418206939,402022]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 9 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 9) (nx := s26_x_7) (decHints s26_P 46 [8464330761690634101,12732151923043990359,12734403702882087091,13668913815590384314,20446429873]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T := 12297862462311155904
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (15728880,3,[0,1,4],false) := mkSlice (w := 4) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (4026593280,3,[0,1,4],false) := mkSlice (w := 12) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(15728880,3,[0,1,4],false),(4026593280,3,[0,1,4],false),(13369548,3,[0,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,11,14,15,17,19,21,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,12,13,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,4]]
def s27_d_4 : List (List Nat) := [[w114,w0,w3,w23,w67],[w107,w0,w2,w23,w67]]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 2 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 2) (nx := s27_x_4) (decHints s27_P 13 [352806633472528]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T := 121596081865752318
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (84215045,4,[1,4,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (251662080,4,[0,1,4],false) := mkSlice (w := 8) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (5570645,4,[1,2,4],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (858980352,3,[3,2,0],true) := mkSlice (w := 16) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(84215045,4,[1,4,3],false),(858993459,6,[0,2,3,4],false),(251662080,4,[0,1,4],false),(50529027,4,[0,4,3],false),(5570645,4,[1,2,4],false),(858980352,3,[3,2,0],true),(1426085120,4,[1,2,4],false),(1431655765,6,[1,3,2,4],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,2,1)]),(1,[(0,2,3)]),(4,[(1,0,1)]),(5,[]),(4,[]),(1,[(3,2,3)]),(6,[]),(7,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,21,23,24],[0,8,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216]
def s28_QM : List Nat := [1,256,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 12 12 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,2,1,5,7,4,8,3,12,11,6,13,14,10,9,15],[16]]
def s28_d_4 : List (List Nat) := [[w115,w0,w31,w65,w67]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 1 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w115,w0,w31,w23,w67],[w0,w3,w31,w65,w67],[w115,w0,w2,w3,w65,w67]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 1) (nx := s28_x_4) (decHints s28_P 25 [5859613513345999360,8871273443614]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 3 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w3,w31,w23,w67],[w0,w2,w3,w23,w67,w116],[w115,w0,w2,w3,w23,w67],[w0,w2,w3,w65,w67],[w105,w0,w2,w3,w67]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 3) (nx := s28_x_5) (decHints s28_P 119 [2168586578968989664,8246792414204465639,16153873382192988384,9255988078902933283,1384121660482797792,1613806380707616101,1448494513412845747,12998149061027553563,4472835592909140243,1970660]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 5 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 5) (nx := s28_x_6) (decHints s28_P 42 [6922190995599788320,73713467812515984,410216017456794369]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T := 273866132971911116
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,11,15),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(2863311530,6,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,6,7,8,9,10,12,13,14,15,18,19,22,23,24,25],[0,1,4,5,11,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,64,128,256,512,1024,4096,8192,16384,32768,262144,524288,4194304,8388608,16777216,33554432]
def s29_QM : List Nat := [1,2,16,32,2048,65536,131072,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w0,w2,w3,w23,w67]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [143328]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def stop_T := 4554053390668017390
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14),(4,32,48),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1407396358717445,4,[1,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148820867675914240,6,[5,3,1,2],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (9838113388281462784,3,[2,5,3],true) := mkSlice (w := 19) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4222124651642880,4,[0,1,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (65280,3,[0,1,2],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4042260480,3,[0,1,3],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (22518341739479120,4,[1,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (264913582878960,7,[0,5,3,1],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (93823560581120,4,[1,3,2],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (361700864190383365,6,[3,1,5,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131751843889152,3,[2,4,3],true) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214277877760,6,[0,2,4,1],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11068046444225730969,9,[4,5,3,0,2],false) := mkEqSlice (src := 0) (dst := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148914689804861440,6,[3,4,2,1],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (67555025202708480,4,[0,4,1],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,4,3,1,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (11936128518282651045,9,[4,3,5,0,1],false) := mkEqSlice (src := 0) (dst := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395258967641292,6,[2,5,4,0,3],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (67555025218437360,6,[0,4,1,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446744069414584320,8,[3,0,4,2,1],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6124895494649937920,3,[5,1,2],false) := mkSlice (w := 24) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (264913582817280,4,[0,3,1],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12297829381041378645,7,[4,0,3,1,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (93458488382720,3,[5,1,2],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(1407396358717445,4,[1,4,5],false),(4222189075169280,4,[0,1,4],false),(6148820867675914240,6,[5,3,1,2],false),(9838113388281462784,3,[2,5,3],true),(4222124651642880,4,[0,1,5],false),(65280,3,[0,1,2],false),(4042260480,3,[0,1,3],false),(1095216660480,4,[0,1,2],false),(22518341739479120,4,[1,4,5],false),(264913582878960,7,[0,5,3,1],false),(93823560581120,4,[1,3,2],false),(361700864190383365,6,[3,1,5,4],false),(4919131751843889152,3,[2,4,3],true),(71777214277877760,6,[0,2,4,1],false),(11068046444225730969,9,[4,5,3,0,2],false),(6148914689804861440,6,[3,4,2,1],false),(1030792151280,4,[0,1,5],false),(67555025202708480,4,[0,4,1],false),(6148914691236517205,8,[5,4,3,1,2],false),(11936128518282651045,9,[4,3,5,0,1],false),(14757395258967641292,6,[2,5,4,0,3],true),(67555025218437360,6,[0,4,1,5],false),(18446744069414584320,8,[3,0,4,2,1],false),(6124895494649937920,3,[5,1,2],false),(67553994426286080,4,[0,1,5],false),(264913582817280,4,[0,3,1],false),(12297829381041378645,7,[4,0,3,1,2],false),(93458488382720,3,[5,1,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[(2,2,0)]),(3,[]),(2,[(2,2,3),(3,4,1)]),(4,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(5,[]),(6,[]),(7,[]),(0,[]),(1,[(1,0,1)]),(8,[(0,1,2)]),(1,[(3,1,0)]),(9,[(1,0,3),(1,0,2)]),(9,[(1,0,3),(1,0,2),(0,5,1)]),(10,[]),(10,[(0,2,0)]),(2,[(2,2,3)]),(11,[(0,1,2)]),(12,[]),(8,[]),(13,[(2,0,3)]),(8,[(3,1,2)]),(2,[(2,2,1)]),(9,[(2,3,2),(0,2,1)]),(13,[(1,0,3)]),(13,[(1,0,3),(2,4,1)]),(9,[(1,0,3),(2,4,2)]),(2,[]),(2,[(1,2,0)]),(14,[(0,0,1),(1,2,5)]),(9,[(1,0,2),(3,3,4)]),(9,[(1,0,2),(2,3,2)]),(15,[(0,3,2),(2,3,0)]),(9,[(1,3,2),(0,4,1)]),(7,[(0,1,2)]),(14,[(0,3,4),(2,3,2),(1,2,0)]),(14,[(0,3,4),(2,3,2),(1,2,0),(0,7,1)]),(14,[(0,3,4),(2,3,2),(0,0,1),(1,2,7)]),(14,[(0,3,4),(0,3,1),(1,2,0),(0,7,1)]),(9,[(2,2,3)]),(9,[(2,3,2)]),(9,[(1,3,2)]),(13,[(2,3,1)]),(16,[]),(2,[(2,2,3),(2,2,1)]),(17,[]),(2,[(0,2,0)]),(2,[(3,2,0)]),(11,[]),(18,[(2,3,2)]),(19,[(1,3,4),(2,4,1)]),(14,[(0,3,1)]),(19,[(1,3,4),(0,4,2)]),(19,[(1,3,4),(2,5,1)]),(19,[(1,3,4),(0,5,2)]),(19,[(1,3,4),(1,1,0)]),(14,[(3,2,0)]),(19,[(1,3,4),(3,1,0)]),(14,[(3,1,3)]),(19,[(1,3,4),(0,0,2)]),(19,[(1,3,4),(3,0,2)]),(4,[(1,0,1)]),(9,[(1,0,3)]),(14,[(0,3,4)]),(9,[(1,0,3),(3,2,0)]),(9,[(1,0,3),(0,0,1)]),(18,[(2,3,4)]),(9,[(1,0,3),(3,0,1)]),(11,[(3,0,2)]),(14,[(0,3,4),(3,2,0)]),(20,[(3,4,2)]),(20,[(3,4,1)]),(11,[(0,3,2)]),(15,[(2,3,2)]),(11,[(3,3,2)]),(9,[(1,0,3),(0,4,1)]),(19,[(2,4,1),(1,1,0)]),(20,[]),(15,[]),(14,[(1,2,0),(0,5,1)]),(14,[(3,2,0),(3,5,1)]),(14,[(0,2,1),(2,3,5)]),(15,[(1,0,1)]),(14,[(3,0,1),(1,5,2)]),(9,[(1,0,2)]),(14,[(0,3,4),(0,0,1)]),(13,[]),(18,[(2,3,2),(0,1,0)]),(14,[(1,3,2),(3,4,5)]),(14,[(1,3,2),(0,4,5)]),(9,[(1,0,2),(0,4,1)]),(21,[]),(9,[(3,3,0),(1,4,2)]),(9,[(0,0,1),(1,2,4)]),(9,[(3,0,1),(0,3,1)]),(18,[(2,3,2),(0,5,0)]),(18,[(2,3,2),(3,2,0)]),(9,[(0,3,1)]),(14,[(0,3,4),(2,3,2),(0,6,1)]),(14,[(0,3,4),(2,3,2),(3,6,1)]),(9,[]),(14,[(0,3,4),(2,3,2),(3,2,1)]),(14,[(0,3,4),(2,3,2),(0,0,1)]),(14,[(0,3,4),(2,3,2),(3,0,1)]),(9,[(3,3,1)]),(2,[(0,2,3)]),(22,[(0,4,3),(2,4,2)]),(14,[(0,3,4),(0,3,1),(1,2,0)]),(14,[(0,3,4),(0,3,1),(3,2,0)]),(11,[(3,1,2)]),(9,[(1,3,1)]),(14,[(0,3,4),(3,3,1),(1,6,2)]),(14,[(0,3,4),(3,3,1),(3,2,0)]),(14,[(0,3,4),(3,3,1),(3,2,1)]),(14,[(0,3,4),(1,2,0)]),(14,[(0,3,4),(1,2,0),(0,6,1)]),(14,[(0,3,4),(3,2,0),(3,6,1)]),(14,[(0,3,4),(0,0,1),(1,2,6)]),(14,[(0,3,4),(3,0,1)]),(14,[(0,3,4),(3,0,1),(1,6,2)]),(7,[(2,1,2)]),(9,[(3,3,1),(1,4,0)]),(14,[(2,3,4),(1,2,0),(0,6,1)]),(14,[(2,3,4),(3,0,1),(1,6,2)]),(13,[(3,0,3)]),(23,[]),(9,[(1,3,2),(3,0,4)]),(9,[(1,3,2),(2,3,2)]),(18,[(2,3,2),(3,5,0)]),(14,[(2,3,2),(1,2,0)]),(24,[]),(14,[(2,3,2),(1,2,0),(0,6,1)]),(14,[(2,3,2),(0,0,1),(1,2,6)]),(14,[(0,3,1),(1,2,0),(0,6,1)]),(11,[(3,1,2),(3,0,2)]),(14,[(1,2,0),(0,5,1),(1,3,6)]),(25,[]),(19,[(1,3,4)]),(19,[(2,4,1)]),(19,[(0,4,2)]),(18,[(1,3,2)]),(19,[(1,1,0)]),(18,[(3,2,1)]),(19,[(3,1,0)]),(14,[(3,2,1)]),(19,[(0,0,2)]),(19,[(3,0,2)]),(14,[(2,3,4)]),(19,[(1,4,1)]),(14,[(1,3,2)]),(19,[(3,4,2)]),(26,[]),(14,[(0,0,1)]),(14,[(3,0,1)]),(22,[(1,1,2),(0,4,3)]),(14,[(1,3,0)]),(14,[(2,3,2)]),(22,[(1,1,2)]),(9,[(0,0,1)]),(15,[(0,3,2)]),(9,[(3,0,1)]),(14,[(3,3,1)]),(22,[(0,4,3)]),(14,[(0,3,4),(1,3,2)]),(14,[(0,3,4),(2,3,2)]),(14,[(0,3,4),(0,3,1)]),(22,[(2,4,3)]),(14,[(3,3,1),(0,3,4)]),(14,[(0,3,4),(3,2,1)]),(14,[(2,3,4),(2,3,2)]),(14,[(2,3,4),(1,2,0)]),(14,[(2,3,4),(3,2,1)]),(14,[(2,3,4),(3,0,1)]),(14,[(0,3,2),(3,5,1)]),(14,[(0,3,2),(1,2,0)]),(14,[(1,3,2),(3,2,0)]),(19,[(2,4,1),(1,5,3)]),(27,[]),(14,[(2,3,2),(0,5,1)]),(14,[(2,3,2),(3,5,1)]),(14,[(1,1,3)]),(14,[(1,2,0)]),(14,[(2,3,2),(3,2,0)]),(14,[(2,3,2),(0,2,1)]),(14,[(2,3,2),(3,2,1)]),(14,[(2,3,2),(0,0,1)]),(14,[(2,3,2),(3,0,1)]),(22,[(2,4,2)]),(19,[(0,4,2),(1,3,5)]),(9,[(0,3,1),(1,0,4)]),(14,[(3,3,2)]),(14,[(0,3,1),(1,2,0)]),(14,[(0,3,1),(3,2,0)]),(14,[(3,3,1),(1,5,2)]),(14,[(3,3,1),(3,2,0)]),(14,[(3,3,1),(3,2,1)]),(14,[(0,2,1),(1,3,5)]),(18,[]),(19,[]),(14,[]),(14,[(0,3,2)]),(22,[]),(22,[(1,4,2)]),(14,[(0,2,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,17,18,19,21,22,23,25,26,27,29,33,34,35,37,38,40,41,42,43,44,45,48,49,52,53,56,57,58,59,60,61],[0,4,8,12,14,15,16,20,24,28,30,31,32,36,39,46,47,50,51,54,55,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,8589934592,17179869184,34359738368,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,16,256,4096,16384,32768,65536,1048576,16777216,268435456,1073741824,2147483648,4294967296,68719476736,549755813888,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 207 207 8388607 41 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,3,8,0,5,2,11,10,9,89,21,30,17,22,80,42],[15,51,81,43,103,45,27,25,48,19,44,6,65,94,100,46],[20,52,107,128,18,13,26,32,54,37,4,165,204,74,73,12],[77,24,36,59,64,87,69,127,200,207,66,208,211,85,209,212],[213,210,227,229,230,231,246,49,251,82,133,169,214,218,222,223],[224,226,228,232,233,234,245,247,326,7,216,221,225,235,237,238],[239,240,244,112,219,220,236,242,248,252,253,254,255,258,260,76],[319,321,322,329,380,403,139,143,215,217,243,250,257,70,75,263],[268,289,302,331,337,341,108,346,347,388,241,249,256,259,72,262],[265,266,267,272,273,288,291,292,330,332,333,336,338,339,370,371],[124,377,395,406,419,152,163,202,71,264,269,270,271,274,275,282],[293,295,84,86,304,309,310,317,318,320,335,340,343,348,350,352],[356,366,368,375,378,379,381,382,383,384,132,387,389,392,405,408],[409,410,411,424,150,154,162,534,29,61,261,276,277,280,281,283],[284,285,287,297,298,299,300,301,305,306,316,98,323,327,334,344],[345,349,351,353,354,355,358,359,360,362,363,364,365,367,369,373],[374,376,385,390,391,393,394,396,402,404,407]]
def stop_d_4 : List (List Nat) := [[w117,w52,w1,w118,w119],[w117,w1,w120,w23,w118],[w117,w121,w3,w23,w118],[w117,w122,w3,w23,w123]]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w52,w1,w8,w35,w124,w119],[w52,w2,w8,w3,w125,w124],[w126,w2,w8,w3,w125,w124],[w127,w8,w3,w23,w67,w119],[w128,w129,w1,w8,w23,w67],[w52,w130,w129,w1,w8,w67],[w105,w129,w1,w120,w8,w23],[w52,w0,w1,w8,w131,w119],[w52,w0,w1,w8,w132,w119],[w0,w1,w120,w8,w23,w131],[w126,w0,w1,w2,w131,w119],[w126,w0,w1,w2,w132,w119],[w0,w1,w2,w133,w23,w131],[w126,w4,w0,w2,w131,w119],[w126,w0,w2,w32,w131,w119],[w126,w0,w2,w32,w132,w119],[w0,w2,w32,w133,w23,w131],[w126,w134,w0,w2,w131,w119],[w135,w2,w3,w23,w118,w119],[w2,w8,w3,w23,w132,w123],[w52,w136,w0,w2,w124,w119],[w0,w2,w137,w138,w119],[w128,w52,w0,w1,w2,w131],[w52,w0,w1,w120,w2,w131],[w117,w52,w0,w1,w104,w119],[w52,w1,w2,w131,w118,w119],[w139,w52,w1,w2,w131,w119],[w52,w0,w1,w131,w140,w119],[w117,w52,w0,w1,w131,w119],[w1,w120,w2,w23,w131,w118],[w139,w1,w120,w2,w23,w131],[w0,w1,w120,w23,w131,w140],[w117,w0,w1,w120,w23,w131],[w117,w1,w2,w23,w118,w119],[w1,w2,w23,w131,w123,w118],[w141,w0,w1,w2,w131,w119],[w142,w0,w2,w23,w132,w119],[w128,w52,w4,w0,w2,w131],[w52,w4,w0,w120,w2,w131],[w117,w52,w2,w3,w118,w119],[w117,w0,w120,w3,w23,w118],[w121,w2,w3,w23,w131,w118],[w117,w120,w2,w3,w23,w118],[w117,w120,w3,w23,w118],[w117,w0,w120,w3,w23,w140],[w0,w120,w143,w23,w131,w140],[w117,w122,w0,w3,w23,w119],[w117,w144,w3,w23,w118,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 38 [18163575985475486179,17077898211367060732,3373248965859405839,9868264901505807]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w117,w122,w3,w23,w118,w119],[w117,w2,w3,w23,w123,w118],[w2,w3,w23,w131,w123,w145],[w122,w2,w3,w23,w131,w123],[w146,w2,w3,w23,w131,w118],[w141,w0,w2,w143,w131,w119]]
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 10 [3895388647412949234]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 54 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w52,w1,w8,w35,w67,w119],[w1,w120,w8,w23,w35,w67,w119],[w1,w2,w8,w23,w35,w124,w119],[w2,w8,w137,w23,w67,w119],[w52,w105,w2,w8,w3,w35,w119],[w52,w2,w8,w3,w125,w67,w119],[w52,w2,w8,w3,w35,w124,w119],[w2,w32,w8,w23,w35,w124,w119],[w2,w8,w147,w23,w67,w119],[w126,w105,w2,w8,w3,w35,w119],[w126,w2,w8,w3,w125,w67,w119],[w126,w2,w8,w3,w35,w124,w119],[w2,w8,w148,w23,w35,w124,w119],[w2,w8,w3,w23,w125,w124],[w2,w8,w3,w138,w35,w119],[w1,w120,w8,w23,w67,w149,w119],[w1,w2,w8,w23,w67,w150,w119],[w2,w32,w8,w23,w67,w150,w119],[w2,w8,w3,w23,w67,w151,w119],[w52,w129,w1,w8,w23,w67,w119],[w129,w1,w120,w8,w23,w67],[w105,w129,w1,w2,w8,w23,w119],[w130,w129,w1,w2,w8,w23,w67],[w130,w4,w129,w2,w8,w23,w67],[w128,w129,w2,w8,w3,w23,w67],[w52,w130,w129,w2,w8,w3,w67],[w105,w129,w120,w2,w8,w3,w23],[w105,w129,w2,w32,w8,w23,w119],[w130,w129,w2,w32,w8,w23,w67],[w130,w134,w129,w2,w8,w23,w67],[w152,w129,w2,w8,w3,w23,w67],[w126,w130,w129,w2,w8,w3,w67],[w105,w129,w2,w133,w8,w3,w23],[w128,w0,w1,w8,w23,w67,w119],[w0,w1,w8,w23,w153,w67,w119],[w52,w0,w1,w8,w104,w119],[w52,w130,w0,w1,w8,w67,w119],[w52,w0,w1,w8,w23,w124,w119],[w154,w52,w0,w1,w8,w23,w119],[w0,w1,w120,w8,w23,w104,w119],[w105,w0,w1,w120,w8,w23,w119],[w152,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w155,w67,w119],[w126,w0,w1,w2,w104,w119],[w126,w130,w0,w1,w2,w67,w119],[w126,w0,w1,w2,w23,w124,w119],[w154,w126,w0,w1,w2,w23,w119],[w0,w1,w2,w133,w23,w104,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 54) (nx := stop_x_5) (decHints stop_P 183 [15087357832558895587,1374129969674603806,1004638279232065043,69302429885227488,1616248984219746003,4234759349010896086,1215746709752918031,6138424842925444592,1950369916909601761,16257041290655109557,1085650150480044272,1229378915047310100,1092985979274986767,1963839990258524004,1590108313843860751,1013625476231861806,18383427722738992143,2179476232611050320,39444422416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w105,w0,w1,w2,w133,w23,w119],[w0,w1,w2,w8,w23,w131,w119],[w0,w1,w2,w8,w23,w156,w119],[w0,w1,w2,w8,w23,w132,w119],[w0,w1,w2,w8,w23,w138,w119],[w126,w4,w0,w2,w104,w119],[w126,w130,w4,w0,w2,w67,w119],[w154,w126,w4,w0,w2,w23,w119],[w4,w0,w2,w8,w23,w131,w119],[w4,w0,w2,w8,w23,w138,w119],[w52,w0,w2,w8,w3,w131,w119],[w52,w0,w2,w8,w3,w132,w119],[w0,w120,w2,w8,w3,w23,w131],[w152,w0,w2,w32,w23,w67,w119],[w0,w2,w32,w23,w155,w67,w119],[w126,w0,w2,w32,w104,w119],[w126,w130,w0,w2,w32,w67,w119],[w126,w0,w2,w32,w23,w124,w119],[w154,w126,w0,w2,w32,w23,w119],[w0,w2,w32,w133,w23,w104,w119],[w105,w0,w2,w32,w133,w23,w119],[w0,w2,w32,w8,w23,w131,w119],[w0,w2,w32,w8,w23,w156,w119],[w0,w2,w32,w8,w23,w132,w119],[w0,w2,w32,w8,w23,w138,w119],[w126,w134,w0,w2,w104,w119],[w126,w130,w134,w0,w2,w67,w119],[w154,w126,w134,w0,w2,w23,w119],[w134,w0,w2,w8,w23,w131,w119],[w134,w0,w2,w8,w23,w138,w119],[w0,w2,w3,w23,w157,w124],[w126,w0,w2,w8,w3,w131,w119],[w126,w0,w2,w8,w3,w132,w119],[w126,w0,w2,w3,w131,w119],[w126,w2,w3,w158,w67,w119],[w126,w0,w2,w3,w132,w119],[w0,w2,w133,w8,w3,w23,w131],[w0,w2,w133,w3,w23,w131],[w0,w2,w3,w159,w104,w119],[w2,w8,w3,w23,w131,w118,w119],[w0,w2,w3,w23,w131,w145,w119],[w135,w0,w2,w3,w23,w131,w119],[w2,w8,w3,w23,w132,w160,w119],[w52,w136,w0,w2,w67,w119],[w136,w0,w120,w2,w23,w67,w119],[w136,w0,w2,w23,w124,w119],[w154,w136,w0,w2,w23,w119],[w52,w0,w1,w2,w35,w124,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 54) (nx := stop_x_5) (decHints stop_P 227 [10591972913958746819,2211586223132821200,3535354497023544848,2290979381677584556,17670929579465948161,3395172073235069937,3402526826547843088,2211603814656524784,14610554692184386350,9953536547791327738,2674859988045073962,3683420086648042427,1369396908818366015,3287383580069789985,9626412076101681,3536823393497876783,2391167364252115216,370284665718747330,13031008071601811539,17704519913604080113,1215993026589168141,60541543448851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w161,w2,w23,w67,w119],[w0,w1,w2,w138,w35,w119],[w52,w0,w2,w137,w67,w119],[w0,w120,w2,w137,w23,w67,w119],[w154,w0,w2,w137,w23,w119],[w162,w0,w2,w23,w67,w119],[w4,w0,w2,w138,w35,w119],[w52,w0,w2,w3,w125,w124],[w163,w0,w2,w23,w67,w119],[w0,w2,w3,w23,w164,w119],[w165,w0,w2,w23,w35,w124,w119],[w0,w2,w148,w138,w35,w119],[w41,w0,w2,w138,w35,w119],[w52,w0,w1,w2,w166,w119],[w167,w0,w1,w2,w23,w67,w119],[w0,w127,w2,w3,w23,w67,w119],[w128,w129,w0,w1,w2,w23,w67],[w52,w130,w129,w0,w1,w2,w67],[w105,w129,w0,w1,w120,w2,w23],[w52,w130,w4,w129,w0,w2,w67],[w52,w0,w85,w2,w168,w67,w119],[w52,w0,w1,w2,w169,w119],[w52,w170,w0,w1,w2,w67,w119],[w52,w0,w1,w2,w104,w119],[w0,w1,w2,w23,w171,w124],[w52,w0,w1,w85,w2,w104,w119],[w128,w0,w1,w2,w23,w153,w67],[w128,w52,w0,w1,w2,w104,w119],[w52,w0,w1,w2,w153,w104,w119],[w52,w130,w0,w1,w2,w153,w67],[w0,w1,w120,w2,w23,w153,w67],[w52,w0,w1,w120,w2,w104,w119],[w52,w0,w1,w2,w67,w131,w119],[w52,w0,w1,w2,w103,w104,w119],[w52,w0,w1,w172,w104,w119],[w52,w112,w0,w1,w104,w119],[w52,w0,w1,w2,w131,w104,w119],[w52,w0,w1,w2,w131,w119],[w173,w52,w0,w1,w2,w119],[w52,w174,w0,w1,w2,w67,w119],[w52,w1,w2,w158,w67,w119],[w52,w0,w1,w2,w175,w119],[w52,w0,w1,w2,w132,w119],[w0,w1,w120,w2,w23,w67,w176],[w0,w1,w120,w2,w23,w67,w131],[w0,w1,w120,w2,w23,w131,w104],[w0,w1,w120,w2,w23,w131],[w105,w0,w177,w1,w2,w23,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 54) (nx := stop_x_5) (decHints stop_P 348 [85006821984571409,1252303294303387908,7858239364114806294,2288131036919328017,1743034759664898556,4615821385461012510,2162080863676190996,3606873192791152660,12407735892226288323,3315002354395308963,306543847209697505,1239354200069062928,9466831468591320592,1095517317014556467,3679968721542123061,755947358308598241,3653285715067800072,1805662189818802179,17010956440428023809,77709281744445201,2215772202581892800,17330118758148738838,232251498843660049,2164277738827887548,3674954961369882881,4467853487281016336,9371424846668127027,3701416963563506624,3689287226502283039,3405558111086436480,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w130,w0,w177,w1,w2,w23,w67],[w0,w1,w2,w178,w104,w119],[w1,w2,w23,w67,w118,w119],[w117,w0,w1,w2,w23,w67,w119],[w1,w2,w23,w104,w118,w119],[w117,w0,w1,w2,w23,w104,w119],[w0,w1,w2,w23,w131,w118,w119],[w1,w2,w23,w131,w118,w119],[w139,w1,w2,w23,w131,w119],[w0,w1,w2,w23,w131,w140,w119],[w117,w0,w1,w2,w23,w131,w119],[w0,w1,w2,w23,w132,w160,w119],[w0,w1,w2,w23,w132,w179,w119],[w180,w0,w1,w2,w23,w132,w119],[w154,w181,w0,w1,w2,w119],[w128,w52,w4,w0,w2,w104,w119],[w52,w4,w0,w2,w153,w104,w119],[w52,w130,w4,w0,w2,w153,w67],[w52,w4,w0,w120,w2,w104,w119],[w52,w4,w0,w2,w131,w119],[w173,w52,w4,w0,w2,w119],[w4,w0,w120,w2,w23,w131],[w130,w4,w0,w177,w2,w23,w67],[w4,w0,w2,w178,w104,w119],[w52,w0,w2,w182,w104,w119],[w52,w0,w2,w3,w171,w124],[w0,w2,w182,w23,w171,w124],[w52,w0,w46,w2,w3,w131,w119],[w128,w52,w0,w2,w3,w131],[w128,w0,w177,w2,w3,w23,w67],[w52,w0,w120,w2,w3,w131],[w52,w130,w0,w177,w2,w3,w67],[w52,w0,w183,w2,w104,w119],[w52,w0,w2,w184,w3,w131],[w52,w2,w3,w67,w118,w119],[w52,w0,w185,w2,w104,w119],[w52,w2,w3,w104,w118,w119],[w117,w52,w0,w2,w3,w104,w119],[w52,w0,w2,w3,w131,w118,w119],[w52,w2,w3,w131,w118,w119],[w139,w52,w2,w3,w131,w119],[w52,w0,w2,w3,w131,w140,w119],[w117,w52,w0,w2,w3,w131,w119],[w0,w120,w2,w186,w3,w23,w131],[w105,w0,w177,w120,w2,w3,w23],[w120,w2,w3,w23,w67,w118],[w120,w2,w3,w23,w104,w118],[w0,w120,w2,w3,w23,w131,w118]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 54) (nx := stop_x_5) (decHints stop_P 381 [1228356871614828561,3535540184743731468,13889396186495914176,14043245016547115792,18358958018232323200,17649909523882389346,17951082273641120227,2273789960848809778,3386993630110744266,12914581276843778806,13898561584957537988,3386902594986262809,14180651877398203063,848050757394156228,3459624881923088144,10024919417444370563,77460048196798488,9232962707989070049,1009704480663666720,8284388136639795763,1085986535816498690,16144859380228207097,4445952293697887793,1306361703179629500,16149366414453576270,2453918710144962064,8074411048072999393,2170946964800977423,8224917807236958239,17447476212600478898,2495547394804042897,3612502288092900288,869512658222458124,1095234607133036069,832991977260]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w120,w2,w3,w23,w131,w118],[w139,w120,w2,w3,w23,w131],[w0,w120,w2,w3,w23,w131,w140],[w0,w120,w3,w23,w131,w140],[w117,w0,w120,w2,w3,w23,w131],[w117,w0,w120,w3,w23,w131],[w130,w0,w177,w2,w187,w23,w67],[w105,w0,w177,w183,w2,w23,w119],[w130,w0,w177,w183,w2,w23,w67],[w130,w0,w177,w2,w3,w178,w67],[w0,w2,w187,w178,w104,w119],[w0,w183,w2,w178,w104,w119],[w117,w0,w2,w3,w23,w118,w119],[w122,w0,w2,w3,w23,w131,w119],[w117,w2,w3,w23,w118,w119],[w144,w2,w3,w23,w131,w118,w119],[w2,w3,w23,w131,w118,w145,w119],[w122,w2,w3,w23,w131,w118,w119],[w2,w3,w23,w131,w123,w118],[w188,w0,w2,w3,w23,w131,w119],[w117,w0,w2,w3,w23,w140,w119],[w0,w2,w143,w23,w131,w140,w119],[w141,w0,w2,w3,w131,w140,w119],[w141,w0,w2,w3,w131,w119],[w0,w2,w3,w23,w131,w189,w140],[w190,w0,w2,w3,w23,w132,w119],[w0,w2,w3,w23,w132,w123],[w0,w2,w3,w23,w132,w189],[w0,w191,w2,w23,w138,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 54) (nx := stop_x_5) (decHints stop_P 265 [18243841374240836620,2883695768754092210,3882651264298520350,3418481123053097507,3418762116357629828,3409329396504471438,2246468282558130053,1300995003767607084,3410688368182166288,1004881275710194175,6128046867531902755,4540748893121818407,17358927019193271793,2362151215659427093,12736756443308683567,8715857531600243744,9385243179674066722,6705636665284502322,14069002261887159855,8267697382832146219,3619416710177755506,2570485703668527651,8234783759768150823,11259256102124129858,1605957767397604]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 221 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w2,w8,w23,w35,w67,w119],[w4,w2,w8,w23,w35,w67,w119],[w51,w2,w8,w3,w35,w67,w119],[w52,w2,w8,w3,w23,w35,w67,w119],[w52,w2,w8,w3,w35,w67,w119],[w120,w2,w8,w3,w23,w35,w67,w119],[w2,w32,w8,w23,w35,w67,w119],[w134,w2,w8,w23,w35,w67,w119],[w2,w192,w8,w3,w35,w67,w119],[w126,w2,w8,w3,w23,w35,w67,w119],[w126,w2,w8,w3,w35,w67,w119],[w2,w133,w8,w3,w23,w35,w67,w119],[w2,w8,w148,w23,w35,w67,w119],[w41,w2,w8,w23,w35,w67,w119],[w2,w8,w3,w23,w35,w104,w119],[w105,w2,w8,w3,w23,w35,w119],[w2,w8,w3,w23,w125,w67,w119],[w193,w2,w8,w3,w23,w67,w119],[w2,w8,w3,w23,w35,w124,w119],[w154,w2,w8,w3,w23,w35,w119],[w1,w2,w8,w23,w67,w149,w119],[w52,w2,w8,w3,w23,w67,w149,w119],[w120,w2,w8,w3,w23,w67,w149,w119],[w2,w32,w8,w23,w67,w149,w119],[w126,w2,w8,w3,w23,w67,w149,w119],[w2,w133,w8,w3,w23,w67,w149,w119],[w194,w2,w8,w3,w23,w67,w119],[w130,w2,w8,w3,w23,w67,w149,w119],[w2,w8,w3,w23,w67,w150,w119],[w129,w1,w2,w8,w23,w67,w119],[w4,w129,w2,w8,w23,w67,w119],[w52,w129,w2,w8,w3,w23,w67,w119],[w129,w120,w2,w8,w3,w23,w67],[w129,w2,w32,w8,w23,w67,w119],[w134,w129,w2,w8,w23,w67,w119],[w126,w129,w2,w8,w3,w23,w67,w119],[w129,w2,w133,w8,w3,w23,w67],[w129,w2,w8,w3,w23,w104,w119],[w105,w129,w2,w8,w3,w23,w119],[w130,w129,w2,w8,w3,w23,w67],[w52,w0,w1,w8,w23,w67,w119],[w0,w1,w120,w8,w23,w67,w119],[w126,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w133,w23,w67,w119],[w0,w1,w2,w8,w23,w104,w119],[w105,w0,w1,w2,w8,w23,w119],[w130,w0,w1,w2,w8,w23,w67,w119],[w0,w1,w2,w8,w23,w124,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1260 [16227333033977124374,3535342274000055648,6995798175232569649,17391513495964561649,1009135143539368288,1591372841878229483,3679778507389824022,13480995588702003643,17389257910666007857,16279775848454034960,12776977404088356356,3521534381657223521,12781606150945845527,1585320958109093398,1015014232717398369,1347105595552166235,12760299864786525966,7017506602867579666,1593728924029871633,17402768735673332155,17429418320533524977,1004789895063007715,1015052509798019987,6995779281100149523,16254319405689823510,1374463262450954594,1590158890558907155,1373055909492896091,3521557623171253011,4907711267665695002,13129043339937650267,17538624679045042021,16077393288126227441,13129043385931164720,16426364445000994658,5901493310495563622,1007169946893807893,13118440425530702593,13479282349301898006,14199774150460125627,2446505022409919548,5548535188339833779,1953255253475195183,1996118261779815355,6150533154012642094,1499945035255318753,12779838833157943519,13914383289758640918,5426295625194741265,1279332157223911649,1236753886068741151,6597230509919262133,1207212211820718865,6563186193076965789,1320035569603072437,7285510721412767003,1960207104489927093,13889296634256268555,1216452434569835184,4752793777284143884,1290828509416276191,1953167075129029919,7039320882880298655,1953327603002749110,7013524206719277909,12784419588902224609,1126147717612027158,12110081674877865495,1165894304797208993,1157475813602470577,11598487653004059215,77995090343039003,1016141853060960689,1810198679510257500,4473796376873932334,11686746608439923051,2169287436405891489,1923875027420504555,1454400699976839601,1014206710083884302,5889407594642937135,1219262853673443646,1016561288459918875,2192041040500424845,5738133177640482591,17661916088330375922,12804221580233128864,17753666575571991483,12894420918435647360,3943952430713286587,6582874192787939551,7017186497714779695,7362090300918798061,4568369860572098835,11771341614853616383,1568874584663456348,6655376617923612577,63432317820640412,7147515707733511952,3412340225491537974,6995887605275815949,17509484975796323569,1034761128305890067,1250660596334014480,1375473738820030811,4517498972097879571,3538438501189422611,1110374410576144,16552448721251856737,7162435285938363200,13146553658809660915,3736896314616261477,1598520843989939046,4551873621433322799,11767146257276928735,13092221525481688739,6589604302887204085,12811152412654152283,18812560343205]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w154,w0,w1,w2,w8,w23,w119],[w126,w4,w0,w2,w23,w67,w119],[w4,w0,w2,w133,w23,w67,w119],[w4,w0,w2,w8,w23,w104,w119],[w130,w4,w0,w2,w8,w23,w67,w119],[w154,w4,w0,w2,w8,w23,w119],[w195,w0,w2,w8,w3,w23,w67],[w0,w51,w2,w8,w3,w104,w119],[w128,w0,w2,w8,w3,w23,w67,w119],[w0,w2,w8,w3,w23,w153,w67,w119],[w52,w0,w2,w8,w3,w23,w104,w119],[w52,w0,w2,w8,w3,w104,w119],[w52,w105,w0,w2,w8,w3,w23,w119],[w52,w0,w2,w8,w3,w196,w67,w119],[w52,w130,w0,w2,w8,w3,w67,w119],[w52,w0,w2,w8,w3,w23,w124,w119],[w154,w52,w0,w2,w8,w3,w23,w119],[w0,w120,w2,w8,w3,w23,w104,w119],[w105,w0,w120,w2,w8,w3,w23,w119],[w126,w0,w2,w32,w23,w67,w119],[w0,w2,w32,w133,w23,w67,w119],[w0,w2,w32,w8,w23,w104,w119],[w105,w0,w2,w32,w8,w23,w119],[w130,w0,w2,w32,w8,w23,w67,w119],[w0,w2,w32,w8,w23,w124,w119],[w154,w0,w2,w32,w8,w23,w119],[w126,w134,w0,w2,w23,w67,w119],[w134,w0,w2,w133,w23,w67,w119],[w134,w0,w2,w8,w23,w104,w119],[w130,w134,w0,w2,w8,w23,w67,w119],[w154,w134,w0,w2,w8,w23,w119],[w197,w0,w2,w8,w3,w23,w67],[w0,w2,w192,w8,w3,w104,w119],[w0,w2,w3,w23,w198,w104,w119],[w105,w0,w2,w3,w23,w198,w119],[w0,w2,w3,w23,w157,w67,w119],[w0,w2,w3,w23,w198,w124,w119],[w154,w0,w2,w3,w23,w198,w119],[w152,w0,w2,w8,w3,w23,w67,w119],[w0,w2,w8,w3,w23,w155,w67,w119],[w126,w0,w2,w8,w3,w23,w104,w119],[w126,w0,w2,w8,w3,w104,w119],[w126,w105,w0,w2,w8,w3,w23,w119],[w126,w0,w2,w8,w3,w196,w67,w119],[w126,w130,w0,w2,w8,w3,w67,w119],[w126,w0,w2,w8,w3,w23,w124,w119],[w154,w126,w0,w2,w8,w3,w23,w119],[w152,w0,w2,w3,w23,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1096 [12276272561081677281,12330589829751181761,444590827926384897,1250612017831612924,3110692303228897371,11469308237691662817,9261753851107596799,63333522802342926,10250438497442824330,1291211574938626840,233953058382668267,16939251053029786081,18010054296454828161,14893785575138255232,13741856797041433617,13118994529398033950,15433051128248410155,9238619390715174498,7360080474136557611,1591475006210249569,1277633831743441686,1156213310127214851,7132029938134241723,2377962241658003584,148666094296576336,1016887595484930507,1004353415492526539,1153517510963433972,3100184021717882207,1159132650808939266,14707385133334233585,1612010198219575539,111194843959582485,17366451959570059541,15784024997300328053,1240285275732644640,1294485848512467291,17753479937980961462,6633260276004708119,14250993804425494792,17371985844412676661,7053025355503992615,3596992990512289297,11243473575305488,5023233675182666081,3887559870727132251,3870458985798037734,14988963856391035747,9380736065441427811,11877358060778297328,6571696468385206778,11939546580272521998,2158879108398709248,1919062637570298225,45200858839850030,1237359676824628097,16336995139464835350,1346315368803281760,1046101587529771819,11637549910106302556,16105180206004338913,5625020200800259648,3103309326227018219,6565140907168764591,13911039909913774833,1215755238610239835,2211649022114128268,15051570825508426177,2318146656401653526,2189547858527239088,13270841697121810077,1374554617193571122,1239349810345415009,3125797420724046614,16379059341828496915,1237558760185204752,5913540913350582613,3630801124134888002,1378102458167210498,9444382739563941395,17447246588734022435,2369774018559091306,145996994269315872,423656214381072672,1517715352016388353,17795150099229127408,13171642519229915192,13105757906241524066,12758837811307286044,1287778466059594482,3900881377506678302,9170157739981220705,17446730284081560305,17366251226742497157,3473686059958960021,3399004829917258536,48413581]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w2,w3,w23,w155,w67,w119],[w126,w0,w2,w3,w23,w104,w119],[w126,w0,w2,w3,w104,w119],[w126,w105,w0,w2,w3,w23,w119],[w126,w0,w2,w3,w196,w67,w119],[w126,w130,w0,w2,w3,w67,w119],[w126,w0,w2,w3,w23,w124,w119],[w154,w126,w0,w2,w3,w23,w119],[w0,w2,w133,w8,w3,w23,w104,w119],[w105,w0,w2,w133,w8,w3,w23,w119],[w0,w2,w3,w23,w199,w67,w119],[w0,w2,w133,w3,w23,w104,w119],[w105,w0,w2,w133,w3,w23,w119],[w0,w2,w3,w23,w159,w67,w119],[w200,w0,w2,w3,w23,w104,w119],[w105,w200,w0,w2,w3,w23,w119],[w130,w200,w0,w2,w3,w23,w67],[w0,w2,w8,w3,w23,w131,w119],[w0,w2,w8,w3,w23,w156,w119],[w2,w8,w3,w23,w158,w67,w119],[w201,w0,w2,w8,w3,w23,w67,w119],[w202,w0,w2,w8,w3,w23,w67,w119],[w202,w0,w2,w3,w23,w67,w119],[w0,w2,w8,w3,w23,w132,w119],[w0,w2,w8,w3,w23,w138,w119],[w136,w0,w2,w23,w67,w119],[w52,w0,w1,w2,w35,w67,w119],[w0,w1,w120,w2,w23,w35,w67,w119],[w193,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w35,w124,w119],[w154,w0,w1,w2,w23,w35,w119],[w0,w2,w137,w23,w67,w119],[w52,w4,w0,w2,w35,w67,w119],[w4,w0,w120,w2,w23,w35,w67,w119],[w193,w4,w0,w2,w23,w67,w119],[w154,w4,w0,w2,w23,w35,w119],[w203,w2,w3,w23,w35,w67,w119],[w52,w0,w2,w3,w35,w104,w119],[w52,w105,w0,w2,w3,w35,w119],[w52,w46,w2,w3,w35,w67,w119],[w52,w0,w2,w148,w35,w67,w119],[w52,w41,w0,w2,w35,w67,w119],[w52,w0,w2,w3,w125,w67,w119],[w193,w52,w0,w2,w3,w67,w119],[w52,w0,w2,w3,w35,w124,w119],[w154,w52,w0,w2,w3,w35,w119],[w0,w2,w148,w23,w198,w67,w119],[w41,w0,w2,w23,w198,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1479 [2378243676397777427,2689460499315393467,1239194561271632686,7112892547713869138,14638406803598237985,2819560294268929553,7016928045816733982,13479887294872358991,1900275375064944993,16384150845782149906,16342241572204720736,153371985699845728,12763503392146649616,2306438949046051356,1093163239587520993,12696416118147643901,13484340569897963057,2440707605895458594,2507134043802648098,148903011548135696,1522798616336339232,15471537157658803969,2431452176287027960,3039947482028708627,2473969494125649955,17511403693293052208,3612786864591452163,4675517005834560850,432938351775179330,3081343671067415539,12948184490494337587,17375195441221677331,1216587773358514519,9160656104373883678,1314508006889632021,12745768734250111202,2522897993382959905,144715187444589106,3612364618253185586,806393384418857762,13525669631100707059,13488487261639155195,8499805129651871539,12919847320323927995,17454367957300748347,891478938937843559,6610076695866245307,5827406357521818037,2023511382950204627,153127576129241519,13524790284076074868,1225844496673224117,3546108760025019064,5842875167840341520,446227702061796961,17366833123906753835,3608289852674552183,15124908297553061202,14104072705530377833,12662920717961972796,12808869781620596984,13964184933076264443,2157922351327163578,12818847628106298146,9795813521478734059,16262809429038157133,31839650991961425,2594671578592948077,1016499715809739330,3543827913904415579,3544665170531201078,12618544762213249328,16069691624326893578,3896681239053791520,16145946798004068638,13813830054371681,17293839272621577745,17446364495901430698,1153820772022682368,3679215624543866369,2175295434703220046,16394525386833083311,72307186991839955,1153816575950651617,913971102506553345,1600483292358968033,1374548841019269987,7149101639161600787,2139749622564630369,3896567381173342947,16074949803089552230,12766313056677466929,16274585370678930206,9305015109564633778,2159495130037755567,3322018321489465667,1741501142808922136,1058816838860762398,1383131849669521792,36587615530520590,16216902680613827329,2391730334075130161,1153450726736994531,1157760323798568961,152586587478114527,7143340344025027088,437115401397199872,16222298062271460894,16366416539280281091,3536188952980894225,2175822538306822422,1373934603564311329,1603547700322705697,2467430219007459474,7930840119313050495,2463786823769391634,11893431636184932835,2531601296369132032,2801559716150501946,2162032738398392853,3594191228421350881,16222267268746047843,14199270598565232673,1153517517506032097,18]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w2,w204,w3,w23,w67,w119],[w205,w0,w2,w3,w23,w124,w119],[w154,w205,w0,w2,w3,w23,w119],[w177,w2,w3,w23,w35,w67,w119],[w0,w2,w3,w178,w35,w67,w119],[w0,w2,w3,w23,w206,w67,w119],[w165,w0,w2,w23,w35,w67,w119],[w193,w0,w2,w148,w23,w67,w119],[w0,w2,w148,w23,w35,w124,w119],[w154,w0,w2,w148,w23,w35,w119],[w0,w207,w2,w23,w35,w67,w119],[w193,w41,w0,w2,w23,w67,w119],[w154,w41,w0,w2,w23,w35,w119],[w0,w2,w3,w23,w125,w124],[w0,w2,w3,w138,w35,w119],[w0,w1,w2,w23,w166,w119],[w52,w0,w2,w3,w166,w119],[w52,w94,w0,w1,w2,w67,w119],[w52,w208,w0,w2,w3,w67,w119],[w0,w1,w120,w2,w23,w67,w149,w119],[w0,w1,w2,w23,w67,w150,w119],[w0,w2,w3,w23,w209,w67,w119],[w0,w2,w3,w209,w67,w119],[w177,w2,w3,w23,w67,w149,w119],[w210,w0,w2,w3,w23,w67,w150],[w0,w2,w3,w23,w67,w151,w119],[w52,w129,w0,w1,w2,w23,w67,w119],[w129,w0,w1,w120,w2,w23,w67],[w129,w0,w1,w2,w23,w104,w119],[w105,w129,w0,w1,w2,w23,w119],[w130,w129,w0,w1,w2,w23,w67],[w52,w4,w129,w0,w2,w23,w67,w119],[w4,w129,w0,w120,w2,w23,w67],[w4,w129,w0,w2,w23,w104,w119],[w130,w4,w129,w0,w2,w23,w67],[w129,w0,w2,w3,w23,w171,w67],[w128,w129,w0,w2,w3,w23,w67],[w52,w129,w0,w2,w3,w104,w119],[w52,w130,w129,w0,w2,w3,w67],[w129,w120,w2,w186,w3,w23,w67],[w129,w0,w2,w3,w23,w211,w67],[w129,w0,w120,w2,w3,w23,w104],[w105,w129,w0,w120,w2,w3,w23],[w52,w0,w2,w3,w168,w67,w119],[w212,w0,w120,w2,w3,w23,w67],[w52,w0,w1,w2,w3,w104,w119],[w52,w0,w1,w2,w168,w67,w119],[w0,w1,w2,w23,w169,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1460 [1235822551306928899,2689307731875279491,12746069729315332659,1005115372198694453,3616451125184683794,1025188679864421875,1662073544146752785,77889472721585457,2657440443810074894,9084608241416089856,2525976309806276882,3554222881511694355,1158270642870686225,3468146724137447811,1600485836140712225,3522205295677804558,3593608646125556070,3594156017776132121,3404159472380215571,2563425543226805817,16366966029698347555,16069125018465919744,16145405846012037681,1288047408008007699,1225932607927488022,1253743290856904246,16225908350373994006,2369175008144646434,1239863956851531282,1314508894790095072,16069404471288074242,16408850827009998160,18316936890530455330,1275929304896834310,16163665633773683984,2396099680281292817,122727603873260257,16191318031217603039,7637208855286849,3544665170530677169,3472328287881060400,3593905573804957744,437241552875553536,1801605952100313886,12610360852001198110,1157435128959216415,16360111866115121216,16211534791801045249,63331943814594833,1855819454385627665,1025066028777607580,4687134579544603073,17409871352318669896,11241886493666501063,2396218746575466512,5787989824203993393,2067508544873377346,2604018760702761796,1274829942740492800,12948195554479975954,1305112681573913619,4904788677944819995,12889894915442615323,16236903229539684881,2384675251428635014,4472326292583430113,12767443131282116114,16087434066499014193,4787645090269118560,1954075920260154142,4909821139458671396,4566959851452969045,2238344050298117893,1611181853541658886,8138309929222811155,28131365673244689,3683402436793413635,1153220640539611392,3314941539670929888,16259413725622275,3098529554028822755,378073674093037119,9290929371729440110,1272847499132798982,1765719415147571435,1774841670087391262,16221411779225411807,1156897076139862785,16969590345529237008,16764838246777602300,1083257009706926083,2382407194121515705,3319769965626741329,14112383494656544,6048544997537284130,153421463370732072,1013923512679669264,9080349763642986512,17537262698187522082,2455044607303958503,16876019361117119201,1375045944204073760,2441269856694375230,2428058546131243553,4549198692010308146,3464165456185003510,4467852511808323600,3468666719838473729,10016902947559997664,27310083755229323,626020003049693227,17527451202349187211,13835451693348565019,3328969433954725890,12745239933295145265,17356925947410918974,216227620760798237,81801264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w52,w213,w0,w1,w2,w67,w119],[w0,w1,w120,w2,w23,w67,w214,w119],[w0,w1,w2,w23,w67,w215,w119],[w212,w0,w1,w120,w2,w23,w67],[w52,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w216,w119],[w195,w0,w1,w2,w23,w67],[w0,w1,w51,w2,w104,w119],[w203,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w57,w104,w119],[w105,w0,w1,w2,w23,w57,w119],[w0,w1,w2,w23,w171,w67,w119],[w0,w1,w2,w23,w57,w124,w119],[w154,w0,w1,w2,w23,w57,w119],[w52,w0,w46,w1,w2,w23,w67,w119],[w52,w0,w1,w85,w2,w23,w67,w119],[w128,w52,w0,w1,w2,w23,w67,w119],[w128,w0,w1,w2,w23,w67,w119],[w52,w0,w1,w2,w23,w153,w67,w119],[w0,w1,w2,w23,w153,w67,w119],[w52,w0,w1,w120,w2,w23,w67,w119],[w52,w0,w1,w2,w23,w104,w119],[w52,w0,w1,w2,w67,w104,w119],[w52,w0,w1,w2,w104,w119],[w61,w52,w0,w1,w2,w67,w119],[w52,w105,w0,w1,w2,w23,w119],[w52,w0,w1,w2,w196,w67,w119],[w52,w130,w0,w1,w2,w67,w119],[w52,w0,w1,w2,w23,w124,w119],[w154,w52,w0,w1,w2,w23,w119],[w0,w2,w217,w23,w67,w119],[w0,w1,w2,w23,w218,w119],[w0,w1,w2,w23,w67,w219,w119],[w0,w1,w2,w23,w67,w176,w119],[w114,w0,w1,w120,w2,w23,w67,w119],[w0,w1,w2,w23,w211,w67,w119],[w128,w0,w1,w120,w2,w23,w67,w119],[w220,w0,w1,w120,w2,w23,w67,w119],[w0,w1,w120,w2,w23,w67,w104,w119],[w0,w1,w120,w2,w23,w104,w119],[w105,w0,w1,w120,w2,w23,w119],[w0,w177,w1,w2,w23,w67,w119],[w0,w1,w2,w221,w23,w67,w119],[w0,w1,w2,w23,w178,w67,w119],[w210,w0,w1,w2,w23,w104,w119],[w105,w210,w0,w1,w2,w23,w119],[w130,w210,w0,w1,w2,w23,w67],[w0,w1,w172,w2,w23,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1413 [16145654438751977951,7124769505888186672,1241890364336549902,36046471131624604,15786176881075880163,3687888650364780801,13842855689978112,3882243631907363841,293085892027888401,216507045191443998,3544665182067355918,3332295251228438830,16149366205326569520,14883196357509169,3738040480664059955,3652423919957587502,3459642211865473070,3544668476880970496,217064486550384689,3459679363850437379,85958794676396288,16240437665503207651,85903613609514592,1009106358970265857,1459240909392630257,193764062541127232,1009056168471636750,4035508052049387581,220922895157813296,17329008431836376579,723667370390454315,11592542109284107450,16153269083171347200,1170390743185952786,1593712683952155408,3868609755335495155,37187613875761843,14374179097296650,17330965931973713923,3316906893789683554,17892540600061976621,9228741390454706149,220130333524427523,4469892290530979331,3536236034562940675,7052708570635055107,3463324051823419654,1246116891328569412,91727080084005259,1155368881629697025,10053193186455986047,6889107687497839072,2030860674712006669,16767183308070194673,17357318202174210304,40293738702159638,1215996440280190736,72586678187979008,15051874600360207390,6921222291024260611,2162576450843770894,16147920442842194403,5472205615605482160,1288048073269843936,6980566159738212832,3459560425669951240,16357130493167685855,3395157460014968992,13874335940561210871,10019955810316726283,4012397171705279,4470316421486366465,12682600604629937665,1649182861913296392,16155356404046299923,216985450087265200,5621340059228898051,217038178883932899,217020518512192270,216227620760795918,4053487266090201136,3765256682970604596,4691133434578396212,13041104089331286292,5405931566868415620,16443825646378927344,1459473885095296000,4224835792668393486,3143566279509147953,16186113945522708704,17307579864843359665,11656716363045576949,15344830533719560684,3534869271394988336,1291459983095365680,17564057102009237996,6576856602596077608,2248971001978028996,12682984703384751612,1428169110256295434,3720309335181367822,3392066068634743040,11601738556607766040,75065939783250864,16157646632775516462,16154418121509371952,12687505470903940020,1158516026198994954,216272912215049359,17299171328119608078,1157443808296894536,8954761737534512641,12730325755426299920,8133286538688606218,16153623332619397891,3256114284491275252,3246541196547271984,3545143664492745472,3459067159514452292,2216947580292623377]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w1,w2,w23,w67,w131,w119],[w0,w1,w172,w2,w23,w104,w119],[w112,w0,w1,w2,w23,w104,w119],[w0,w1,w2,w23,w131,w104,w119],[w0,w1,w2,w23,w131,w119],[w173,w0,w1,w2,w23,w119],[w0,w1,w222,w2,w23,w67,w119],[w0,w1,w2,w23,w104,w119],[w0,w1,w2,w23,w156,w119],[w1,w2,w23,w158,w67,w119],[w0,w1,w23,w223,w67,w119],[w201,w0,w1,w2,w23,w67,w119],[w201,w0,w1,w23,w67,w119],[w0,w1,w2,w23,w175,w119],[w0,w1,w2,w23,w132,w119],[w0,w1,w224,w2,w23,w67,w119],[w154,w0,w1,w2,w225,w23,w119],[w154,w0,w1,w224,w2,w23,w119],[w0,w1,w2,w23,w138,w119],[w4,w203,w0,w2,w23,w67,w119],[w4,w0,w2,w23,w171,w67,w119],[w154,w4,w0,w2,w23,w57,w119],[w52,w4,w0,w46,w2,w23,w67,w119],[w128,w52,w4,w0,w2,w23,w67,w119],[w128,w4,w0,w2,w23,w67,w119],[w52,w4,w0,w2,w23,w153,w67,w119],[w4,w0,w2,w23,w153,w67,w119],[w52,w4,w0,w120,w2,w23,w67,w119],[w52,w4,w0,w2,w104,w119],[w52,w130,w4,w0,w2,w67,w119],[w154,w52,w4,w0,w2,w23,w119],[w4,w0,w2,w23,w211,w67,w119],[w4,w0,w120,w2,w23,w104,w119],[w4,w0,w177,w2,w23,w67,w119],[w4,w0,w2,w23,w178,w67,w119],[w4,w210,w0,w2,w23,w104,w119],[w130,w4,w210,w0,w2,w23,w67],[w4,w0,w2,w23,w131,w119],[w173,w4,w0,w2,w23,w119],[w4,w0,w2,w23,w138,w119],[w0,w2,w3,w226,w104,w119],[w52,w5,w0,w2,w3,w104,w119],[w52,w0,w2,w3,w104,w119],[w203,w0,w51,w2,w3,w67,w119],[w227,w0,w2,w3,w67,w119],[w228,w0,w2,w3,w104,w119],[w203,w0,w2,w182,w23,w67,w119],[w55,w203,w0,w2,w23,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1791 [7981376890910720835,229736564521435953,1855235444905529215,3714910054097554767,6272934919924617696,16231276810337130003,1157074442891890736,1377751024723620894,3538056976274243889,17590519261762162192,13829449578560217366,4036138699419216954,2216456026103754800,216893976998581647,16375107899189379075,2158037203219060210,3675850769967071062,3675834704356618464,16130766603979644976,3459641953074727265,16149363184622371584,135440058516774417,3546268755772369790,1369109890339975393,1360999686733946910,16937478560326804243,2237729376320029411,14474622203305517373,16437583871318168825,5683576049565908481,3472328297268031712,16149366278389821664,3459609144959446577,3544735555095900465,228276335769825585,14548944067691267,4026251120987877379,4689425896661070609,16442645722852372960,14388222958460417,3473458860497313347,216225765638811184,3328495674128871472,3471781292145652017,2167159343620829232,3810098267522347488,13776010367605030702,3473202261184998462,13766944422388499203,12961619268146818101,18235409156414832692,1243297250448119315,1154523565527217171,16256940333769953601,2211620651819340100,130394451210781710,13912820883101122716,1014947198239968793,43914563369058320,11251673855138841617,2179989162819219679,136337261847032800,16242813683294405694,1015561913810682114,38281181387230746,6942377080126600,1734317585987575825,727962574259738753,36463164258443566,17918591472370455217,12105952952544430184,12360887737265324312,3238417622651939720,2290221184514033551,1201065511328154108,11532098520019024568,3110733397471591080,5443463660303166225,1779250799973152399,13308438977335692075,1346905446701775026,13955269651392763073,12324861719534974708,12355889506398808848,8005906635619832283,13671433191900230324,1004772943574299642,8046554509810201015,18163575851433315268,10016159002536710400,782407711224500619,13978288831756352128,12370131065230256671,16765230190913739656,16144876632195735041,4394019103384308400,9819850433037537281,1271107472506027169,36557705331147032,15842285032125690337,2288139463268489984,17414027857583202812,37630878751043932,135390018084190904,3319909463946342670,110526321981918744,16179367113729802936,9803782565511825536,12431283834669161136,770166665899008076,968519850869310664,9821414331089202348,247432632276353196,12321926774534751432,48132614011988744,12996852066511927467,18166872170656664254,2168483772596609259,12329360512910425104,13177165135632401519,7916040745880827613,12684058801367960240,7858342506845896378,16985059864144165503,16087046620074479284,5381813325989280624,339083948756888555,3544735539275348656,14631635781393854512,3472328287666052627,195027181519437872,2233803076350849835,1225260647139311885,8215176078228005344,1180226643764081169,626758813391782430,16158933123951812977,16226493723092977953,1878298329735061920,8082601295396692246,16214665229848581905,16213999557732794465,42535724028854433,1026895556796028049,292767047031513152,8143832024201851361,16158916562785866769,2535914593291665473,16222353852786204977,73150100718819938,1013888336587001874,6699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w52,w203,w0,w2,w3,w67,w119],[w0,w229,w2,w3,w23,w67,w119],[w203,w0,w2,w3,w23,w104,w119],[w105,w203,w0,w2,w3,w23,w119],[w203,w0,w2,w3,w23,w124,w119],[w154,w203,w0,w2,w3,w23,w119],[w52,w0,w2,w182,w23,w67,w119],[w52,w0,w2,w3,w57,w104,w119],[w52,w105,w0,w2,w3,w57,w119],[w52,w0,w2,w230,w3,w57,w67,w119],[w52,w0,w2,w3,w171,w67,w119],[w52,w0,w2,w3,w57,w124,w119],[w154,w52,w0,w2,w3,w57,w119],[w0,w120,w2,w182,w23,w67,w119],[w0,w2,w182,w23,w57,w104,w119],[w105,w0,w2,w182,w23,w57,w119],[w0,w2,w182,w23,w171,w67,w119],[w0,w2,w182,w23,w57,w124,w119],[w154,w0,w2,w182,w23,w57,w119],[w0,w2,w182,w23,w104,w119],[w105,w0,w2,w182,w23,w119],[w0,w2,w182,w23,w124,w119],[w154,w0,w2,w182,w23,w119],[w55,w0,w2,w23,w171,w67,w119],[w154,w55,w0,w2,w23,w57,w119],[w0,w2,w3,w23,w171,w57,w124],[w0,w2,w3,w23,w231,w67,w119],[w0,w2,w3,w23,w171,w124],[w0,w232,w2,w3,w23,w67,w119],[w0,w46,w2,w3,w23,w153,w67,w119],[w52,w0,w46,w2,w3,w104,w119],[w52,w0,w46,w2,w3,w196,w67,w119],[w233,w52,w0,w2,w3,w104,w119],[w52,w0,w2,w230,w3,w104,w119],[w52,w0,w2,w3,w234,w67,w119],[w52,w0,w2,w3,w211,w67,w119],[w128,w0,w2,w3,w23,w153,w67],[w128,w52,w0,w2,w3,w104,w119],[w128,w0,w2,w3,w211,w67,w119],[w128,w210,w0,w2,w3,w23,w67],[w52,w0,w2,w3,w23,w235,w67,w119],[w52,w0,w2,w3,w153,w104,w119],[w52,w130,w0,w2,w3,w153,w67],[w0,w2,w3,w23,w153,w235,w67,w119],[w0,w120,w2,w3,w23,w153,w67],[w52,w227,w0,w2,w3,w67,w119],[w52,w0,w56,w2,w3,w67,w119],[w52,w0,w2,w3,w218,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1245 [2166809833105694986,9462066191508116250,3065281348369523506,3540728161677676846,7052954642715579729,15911523333528755409,2531642453953372716,7389389623008678400,2531642599982242594,17449937827656109562,5859496324942665741,108174373757721809,3594190128895033632,16159218933315003153,10308986044135702545,9867669426875239944,1301542620596611841,10092043681478795284,2450521361488035133,2796491543573864929,17573609426678590978,8465003168473708,3459609007790166545,1216112641728196611,1216837219356062176,16153867093769629953,7143553563863551555,410405913017647792,16150049070278450690,3315497109389774896,3616397574623273234,410391491589571114,16146214346797490178,2162009365338402320,1649182861376423089,16155514733720699667,3471767201396263152,4849817161232822320,5621618442100663348,6561185018660741987,217020381528260659,18104399819276788483,3459667972542443570,217020381528259490,1170939214539260675,1062251506856157278,1590377601061880830,4476613286993996302,2585363225279271441,149197135162711553,2162291776694659600,2796491814557869810,2383759977523318274,4049073619419079137,3468146765637292593,11673928404979065249,9421251684192473642,45606432934987736,146369222044450210,5911856856666604034,9310348015666605586,15267537131482063155,6980896223510532524,8464101121778017,11021118628813669041,3110586569027813601,4674775110333239520,3112832043471015428,432452277056315616,288527262690576561,6054246725301699614,4617359558357291301,1297109416160584740,5253647233327328,16150471360036015658,1297052225570285760,63632174455316577,7565307579287527966,2462908428030191906,10660621614181943850,4039149571347193858,16180327360188121347,14953342062229982755,1306091209829224450,18329413822812532257,2170736226256167032,153439085165355232,1256551759955235168,12835558010018922647,76564724499190707,16168228438397820432,16253501436502127281,1418651501081944321,4616207253694855979,872147415520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w52,w0,w2,w236,w23,w67,w119],[w52,w0,w120,w2,w3,w104,w119],[w52,w0,w177,w2,w3,w23,w67,w119],[w52,w0,w183,w2,w23,w67,w119],[w52,w210,w0,w2,w3,w104,w119],[w52,w130,w210,w0,w2,w3,w67],[w52,w0,w2,w184,w3,w104,w119],[w52,w0,w2,w3,w67,w131,w119],[w52,w0,w2,w3,w103,w104,w119],[w52,w0,w172,w2,w3,w104,w119],[w52,w0,w172,w3,w104,w119],[w52,w112,w0,w2,w3,w104,w119],[w52,w112,w0,w3,w104,w119],[w52,w0,w2,w113,w3,w104,w119],[w52,w0,w2,w3,w131,w104,w119],[w52,w0,w2,w3,w131,w119],[w173,w52,w0,w2,w3,w119],[w52,w174,w0,w2,w3,w67,w119],[w52,w0,w2,w3,w237,w67,w119],[w52,w0,w2,w3,w158,w67,w119],[w52,w2,w3,w158,w67,w119],[w52,w0,w2,w3,w175,w119],[w52,w0,w2,w3,w132,w119],[w0,w120,w2,w236,w23,w67,w119],[w238,w0,w2,w3,w23,w67,w119],[w109,w130,w0,w2,w3,w67,w119],[w0,w2,w3,w23,w67,w239,w119],[w240,w0,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w67,w176],[w0,w2,w3,w23,w67,w241,w119],[w130,w0,w2,w3,w23,w67,w176],[w128,w0,w2,w186,w3,w23,w67,w119],[w0,w120,w2,w186,w3,w23,w104,w119],[w105,w0,w120,w2,w186,w3,w23,w119],[w210,w0,w2,w3,w23,w211,w67],[w0,w120,w2,w242,w23,w67,w119],[w0,w2,w242,w23,w211,w67,w119],[w243,w0,w2,w23,w211,w67,w119],[w0,w177,w120,w2,w3,w23,w67],[w210,w0,w120,w2,w3,w23,w104],[w105,w210,w0,w120,w2,w3,w23],[w0,w120,w2,w3,w23,w67,w131],[w0,w120,w2,w3,w23,w131,w104],[w0,w120,w2,w3,w23,w131],[w0,w177,w2,w187,w23,w67,w119],[w0,w177,w183,w2,w23,w67,w119],[w0,w177,w2,w3,w23,w178,w67,w119],[w105,w210,w0,w177,w2,w3,w23,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1607 [312226199522652435,12758138098067439902,16240312454303858188,13767821897077820928,3138764917434367219,2310831764068834066,76051033978292465,1369141566020534548,2454899460779597872,10304544578154136033,12538338091440680477,3687653293941362466,1172064060836786208,1216047263195533318,16206467424818618432,1332205752337264161,2383191226306232178,1012379807773674247,4733584550974783506,14632783574366051086,1171088765047894498,63736628055799585,1661287307098005024,1183915299109277207,13914239664597897479,1662515327529784516,14124445878625309207,8147542180625458212,2815254503554630001,1447646107825946993,4905670282576163905,16069152101187903857,1653997617997025921,8151763200473058321,4777277628129100145,8175185005755900178,1662441913220994839,17308197662045258004,1179949769303261936,1360158419432702091,6962319893613913568,2648802068179393714,12714267726922769649,3958260231176706,13555285889641532193,6902655936686645762,17441521891952950453,57177477922475801,2321319510483600075,184660294112178847,13596940124497649852,4643518246239171100,15789071298268541441,147687509426438658,9085254675787792,5899471493336759809,119927178308756166,16240318223262814737,5624998262741164289,2743008981430573330,3182656867578946065,4616295240159092240,10448511732952207840,2454778605278880018,9536090387911168,152577219264560897,14632205230427607056,6567862072960100546,17926895015407003424,8123574568282459237,13532126929527777058,8079492926463440648,1158291292301107680,109590729175597824,1225842429485179008,4901399636371260464,16164582226334483495,5917188950883164240,3756692755442845012,8142794146583834929,16438389720002855986,4635686314204733472,5022678448405025619,2370025097816973364,1334565369123447940,1514619414012773665,3621424142859406415,3760541364179124529,6063059303414374884,6144357004847670576,2604351795119738960,157947199814231040,2319603109221044514,2351458044419899434,3674990081119470398,148066833440973568,3521850780718146366,163292732991414304,3072064908005793840,1216535528652941866,1274811169236720142,1360106290011018234,17370983142116163646,4412720593861739126,3459095256923406899,5697305464243822115,2341891739855497101,9358235053627154464,16505168373544546605,1330858711163675152,2306449948341858594,17825177996777995507,2315413742680072128,2160619479560520159,10561507385461834249,16107242746449801760,2157799880851981425,9430589089058246425,2382986539796799520,2166267706823741457,16259014612622381058,231956349127287169,17573380143046595344,1161948156221258374,8012512038063042867,124749557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w130,w210,w0,w177,w2,w3,w23,w67],[w244,w0,w2,w3,w23,w67,w119],[w0,w177,w2,w3,w23,w104,w119],[w105,w0,w177,w2,w3,w23,w119],[w130,w0,w177,w2,w3,w23,w67],[w0,w2,w187,w23,w178,w67,w119],[w210,w0,w2,w187,w23,w104,w119],[w130,w210,w0,w2,w187,w23,w67],[w0,w183,w2,w23,w178,w67,w119],[w210,w0,w183,w2,w23,w104,w119],[w105,w210,w0,w183,w2,w23,w119],[w130,w210,w0,w183,w2,w23,w67],[w0,w183,w2,w23,w104,w119],[w105,w0,w183,w2,w23,w119],[w210,w0,w2,w3,w178,w104,w119],[w130,w210,w0,w2,w3,w178,w67],[w245,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w178,w67,w104,w119],[w0,w2,w3,w178,w104,w119],[w102,w130,w210,w0,w2,w3,w67],[w0,w2,w3,w246,w104,w119],[w0,w2,w184,w3,w23,w131],[w2,w3,w23,w67,w118,w119],[w117,w0,w2,w3,w23,w67,w119],[w0,w185,w2,w23,w104,w119],[w2,w3,w23,w104,w118,w119],[w0,w2,w3,w23,w104,w140,w119],[w117,w0,w2,w3,w23,w104,w119],[w0,w2,w3,w23,w131,w118,w119],[w2,w3,w23,w131,w118,w119],[w139,w2,w3,w23,w131,w119],[w0,w2,w3,w23,w131,w140,w119],[w117,w0,w2,w3,w23,w131,w119],[w2,w3,w23,w158,w247,w67,w119],[w248,w0,w2,w3,w23,w67,w119],[w201,w0,w249,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w132,w160,w119],[w0,w2,w3,w23,w132,w179,w119],[w180,w0,w2,w3,w23,w132,w119],[w181,w0,w2,w3,w67,w119],[w154,w0,w250,w2,w23,w119],[w154,w181,w0,w2,w3,w119],[w154,w0,w2,w251,w23,w119],[w0,w2,w251,w23,w138,w119],[w252,w0,w2,w23,w138,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 221) (nx := stop_x_6) (decHints stop_P 1702 [5332208331612831693,1239197227154478029,2371727576193443154,1391615660989276462,5625842650095686456,1953174722470539547,2457587781943902786,12442379244982639421,17685416874548077107,15654283755791260534,2509299032523911612,18218414523888437378,13915239775396154824,3076275209585562138,2171115387545977515,1432177739363787281,16213572266285423090,156253868958810369,2513047758385623042,3544351471781511170,4468416367728569089,3459346300970594561,85571348177432800,1225260771461564063,16145444401728983520,13517052944346928,5621110664264876067,16176982788631834575,1374410507362172960,3471781289189901059,2167314374760345648,230883483239793632,7125624814548812548,3868644869404812131,217050205280809006,11457462701816414689,72356734800301574,164929097272713745,1373879500958335520,78057840034546433,1183914244985397539,8153505502020505678,581015007043649553,1481403902524989836,9818411771124984,1257100265715663361,2369052835634479730,9286209139502854368,5108035681368801321,16155497141534655299,63898247128956336,4625200128783822851,5477219595595023107,16785728677496075491,14475426470094982179,870540636599373364,3319352310932238871,815961603932540146,2699114182918326053,8124712582333403335,12859197879376745841,3713273020101485840,1031329814120039202,3329698694241241535,13563786718753073,217020518512192259,3764448405254954766,13928650323028926512,16216148827376132464,3318052366267309858,2441170973584019637,868192801367592055,2832981259222865687,3536062462200533259,2526540381183029505,5843162152772794545,3713273020101755141,1031329814120039202,8225109342382507407,9286153472698266997,3616603946707615946,8125351394678808759,8788521747765140978,16125452917794143759,3995599108511137409,3461896701721670194,868152978328044814,10511135938305651239,9286414863881592621,868341635674152442,9279421586764336167,868192801412663308,868104845980208242,16079946386362122439,3509160845919699361,17519915279129294686,2566192137872640203,9088230996412670583,2248389073623854642,16281495750408630846,3034849351709429335,8259448668650672351,15920815249094252274,1030343001783530279,16094209144420511975,8799454338491512481,4472040290626502834,16535369767997440802,9048258831227815680,17486623361480914263,8413426482113619862,1375302340678079790,1310830298295010064,157087355392890447,3681708296053570320,16595221468406944530,13889681290274365856,5542788477096178224,3974189860126467879,2457591164626022914,4675591428978643507,1019827803840365347,16306173893371195943,2353726681030469809,2534052635595256832,10019654996397797298,1328866327861333543,16225949463347360833,1419785149378310465,1662422759374928699,16244802105023676692,16225911240547966465,2388895925166386689,8232933546890309143,2171904093598454055,2086317893753061857,2626749849197867249,18293654787770418660,1963008556418457779,4819049469894869216,7947129599602188318,12970439358297121247,1028806709020459489,4755838469710815234,32651391249956878]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 429 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w2,w8,w3,w23,w35,w67,w119],[w2,w8,w3,w23,w67,w149,w119],[w129,w2,w8,w3,w23,w67,w119],[w0,w1,w2,w8,w23,w67,w119],[w4,w0,w2,w8,w23,w67,w119],[w0,w51,w2,w8,w3,w23,w67,w119],[w52,w0,w2,w8,w3,w23,w67,w119],[w0,w120,w2,w8,w3,w23,w67,w119],[w0,w2,w32,w8,w23,w67,w119],[w134,w0,w2,w8,w23,w67,w119],[w0,w2,w192,w8,w3,w23,w67,w119],[w0,w2,w3,w23,w198,w67,w119],[w126,w0,w2,w8,w3,w23,w67,w119],[w126,w0,w2,w3,w23,w67,w119],[w0,w2,w133,w8,w3,w23,w67,w119],[w0,w2,w133,w3,w23,w67,w119],[w200,w0,w2,w3,w23,w67,w119],[w0,w2,w8,w3,w23,w104,w119],[w105,w0,w2,w8,w3,w23,w119],[w0,w2,w8,w3,w196,w23,w67,w119],[w130,w0,w2,w8,w3,w23,w67,w119],[w0,w2,w8,w3,w23,w124,w119],[w154,w0,w2,w8,w3,w23,w119],[w0,w1,w2,w23,w35,w67,w119],[w4,w0,w2,w23,w35,w67,w119],[w0,w51,w2,w3,w35,w67,w119],[w0,w2,w3,w23,w35,w57,w67,w119],[w52,w0,w2,w3,w23,w35,w67,w119],[w52,w0,w2,w3,w35,w67,w119],[w0,w2,w3,w23,w35,w198,w67,w119],[w205,w0,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w35,w67,w119],[w210,w0,w2,w3,w23,w35,w67,w119],[w0,w2,w148,w23,w35,w67,w119],[w41,w0,w2,w23,w35,w67,w119],[w0,w2,w3,w23,w35,w104,w119],[w105,w0,w2,w3,w23,w35,w119],[w0,w2,w3,w23,w125,w67,w119],[w193,w0,w2,w3,w23,w35,w67,w119],[w193,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w35,w124,w119],[w154,w0,w2,w3,w23,w35,w119],[w0,w2,w253,w3,w23,w67,w119],[w0,w2,w3,w23,w166,w119],[w94,w0,w1,w2,w23,w67,w119],[w52,w94,w0,w2,w3,w67,w119],[w0,w1,w2,w23,w67,w149,w119],[w0,w2,w3,w23,w57,w67,w149,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 429) (nx := stop_x_7) (decHints stop_P 4618 [1108168038561943137,13913550064664842003,1108372678137222684,2238522068605819669,14704776622289052671,16577955841889657089,7399727002578777778,13140208171669875247,13128544529369096368,4753004809317104491,17391513281114534241,1280624767790015841,1228168902428717469,12790488684433841116,1860299298668768017,13938934783297001999,8179090049415295421,13068139260398999323,6560431200699964240,6579958459563465579,13391769169141504796,5892309960492183985,815632169219175771,2072179312376356033,12761911744834679056,1232669020610303665,12804027357917655307,13480169945370392241,8870707185376641777,13483582829457766065,12803768098790425329,1232784991872332039,3391688047213636379,12805899485307673367,13149122991010590971,2292720799132096022,1084829535160434027,7760530508628454167,1361984558574804075,12948146215243638449,3432236464104129011,428883962425448989,358681669937705217,17420434568824031745,1878070438181381858,16623294959676928319,13092269449039492532,12820371407508364197,13685032931729063187,16941379275545755873,16229586292612084465,6862143408722518434,6565880929992125201,1563788846488950010,12853178963674731071,6757111603752800709,7018362368700911798,14297921348198032143,13137199563018233542,18013191691077837253,246496975217931827,222430520257766070,1467916995973051463,2274054708233419622,6174741145730311628,7813304565746693557,17389257939704267702,17782119115058646880,1253755250515076674,12876832286563042230,2612715609908187144,17824990447791972354,1205365456311906132,1004841596278852117,3432053700152266611,4970397681318027701,6674811496871318966,11608902266104098095,153126547692719600,6862114756951681154,8057328322170492408,1087334996440605035,13120869800465230693,1280906218867463702,7717509696653954657,7667010110376057963,13907441051942061675,720918962708419601,11969144771105088433,1879991019401977334,14245394356425306799,12877395203012866321,16046638127245537557,17432092465932921627,12762094964179856145,13744618778370186206,1347334546317720338,16939640371995949883,15829503187978231473,3106457987373708209,7706040569297219498,6992794843622912867,13144267254602491451,7809543802591822187,6585682495722874476,1287954067277702684,7184951332576822126,17396191550014517297,1591492576344957306,6999122942717137430,12831799959027268449,7072368929948459283,13092720673936849670,4281835184955925683,1662358660662845202,1161948640548689173,13073041457793069627,1037260327967756048,17705151729149631328,13144993708050684759,17433859728525735619,14048634658767687231,3109724801275214694,13120025948691835707,7490255542687615779,12320071266940886513,7836945514079386543,3099046443033070368,5940875983587750491,2157789381039125074,7092081886258185970,429573399638749804,4279047631983815467,7072388349980097714,13366417776154141362,3593642357569018620,1020768058985090595,1517917970597264255,18023961172009462986,13050053980410980993,13093654829318447537,1250687172558693989,13500744916249605578,2385565415083878946,1993549949789396795,13601435739267178938,2488286838191933569,12734732959393479451,6635201380994535937,1962191897777283771,2314997209554232242,2677143856698962399,9811129567752693541,16078592968656848930,4258066459477814065,5429999196963975547,2283078817918191025,14101457977323094587,3319735329398398493,13480320504408644370,13480313484409495841,14407334651017373730,12849880414125129505,16208830041050255895,3521556595142095025,13045614275853480282,17730204642732717392,6851205803956941264,1995523381462656501,17488234955479714550,17406547756787182410,15778782966294413221,16101246039774032129,5973681793850677809,6969549889334895285,818447765078783675,6565222534322700726,13132997183148612380,2043242296826507717,15449834256328252187,7404777540631159528,1805369924548256543,6621120375318230555,13357508678553836635,12867029333728022961,17568648132033626341,17884320816069914468,7890092149635265309,3907917330460859182,6286850628563986303,13129043388116897974,13259553119514915170,4746577820126489474,12619145542761570148,2306445825912463145,7761422186682472422,13479472759598095118,6337333308509475313,13117772107398317903,13050406679384647093,10439176470744730459,13527490899802453939,12752988786765838879,15834497664445001574,988640139412577778,2324734760740585659,13060195724916630084,13482477346925303547,12450793924662598587,3521633880498752716,12804067421386378750,13092458560946027447,17420171537731925937,11565151183938738947,17422767913994144347,2021653652060533021,13473467854146390875,8480526358012799615,6610012805674416058,6582885358460885788,12807025428174544668,816571348627340209,1970066825761870165,1953167313416704437,12792458614133824523,6859227514052904944,8869013411031507441,12768815180091347173,3095610233218760475,5434421727467212272,9208449873345184155,13509409215402975259,13482681188791049500,17083057417970457371,3544336219821715811,6930532635462795313,1406281927706764139,7149534095956181827,60220120386835377,7134549963623851569,5697106331835646785,3104939408569531096,7329162862661086049,14105101093299204427,17371152058241364250,12820449335478235392,3128507925109877522,12766317325338094433,12756148943966543635,3124111319788074522,2211807370414875318,13352911995940288091,6008737685846039253,208034416341233846,3946948788952838448,6932732405322311214,16240846333016760675,3760846598497697937,8724323711798292528,7003343780121743369,1374457773201232177,8722893049382887779,2499888214642988545,1385720419496411425,1536026549191229717,7143174038592032770,2571877759172370659,1089873469142936769,3903321119164335718,7072449538030973206,2173182946356289312,2612899931893074161,14273686087571218434,1419005939182265942,1085699704744535746,2168883517459622929,9163444527311907090,2441342085202272543,1235322621433700753,17446014542250650402,17375402976523395419,16222290161661174056,1255362329566058034,1309164518021238550,2387437544060054546,3906082269619639569,7154924790220199216,7157076766345310307,3798611820010673968,3896564994667458662,3654132548192252270,1880848863006712163,7365095558201152227,17411277834866877283,12974613393858237323,3459055888931881399,12029438076714693292,15416123156388301842,2310348404905119855,31001565719331039,3460507350330323170,1927295682173123265,1418939061814629937,3314931767644082531,9230568198993151713,1153517512421353409,3486598746126357266,1166435683946999862,10313633702581592419,7189167710716126001,1390317258550551009,4855221672162321462,7182419194668920886,17366104406536291072,16399328036343964635,17380013501178099298,3919085379309888418,13772398082651140401,7184664110233117492,2549378663396221409,3868983149940847158,1304586952886180630,373290120439218111,15572757651850067,10313633691109568771,5864778468242318128,652448013298434581,3473459704802509667,6157268427156510000,41254788677202259,12985043363496734901,4860022210220548930,3919031034334677714,216225571613640238,4201614786807522866,3602921727386251875,3905343115949728566,12697445064009016880,2261811979459167793,3459774292154345012,9670952641969141808,13142407232629191352,3602917670048931683,3472900068044320814,3901069682814627888,13125500549215945568,8863098324837785383,1237189389500417970,1382980091547165027,1999334755805433870,7075684021743382912,1419139730449260592,1492304045754138939,8150137803643678811,12777258696269975889,16150437137702457367,2418443236977995793,85006543046642767,554538728669916674,4014874486870604560,1959069149782088494,16569622844609639341,3734876249771584684,5256769676723851487,13763813137812478674,12491630998641511932,1953207846954517323,12476994276356667683,3674951553937517267,6157916785337903024,14956933750976500055,2816252891066534737,5836959056565467915,17298854290262394112,2950448194057064949,1765160773779250960,1008172164626524351,11239846361044398425,1288164878851133920,1520898218164687227,7570557642686419259,12770834157989388553,1153963502389429170,13092363255325657630,1202526031902520242,5859588837335579643,4616999112315804273,1155579988767478496,5788814740410403673,3182685291371233326,42596661761992960,12970566136067599881,243247933835124228,18230628122653557507,4674796402107232259,1374410485621719963,16154465950712922883,16154464846902866608,216227620760811760,1249348466407125040,680350319065030742,16146442856778469776,651083164126329106,27550488897394958,656980377530240769,5264718349094359056,1447539428881927745,17394110210420007188,1361471665044117773,1447032074329449492,12772562573371447729,64198371254023923,1448383248809066817,5859486650212839236,1243354004912698849,1171239643476216596,1274766450088415552,12745593222270898517,1049119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w52,w0,w2,w3,w23,w67,w149,w119],[w254,w0,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w67,w149,w119],[w210,w0,w2,w3,w23,w67,w149,w119],[w194,w0,w2,w3,w23,w67,w119],[w130,w0,w2,w3,w23,w67,w149,w119],[w0,w2,w3,w23,w67,w150,w119],[w129,w0,w1,w2,w23,w67,w119],[w4,w129,w0,w2,w23,w67,w119],[w129,w0,w2,w3,w23,w57,w67,w119],[w52,w129,w0,w2,w3,w23,w67,w119],[w129,w0,w120,w2,w3,w23,w67],[w129,w0,w2,w3,w23,w104,w119],[w105,w129,w0,w2,w3,w23,w119],[w130,w129,w0,w2,w3,w23,w67],[w0,w2,w3,w23,w168,w67,w119],[w212,w0,w2,w3,w23,w67,w119],[w0,w1,w2,w3,w23,w57,w67,w119],[w52,w0,w1,w2,w3,w23,w67,w119],[w0,w1,w120,w2,w3,w23,w67,w119],[w210,w0,w1,w2,w3,w23,w67,w119],[w0,w1,w2,w3,w23,w104,w119],[w154,w0,w1,w2,w3,w23,w119],[w0,w1,w2,w23,w168,w67,w119],[w213,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w67,w214,w119],[w212,w0,w1,w2,w23,w67,w119],[w0,w1,w51,w2,w23,w67,w119],[w0,w1,w2,w23,w57,w67,w119],[w52,w0,w1,w2,w23,w67,w119],[w58,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w67,w108,w119],[w114,w0,w1,w2,w23,w67,w119],[w0,w1,w120,w2,w23,w67,w119],[w210,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w67,w104,w119],[w0,w1,w2,w23,w104,w119],[w61,w0,w1,w2,w23,w67,w119],[w105,w0,w1,w2,w23,w119],[w0,w1,w2,w196,w23,w67,w119],[w130,w0,w1,w2,w23,w67,w119],[w0,w1,w2,w23,w124,w119],[w154,w0,w1,w2,w23,w67,w119],[w154,w0,w1,w2,w23,w119],[w0,w1,w2,w23,w67,w119],[w4,w0,w2,w23,w57,w67,w119],[w52,w4,w0,w2,w23,w67,w119],[w4,w0,w120,w2,w23,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 429) (nx := stop_x_7) (decHints stop_P 4017 [16453280145807972549,12980593781287465235,9761582191687783745,5148776439245223711,4970019007739532427,4630205179751318587,5238892274476190897,85101176467832834,12689813002822294299,1499495394872242198,5815584554714510363,12803751449218980629,5859554001494847825,1419673175608864337,12776906640898210580,12978041883837143825,16263654123353716033,6814191982726159184,1216677902280618328,14143700143652343288,1982293400371102856,9470807351332513112,612920633990428699,9543898906724360,13267064990282486098,1217398247494271252,12760194545035055537,74336392425904145,1261315875421559576,8134720387164440818,16429382245502006277,4990240497650951426,10516385908616600384,4922914141977555381,17430099714414761317,4789336608873899248,4994691296024413486,871183492376238926,5887476306298345557,4635682104246682964,14358054260579628096,4907594886783962224,288481082014467867,17416897512469317700,6076011585580676386,6102625644961289499,17589696024701923952,12844868951504554054,17416459560727655761,16467678607697883881,2325467110383618898,295906115481535579,2469138360283983090,1955043069083824567,14042239377882829397,12770836150854817465,598727647794625811,1156972866747583248,102205305509033579,13164128227706146913,8003706448430107606,124394388584521990,837388691264547057,1990327202429581552,17405127323979872347,13270842455460065718,11092836108435198338,18026524194626421745,2211649028013486403,1382343315592425963,12820484671064158653,3322687935697829562,16785244652153460984,14954840255997355249,2166236089798639495,12761687389489856928,5841782320173134097,1215989551975108945,2383168301184758017,72763339324084494,12835736318271103259,2398745080898384161,16308977978867319221,2572118481870785008,2389442186120761567,1640487902054059087,2310641893864661025,1306500387400118569,2571849902181153659,1734362198805950741,1985226870757659160,1274935500436543413,2891559119169329944,13983995744082522664,3319743490077858037,2389706205915783772,17375153310814571215,16153025069979857351,8151048101970448161,22800621332533733,1913748714015314001,6129650821303953656,373237060095614753,9271089321614856,8233268461699206953,1946032343674368578,7635771940602395,9160798524404531634,16166556732468867517,2241401053626112801,7062242377424640875,13182795567962546400,16150383299198460416,369490538959733175,144290169340560672,2164296907820314121,16152161941524558258,17849487296370449184,2315413742666888880,2954498762490184328,17297603800464366066,3907189963192008918,3761684593861750326,14919866187610337328,136237578368058171,3940652985422447390,217020518514044976,3819105467532247088,12745283565862794240,7754639666591763974,13144708652980008672,3316837217053335046,437271240876500034,5621249225821392998,1130423161315142443,16155502639909634299,4616273159698729744,7364476236208517856,217773828624548611,337923126437359667,7351672156448635651,850949443674310240,626153309237152014,16158991192677888139,6642839533631885122,242068876651718083,16177030058273454606,535662306875416708,217492455024100110,13880159314730758147,13851997147288845315,15784469337184886275,3479876558769893600,1153965715405078576,16176940927547584539,12717043502536466452,3904682314222886403,3474023743258767413,14268225763423278,4612618417223172867,13847443143739510275,16149419861290790962,14636905755848753,5621340345652535348,16149415704084218340,361926106265174080,11386736330961708496,11171653906326347851,3471771969080315872,12745239946230511158,3472328102196215871,14592846919118896,14038694389657659,234190492093394947,244042575840674624,4156826008004068195,1009905956807377664,7147266348087785908,16154469262096217651,14639998132302512,4576183947658014723,217017413254644196,1445941422633009502,1154728088447620785,4612812196974488388,1243303220199219246,2566211573465499,306249241498501377,113116949080814670,5421778358149071134,16159162078115115232,483088154811067238,559651144731753534,15015848756647955919,3905574578770609727,217020518518440707,217020712595688963,1009650991627109123,15123150994202160372,220117487209013296,16156785983912542692,1418933368241979440,1419022036271500785,1079474154146615062,288514890669470176,11664655103300746030,5328043932615643616,1446804131238223680,11527872619150441035,15644931626719186951,2157231298939248637,12746228046798494697,18415745866844226744,11664070275827239453,11592102847270905346,8714579900372749815,65502782461359174,292595295594225136,4939045471784746500,11664112182564056971,11664048852219600372,16072794710968147783,2158350920784067233,2157227945303933898,16087104365784662234,220117397130985121,221541573158167310,217020517979983363,14038693584772611,4819204840337977347,1924428203366277441,5412835351551755290,12772561777188934372,4683994387353049668,4905574141644760065,18236222851157828063,5422620104691114305,1172084072499987457,4702568631302741824,1967821590902161633,1447032155160243012,16073824117533524289,1448387646858730848,7336322448563657732,11592166266561220570,14250356086955400968,11213973584622716355,2158033523209616384,16203089445652774921,11664106559724707746,11838588982045949952,11799597024258800203,268542536793043423,2158280212737274335,1211697001733939323,4268111978308951830,2158265321616159199,12772561808846467499,1241604857187351460,1155769311144091871,3316830837885598779,265958924738429873,914757923198066448,3796455239188688,6990730242893611217,5698201513683403073,18364106360815723,4702567543594876996,11174578675989717471,2158263540277517809,5309994650394755163,16088003425249583118,15057229414638948273,13039123814344494582,4630509718373724166,16089705555220165344,2026043966354294433,13381526130080002527,16921427074555401,244042528600104436,16068900301515719427,16156313877865313729,3543824044085272624,3472326159492984881,2167210114709205040,5065989943380160992,5423664018062836811,4614417990247488324,6876485772116476383,64379974930425347,34654341079342958,244147532409385439,3474158104161939555,3473032739583964206,3472331401489035312,17337765583088791600,1009654847952170013,3459641932223455711,11187188025943605472,467814907446833376,1008984298063679246,2158383148452601915,837915199320547404,12685390203398145566,4966356179430342154,17307299124713021676,17532236217914183476,11190041340827174157,11457215677722742683,3315969406189757627,13382926438837909407,991319249824776404,1445894871962393419,1154069669726133071,4900176007924890388,2166302909225164865,11284635367804830736,4899988129369571584,11174578675989615328,2162924107237228557,5426626723395115844,2158627326995480669,342800520443805709,15077872357103111835,418938076230258165,14492010618126318064,7124708904370217439,12990077186385294854,4630509718889758820,15326950957304230624,11187060350292045824,18093789021606293984,18157139493697551265,11725070033303494459,4260037023204515770,1880848860559908529,3103737961165568811,12950298304006185259,1926030734960700434,15122988257305866587,11672060552065755923,3107074016616979953,16112179423648361307,4255386986960518304,16972918604447939387,12357065898494745532,3110752719683575582,12878675416116308875,14032023162530740402,17488518284351943355,14029486342118558221,17490488622342255282,3115131100652579784,13455297595593952188,13627321494248010682,3146657330188028715,13531268197169356715,9496547641175907832,15259258457573017691,4361802478421334912,16904816367358684856,9322697006729791218,13306918285922140666,3145713622845611938,12950201397049787832,9322697153415457459,9994535045508086440,12286876830208610783,8336718984]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w4,w210,w0,w2,w23,w67,w119],[w4,w0,w2,w23,w104,w119],[w130,w4,w0,w2,w23,w67,w119],[w154,w4,w0,w2,w23,w119],[w0,w2,w3,w23,w226,w67,w119],[w0,w2,w255,w3,w23,w67,w119],[w52,w5,w0,w2,w3,w23,w67,w119],[w5,w0,w120,w2,w3,w23,w67,w119],[w5,w0,w2,w3,w23,w104,w119],[w154,w5,w0,w2,w3,w23,w119],[w52,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w216,w119],[w195,w0,w2,w3,w23,w67],[w0,w51,w2,w3,w57,w67,w119],[w0,w51,w2,w3,w67,w104,w119],[w0,w51,w2,w3,w104,w119],[w203,w0,w2,w3,w23,w57,w67,w119],[w203,w0,w2,w3,w23,w67,w119],[w52,w0,w2,w3,w23,w57,w67,w119],[w52,w0,w2,w3,w57,w67,w119],[w114,w0,w2,w3,w23,w57,w67,w119],[w0,w120,w2,w3,w23,w57,w67,w119],[w0,w2,w182,w3,w23,w57,w67,w119],[w0,w2,w182,w23,w57,w67,w119],[w0,w2,w182,w23,w67,w119],[w55,w0,w2,w23,w57,w67,w119],[w0,w2,w184,w3,w23,w57,w67,w119],[w0,w2,w3,w23,w57,w67,w104,w119],[w0,w2,w3,w23,w57,w104,w119],[w105,w0,w2,w3,w23,w57,w119],[w256,w0,w2,w3,w23,w57,w67,w119],[w0,w2,w3,w23,w171,w57,w67,w119],[w0,w2,w3,w23,w171,w67,w119],[w257,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w57,w124,w119],[w154,w0,w2,w3,w23,w57,w67,w119],[w154,w0,w2,w3,w23,w57,w119],[w52,w0,w46,w2,w3,w23,w67,w119],[w233,w52,w0,w2,w3,w23,w67,w119],[w52,w0,w2,w230,w3,w23,w67,w119],[w0,w2,w3,w23,w57,w67,w119],[w52,w0,w2,w3,w23,w67,w90,w119],[w258,w52,w0,w2,w3,w23,w67,w119],[w128,w52,w0,w2,w3,w23,w67,w119],[w128,w0,w2,w3,w23,w67,w119],[w52,w0,w2,w3,w23,w153,w67,w119],[w0,w2,w3,w23,w153,w67,w119],[w52,w58,w0,w2,w3,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 429) (nx := stop_x_7) (decHints stop_P 3533 [13243423774093850568,16722299417964820419,16939077297660619538,1288556413623909041,2211807370414893883,3321996391622096987,1420936344555428376,1360613868337085099,4476006971285732476,12881067547878234056,3326871625594490546,16995225632978562027,16945897344681816639,14032811731285109547,16999764969180229858,3323087780058357580,16090423772731608651,13285088930681500897,12325991931371367173,12324049663424500984,6605525812901512120,423866043238101067,12878284114388758619,209605437197852173,1005061788684484779,598002568843669738,15122822201466650795,16105060319608982540,193843535084520417,13454504623535730859,16984185726792808894,18354105683332217663,11212814143900573213,5466045092195986251,12916301583421754283,13456387830888140286,17641127142060112574,142631603823959325,3473229565908950699,3472332711454389808,13563828897362144,3472803208210460763,3472328296227681027,4026745007867179056,14918379974439136,363219710037254196,7723112902703475502,3315706920021396928,1011038341021312066,16361914653431954949,6945360145471844353,16158988995595862704,16154432791426111073,121698680165228304,146417568914607546,216190770981573406,1009187921610146608,5981733595117592074,217136082880506624,5765610290582265328,1374457717560918019,3178981698441516771,16149366814905786416,234433678194781745,5251300588410666499,1010125752194421216,18305372030211317773,3316176282926731779,8285280948198726443,7811812277064193108,2792274383641904838,12876559064384938564,2469133933543034376,14669400481037419008,1011349163914944991,6920713993187265321,14916115492329840645,8455237339537650366,815961049380458505,435529790466837312,17728772427250993417,459374171563882233,12432363630916679,10665654413257109657,436882220449335616,440819370941299473,17562133222005488400,10378827452059270685,729039844443624368,288515917121564688,8336445047001321758,1161383407314866185,8148156803943854340,18370506248163335,4629704815222763748,4690239613448506433,306249241443989265,523563112403436545,16097095836576908304,16789532954478379440,14852301207474413040,3182685420228970752,2162858157755810928,7319456985645207,2369210075715801106,2167935748363497697,16275748130260115222,11664758578427664590,4256096515817316769,73846592771281153,8165397145286614474,1229234182891940337,7092912222247301435,12825396413566164031,10095629864228691442,1361804637071466975,1293059854342709937,9286366813471498124,1319306139472436721,9588978926870625,10380299664193823138,2157797215528041217,17428669048944263775,2469149244802408982,3180589427610214912,1234197097890127346,1241601627540820706,4268033736980816351,1305502604474954673,2383032277710617370,2157818721405577890,1304620982755991967,90073367978963423,4891280082931160849,4689455661560448481,2283731300773848337,3030360811019900434,1054143652573487616,14924350826285686816,1156897368218281986,12121443047706630,3120432567764914097,1009926817131270235,4612727119574793211,148625453997088798,2170138943726793057,4251675104023416834,16145406992312187680,17446386408900063153,17585978060303982365,12772562564791987997,16078889837317447471,13144706602371121154,503070964200793606,4251481591448798896,17428925356634927583,17595005210181480460,18094903663691571245,1271425627677000415,12836019523851104954,12259379993578028978,12770821720061386258,3105814813601816338,1347334037109353275,1351400639356867102,2283882556637982642,12802373307041968731,436972506476313379,3616666481872364323,1009891606988578830,220116859238813106,6043863960194516146,16245575731118727505,288517010459201649,1511824094653400065,1662234073849206542,144132790749057365,148625454265270800,16221717305105969489,12432266542252065,1015300996141543945,3314070841934807079,198935406270656800,2159179013902173185,5859588964112905374,2958875027180655217,12704571004220089380,18096667423819823951,7350632015321273344,17926057488182944256,3110678855493496605,2513148358664192251,2157471590168330752,6569344872879415279,572484416314559483,4616257895718228510,5908738203342422017,1446008715160576337,18091334710730626299,1270624319152722450,720877069428457706,206928101217530370,135845889718747654,265732040662520334,2207370760163572513,10389235145543518336,17440473404983079514,275246829232203805,4300306567177118352,266279382996754912,16150049392618223678,10378862627842427171,4268048112354273536,1812646116456372178,9430626934011911957,2787793064977718075,1818089846075758907,9536073206599710,4260751594653563649,16149929017301147152,12182247033143429394,17445713649450078238,18157145844420293301,13248035326099861434,11686290117019865103,17294630976470655739,13814149536105513005,17428802060557516036,18097470877781234186,207051245983575986,16257909522029940234,6273885160278594565,423709252847604049,5409950431094836737,6131388384533561360,1223608076405380433,5839226154552155664,1161400662101152113,17388897276491075594,12810803531930029853,13771429356042526207,17366688570491806432,3311482388738035757,16194695740900023152,14704934903915350305,10092956759525576934,3171343085020679185,17443480255388513986,7812657303182796061,82105000057286662,18271630491786691180,15000911519067561245,14173073823484475585,16153051793365250568,16367824734945066225,16149415820786184224,16087104366326775841,12694255601429909250,4651969894040994565,12875798344146018334,5621346594813685768,84992377747276804,5837245685251838944,1153517561226531761,4260470122892432304,12948939712979931872,1174308496842185494,12972918049540792384,16182121005168270863,4976856988738796305,2828899745358025022,2598938398509109534,296306581182743588,2604279347759074068,4645258835914802176,5908738383762375684,10034676670570317073,2612391847196168674,10097316939245406996,2390833197038559330,9286435567998739522,2527327678181466626,10522328339285144217,10111955832925119120,2717972974328922844,2677153932134973531,4967681027387369253,153131734707073215,2157235156648339586,9368085392842000394,2342681914139804200,2308413532410553056,1009792437465571113,3543756634033627176,16079663961730093088,2958312040640147873,4260971023568122002,2959673363189128994,1008365653120442948,2315413742649663288,4039156779859389941,16069406568724733733,16150471888516711073,12767126774462753170,410390909098666240,10521448869990892040,2676588610598209824,4292494024370216743,6995988107019162335,10378951159895470560,4268024017183760144,16126047831625579264,10439408823298625042,12686646876496265697,1157436228471827219,9964482584640]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w52,w0,w2,w3,w23,w67,w108,w119],[w114,w52,w0,w2,w3,w23,w67,w119],[w52,w0,w120,w2,w3,w23,w67,w119],[w52,w210,w0,w2,w3,w23,w67,w119],[w52,w0,w2,w184,w3,w23,w67,w119],[w52,w0,w2,w3,w23,w67,w104,w119],[w52,w0,w2,w3,w23,w104,w119],[w52,w0,w2,w3,w67,w104,w119],[w52,w0,w2,w3,w104,w119],[w61,w52,w0,w2,w3,w67,w119],[w52,w105,w0,w2,w3,w23,w119],[w52,w0,w2,w3,w196,w67,w119],[w52,w130,w0,w2,w3,w67,w119],[w52,w0,w2,w3,w23,w124,w119],[w154,w52,w0,w2,w3,w23,w67,w119],[w154,w52,w0,w2,w3,w23,w119],[w0,w56,w2,w3,w23,w67,w119],[w0,w259,w2,w23,w67,w119],[w0,w2,w3,w23,w218,w119],[w0,w120,w2,w3,w23,w67,w108,w119],[w0,w2,w236,w23,w67,w119],[w109,w0,w2,w3,w23,w67,w119],[w130,w0,w2,w3,w23,w67,w108,w119],[w0,w2,w3,w23,w67,w219,w119],[w0,w2,w3,w23,w234,w67,w119],[w0,w2,w3,w23,w67,w176,w119],[w114,w0,w120,w2,w3,w23,w67,w119],[w114,w210,w0,w2,w3,w23,w67,w119],[w114,w130,w0,w2,w3,w23,w67,w119],[w0,w120,w2,w186,w3,w23,w67,w119],[w0,w260,w120,w2,w3,w23,w67,w119],[w261,w0,w120,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w211,w67,w119],[w0,w2,w3,w23,w211,w67,w119],[w128,w0,w120,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w67,w262,w119],[w220,w0,w120,w2,w3,w23,w67,w119],[w210,w0,w120,w2,w3,w23,w67],[w102,w0,w120,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w67,w104,w119],[w0,w120,w2,w3,w23,w104,w119],[w105,w0,w120,w2,w3,w23,w119],[w210,w0,w177,w2,w3,w23,w67,w119],[w0,w177,w2,w3,w23,w67,w119],[w210,w0,w2,w187,w23,w67,w119],[w210,w0,w183,w2,w3,w23,w67,w119],[w210,w0,w183,w2,w23,w67,w119],[w0,w183,w2,w23,w67,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 429) (nx := stop_x_7) (decHints stop_P 3831 [4993164537250468117,12990089448735929429,297488862149905228,14633474213490535924,5243400189471965249,5443520738336327860,4900556639791366149,1029358667366876160,16520348292246229504,5527061916226898096,2067509067970057355,10529894062344604740,8864739942029359906,2808291178648039968,16078413768662460818,10876441882473406994,1017817572953477599,1950376261115192031,11461134463182995680,441672580210557452,1306852042256593422,1216609754565125040,1298074769383732145,2468586066950693599,12694996576918975075,4620746014375215885,990141015834943518,7927465977183353008,1010232743357984244,4779802808551542852,11050458094531623,10036065552178422082,8378743852797858820,12971497242027484276,162708241964118280,1006771275129159712,2500257419744047755,4992004269183991851,17750364613780252453,14636856211048653048,5340688753402070928,17428694201581447979,10385303451989379334,2162858156406606000,660068754797410484,2606389997767567680,2849420331369936779,16221443278566968087,2067657028030738753,17588547533104943563,14634641708927769117,8336475933679230129,10037593155352925970,10028597939254083860,1595082601092820145,14697775572710050578,1359959045635436777,11201065786744813744,6902752888336159455,4674678739516849334,16126543984378178751,16275935514764818081,18211634552609320440,11025425394401518125,10073369026399249119,18240387231459386079,12894419246587306541,1160997190148238844,16126206168365051963,16168224550692784609,1297079715758088881,16069125090943832094,1153517510963435425,3220355806115414032,7553255159140326983,16077856933304544774,4774539212666943473,13009496944714982466,17767827027586572184,5701564140239058549,3110731632051654698,146657198278238347,16153834142505033760,1382026743068680290,17750082656728663081,10534728081889864461,9645092250006239,10377070564289404674,16149910618503842107,4840803047114293314,185774114261781680,1005019751795161865,649329786689347638,886972742617657870,14630264310461607938,1006994386378017682,842418553574354742,154073325505666011,15842443159764857353,649126139008963039,10528855236653755890,10439144984529768960,13559777427791531051,3439327206068040283,10528863042629962535,1007206385512501471,10389046914469052619,13411139285644601522,788656742065749180,14042258831786422793,374607509571109387,6452296031396213387,5136152121398731860,14646071782256412487,1172077217951400160,11050458094531617,4756100871778214162,5526212173187006500,2686156660640785444,14627766387750684487,13308716491288130708,14665957656892065064,16077855833530772997,1728459912156191729,17438161555269148619,13592390350066483752,17428685233101600952,10439509825598654731,16357886481059098627,12777574366176285440,217126483947886131,7165600091410223971,1599669989928928000,16361588570534784502,244379735067673362,7401110049449350915,481892256606216299,289406873771191147,265722773027502894,13084083466462118036,208578867707775824,198917865386999984,10904746185188785040,815961049380436736,1516393701035756352,4938273412209974037,1661411926971286666,17870714402483906721,145179775311831853,6920713991241211522,7710356088537047045,1086175904650709867,265719193575052555,699184620310365486,1028316828253489950,4629778543611761931,6056871667577016366,13061569236440052740,6072272064721783632,4877649682601498414,5972942377526332190,16090874731582275141,1752205117287516210,4995711020954674289,289730131607609154,5155575149533349444,12988451970108310030,5202466002784486477,9630285072536444488,12850189910325667141,10349798887636645712,2356882073796756424,2826979025179356610,2325467111089169467,305194789712987227,4932336534382915058,6125552224802317378,16504297719755686411,6144393430430339249,8433928483436318900,4689055552044655653,3437465135419292446,16429382589939073655,6076497546410542256,1027072799638050059,13016297874093302859,6077696435645863007,12733172261133309010,2158391178436486480,5815594223415363595,17454585152431138754,5972950342998405933,5207387263313904709,3310713607851562020,12744945753750897859,6146142949088293454,816599966285518082,9594104869552186635,38282964030739640,3310849941976940578,9536391731450549683,5442615923020710984,1765739268915978001,6759666241012680,2167657839534673938,5409176697339712696,16103773366138262805,4613093690822921904,4900556622883139058,3310780007395116032,9548163859392566739,5208543940949857460,5207430987180885132,11685342132687454747,10156198975354417375,13096679783184801307,1232597733600321451,9800144067359781034,1187544174566580736,765685466277999538,6566283592948783964,8570352299808767408,4769315316809073152,9261336115544064548,16150054363514035072,144168928862755889,16176939225754633020,3072054947062472832,5849597748965449952,11677448192403579360,154298804676370434,137938269339008040,5955714025640692443,2346413514066497018,15123047565548784079,2862602793223622670,17440473406182121723,12856426933228934189,12703322138115682309,10521836855859479053,2676588610824243488,2963378603726604583,16095337475748246236,185223721078696722,10386728865157359630,2308521083991094242,9534702226775545134,1019311308895560770,81647569488879895,17446949225664406024,11267187190903488,9318329378056052770,5918893486400413970,1335399881486090789,4257382548580999458,13264142900525808417,1878597057528444947,13238944709891070510,14551715533556295715,4256948467553931554,17375469176425210145,12708040232325440557,194233140701618225,6643337353976929034,4769315510129008675,1548677581244465700,9286441613618872853,2689305554056257538,1257108281535963762,8225587783889433055,2314991083941007361,3310394216282203074,18389005772453322884,18162983153739729677,2308235735728918405,16152707659050657538,41256004191660930,676716363335750258,2954639660720501215,1011347435810860530,2441091885316713970,3312841925964202953,2819730671435055268,4385102794942850852,7102740191860898818,17417902876009710303,7840633538419605,15793572827955732514,17438098913445130843,14825207522952573997,4818606275170541571,5828004337985625607,9435352668346708449,16270693201807688415,1234287762010726306,152577171305595152,3313211361854176784,4256940770972474100,12806477098111406513,1707340875955113495,11579101057205645595,11929772217673079568,12039552367642825439,2159528574814192092,17423601095667020171,1951539541812777517,13073812233929290107,1276684396232028433,13236733372980613855,8870742362581743537,1964377658866995633,13241630376848437563,3108523078497479446,14101433523390649777,1310004444894207507,1304549911206509338,3078970909576639022,5971511596107764354,5971529022669570581,4072084202762370086,12688822131948018440,36310857260662835,3315213710351466625,1591987421709369473,13241630057142436575,1153961046377115140,1156645721236128059,1153517509182349576,16149929018030822320,265958922590945810,41990289074872080,15060051629357072397,6946246855820862976,12712372049650543428,16085501088868730038,4251412596440957474,16196402161093107520,56908371905]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w210,w0,w2,w3,w23,w178,w67,w119],[w0,w2,w3,w23,w178,w67,w119],[w210,w0,w2,w3,w23,w67,w263,w119],[w102,w210,w0,w2,w3,w23,w67,w119],[w210,w0,w2,w3,w23,w67,w104,w119],[w210,w0,w2,w3,w23,w104,w119],[w105,w210,w0,w2,w3,w23,w119],[w130,w210,w0,w2,w3,w23,w67],[w0,w2,w3,w264,w23,w67,w119],[w265,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w266,w119],[w102,w130,w0,w2,w3,w67,w119],[w154,w102,w0,w2,w3,w23,w119],[w0,w2,w3,w267,w23,w67,w119],[w268,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w246,w67,w119],[w0,w2,w184,w3,w23,w104,w119],[w0,w172,w2,w3,w23,w67,w119],[w112,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w67,w131,w119],[w0,w172,w2,w3,w23,w104,w119],[w112,w0,w2,w3,w23,w104,w119],[w0,w2,w113,w3,w23,w104,w119],[w0,w2,w3,w23,w131,w104,w119],[w0,w2,w3,w23,w131,w119],[w173,w0,w2,w3,w23,w119],[w0,w2,w269,w3,w23,w67,w119],[w0,w222,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w104,w119],[w0,w2,w3,w23,w156,w119],[w0,w2,w3,w23,w158,w67,w119],[w2,w3,w23,w158,w67,w119],[w0,w2,w3,w23,w223,w67,w119],[w201,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w175,w119],[w0,w2,w3,w23,w132,w119],[w0,w2,w225,w3,w23,w67,w119],[w0,w224,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w138,w67,w119],[w154,w0,w2,w225,w3,w23,w119],[w154,w0,w224,w2,w3,w23,w119],[w154,w0,w2,w270,w3,w23,w119],[w154,w0,w2,w3,w23,w138,w119],[w0,w2,w3,w23,w138,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 429) (nx := stop_x_7) (decHints stop_P 3897 [18280689268241477106,4251808363377214765,2385519386176797473,265748799355597745,16293270144930644000,553958289380290034,1005344747946811170,10388325634873864268,17667050438866707852,12330275375076133058,160757404158385115,14101398510173806651,15780713303948395048,266752644898205787,10560965512746164114,10552587390945386640,1518092543528083936,12759843522448181278,16215457992091456787,1228955001966039074,16155170586582057490,16202545191155936016,3459653121916018706,2612703523321686786,10746604641169410,288534631918096661,5868493784242904865,6130896013894964501,72075203371472657,2455161163638898946,3310516330289955328,5971635530872910101,17331309250543272629,3312913394218087725,8165397147597967638,1155191025881591282,1995621305292022018,3615812265039502840,16181680182014385680,40540957084516371,2605090660068362537,8996793211433366043,7102740191928024066,2006338400516195039,410473372352982534,2963382104878568159,1962755349079334921,2315413278060560607,562314146626863616,16181680250733855264,56843209265447064,16181435663553528322,4818605937900631986,9358615626151964159,17438119373899715295,15192807452329567533,9368085395770445298,279750430758400040,10387695494806577808,657561279764029184,5866806099671376274,12686646876496266929,1153960878365913350,410227148374149662,288562449059525296,1519701028822298942,4652503949298476821,7734528843459977467,6569351842492763150,10086816182949350187,16184097940010631307,10044833695470938513,12712254816713205248,10057066331224369926,12721262191072003840,1010688992637304838,8722919461248123019,387322009225527435,3128595122101749088,42596663574932523,12970566136067599881,5412764579544899076,17786674356958378720,968043032175829206,7124463722791230238,5251300794569125378,16202559499268895200,16167198485370506672,1180226643377917373,2166338102137838357,4471438573067833350,986570736684567985,15806468111761587632,1070471190299205707,2163058716903043328,15789072410582517169,14320810977035092187,12330293610857418173,2163053547580931504,9058222400444833499,13144710703306791899,462538567554459142,1009067685430627760,13671590658122505179,770362561554919437,987414952919696388,4446179676395539892,6008649640172205622,15784557055454692099,4629050446654406707,13563794486845470,3472328295469745003,16155364999299268656,3747053164894027824,3904680483407016160,13563799658180661,233537232621646043,224619111070752526,13567298623254576,16357933681885904953,4818905340994126592,5971850269011477251,1545028745877195541,6128085267004069141,1690451866125685079,817217583905706048,2158474396314792197,5841422790133334507,6137915297737270539,16665367309753730884,1361618754766067536,102183418417493872,13075481369211351271,1546706128505081936,1518527903088055573,4284919139669840820,4715674876212769047,5135639899084707118,50959440539608903,5815566963456475224,13210559837379458391,10354302219326936864,8216292911934866632,16101414794947154101,175649468772197986,25754991507584318,8358809611456757874,8246098616209404416,362297740198499511,16100563480330327310,1519144024575137968,5861246947206436117,522443338138521169,8075489663104706329,4705219345551148816,1811255707230500631,5972924395248570549,5829706614876435525,8075769355508733783,1685154432940163767,1689290165037239920,5859553999986888823,1279549240777789777,8800842324419628107,1680037160500798175,5148868316719408151,3474023773878937415,6004392674645259574,283991694133887747,13992104463033961987,3472328102649288003,3678881304327282736,216226521633796144,50959429951042590,3312128649440919640,13045616777331430790,9422057096461244240,8218263236771841224,1041077180233559543,41708815955742901,13042549865920585767,513656923070349312,5827781093192320800,9154423266056622094,833166707393622206,16072157595995135856,148349407539723618,21987985293820383,18330459109275332841,689062025323083309,648595509462715438,826692625153591664,10426964811676050699,22711560782057655,13024936791378298123,3310401913905610173,6130830236234846450,364797136280572081,18098581182207754981,1289454476369869568,12877393782717288450,18092280195372594623,10552248761185776562,5971843830586741216,13042700643792011275,94945789717714256,3314930999637377105,626839352355005873,653550340513093392,148865676031148511,4635013325876487440,10025541134182994656,24207625576035584,7790646860459167830,11393527515838163755,289688367234766192,13042590675981612062,5405252896942191024,7678387941867547,43711408967118875,301188123175895193,10378826864580111876,16075096664040584375,3904673886325716928,7165582430504497206,7147975765130281728,14705292247896874849,7134514417696366947,7134549547230126851,6932732405322306307,12755038996746424691,13313167197611260791,230491784587952818,8378779709819268598,16158986245725261833,10378827452062392418,16254617606043366471,5853295300789166337,4251679943602679281,4255342763930557936,43380212833663760,12683738999672406961,4268853899214173618,10449398642322157947,1519145845458471232,7570561366107228583,390906619642719733,18127516657316997934,691150008236378297,459499060906596638,2157382578905482848,16153333430310793388,689061288280590737,2164332101099586606,387322009225527447,13969885325089375584,3665664633387266748,4635013875756259076,680571632511308512,12739782648005593936,3976105634261107892,2157260436709274127,3310401914931989468,10905235550623461459,8091566309540628736,10921476006716600800,1537721236771092224,1518527903088055579,1662975824900079845,5122588876609742193,8359045237832772359,8579381972766192016,1184465286602257669,5004984932306857543,1951562046066083655,1519144024575139271,5861247015925912853,1170961697364774481,8143927970920141031,17432341193349857566,16504374418992742384,4923892650464044816,5829706614087960391,12970459293137196887,5004981694706827345,1085101703797503301,5003750374769951808,4930108846975906885,306249516383790080,4971986445364421918,4662709121920664580,2163776494235831054,5005494891161314629,5859553544450295109,1519143629700290325,16077782359346582805,1663923318584242544,13020160610625587015,9740707543931895833,8391020229844629249,6158414222625961076,5140653663480141169,6181487318505181415,5859553999884587191,1690170391148974417,1184472472085794880,4734408073468305223,5136124782904308081,377743835384403783,121843597878559838,11186395081786519045,4924497451606446048,364233379761570903,13050120295577334869,8382677001076495361,1085101703797490773,2306481226068001856,1026825428546831328,4931688157693468827,612237949898539488,8399243116296543195,15788808785713175367,5148750788186726363,17583362660951429129,16181445604119983917,20250137744]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 236 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w2,w8,w3,w23,w67,w119],[w0,w2,w3,w23,w35,w67,w119],[w94,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w67,w149,w119],[w129,w0,w2,w3,w23,w67,w119],[w0,w1,w2,w3,w23,w67,w119],[w0,w1,w2,w23,w67,w119],[w4,w0,w2,w23,w67,w119],[w5,w0,w2,w3,w23,w67,w119],[w0,w51,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w57,w67,w119],[w52,w0,w2,w3,w23,w67,w119],[w58,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w67,w108,w119],[w114,w0,w2,w3,w23,w67,w119],[w0,w120,w2,w3,w23,w67,w119],[w210,w0,w2,w3,w23,w67,w119],[w0,w2,w95,w3,w23,w67,w119],[w102,w0,w2,w3,w23,w67,w119],[w0,w2,w184,w3,w23,w67,w119],[w0,w2,w3,w23,w67,w104,w119],[w0,w2,w3,w23,w104,w119],[w61,w0,w2,w3,w23,w67,w119],[w105,w0,w2,w3,w23,w119],[w0,w2,w3,w196,w23,w67,w119],[w130,w0,w2,w3,w23,w67,w119],[w0,w2,w3,w23,w124,w119],[w154,w0,w2,w3,w23,w67,w119],[w154,w0,w2,w3,w23,w119]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 236) (nx := stop_x_8) (decHints stop_P 2876 [805823323347684107,15041038552572586973,67748323927310045,8866316480712269067,2025600545055617807,14102194555347972367,4286084418629578929,5412372435980599147,16426517599598092060,14500362616370754489,2234617409428305073,2047802970470855603,2047761289331809387,17420122503604083819,2241790923765063442,7988777163307466935,6968916571450702447,10851341987155974505,17756021158950532731,14336754420500995969,15217502382123514671,3421463869524062394,13158407562278415973,7113044137858198372,819849428639856171,13156839079149399087,8283891771186917556,18076058786421177211,997948841262779329,482103935294110172,5404513824600797259,11190200474102860692,16099760158947127440,10427686961218453952,12879467035041887303,8378681227016667842,667342261408796681,1084058266883973268,4975162918972361552,795818497670164661,3405197084873060789,4701480883741570239,6660572176872479515,12804102171258828043,13014071463154820081,5422813661631941462,815351182418840404,795821290311394804,6890255690329594651,13900274147419429643,7744813954336534973,8893231900178193259,1980206908043669945,1966695396789656395,13236557658889849611,12805899463674999223,12732159595354710455,12992804641007072951,12731871556146196374,7744919340547700657,7717774528764885871,12733750972723698459,8033044575901406449,13117586795929252287,7712051984319122278,4927050171258988214,7740281366883862091,4949614779724400304,12716765327057268747,13381519102518066950,5406957856503826868,481946664102218564,12725842896394563739,11170810105617750854,11190070726155611968,15471570261917758464,17507388475376203455,16840189820036422507,13191570435828741808,12640211534965582582,17993762166392440819,940590389137498397,14266100844762609231,9154988332574670747,17919711924650375606,1052643070351985562,12890624591323773615,15681460308169831609,5457689070618386683,18135762899238395837,17820545382225751242,9195026567463444225,12622465997890433737,12748276249830995133,12686159712688827232,230210275799398070,5422527513797628011,7219796897475266224,4927050144241071723,11172950648598562379,17632793966585032779,4818922257260413111,11190070726156038623,11272334703561929728,4681170814732299375,7502821084731543030,3593607039411308432,11026694573910944521,4661404963316516016,8863602731362399417,3110659066752268688,8378824024229122092,17961164830511501321,8722919463748206535,18045707359773868041,17951233288211004355,12948446217104521667,13564564999610782704,13019772375591928831,7204065027311730623,13779884120418268991,18128036589293404081,13822099989731474220,2158560912837230514,18131413206059162500,15420245132818904639,5475003437562959951,4320288708400974651,12713445675102355327,13169210404955067647,7844418489437587696,10037269488970295563,17816068562172895051,818512416392055576,8905791112565705611,1006208236798079631,17784012201163189497,1439109192546922401,17969175556661218156,4582878799544945498,10339130843967615990,3209828207625500852,10343514457270857355,15850924645614493173,13767115656667455371,472628340479293631,10345807067149563403,13331974977957686017,14919181240598821110,554101750828894979,7350368132528509051,12612612674957633024,10347367108568068790,301182279688144787,42535746570300932,816366170970043796,815350592757228869,5425677694862577845,836274558586274971,16085510901535465653,822826489564347840,11172106041910056047,10708228453964661940,1005506810784469173,817879286505338076,6318744570195652789,1011991279783949579,13072613490768786763,5814346766385450816,13073088460099357451,6144329723376110416,8859718808207316235,12990898928942271307,17757424616278282416,5973067225456700173,11188361305939817541,13086065962546564596,8919090161224715088,13676799984360283147,12983732487329395655,15544090309147196311,13515036929916647345,11055150663624602566,4366755474522570127,4326562796411150155,14582418038219283787,17600594677691904963,15542984919951329675,1870060255435614129,14957518379203814345,10932410210300042488,809272570506059068,12733844517652593359,5437806032887199667,7770994128674569115,2161589143417553375,2158547730990840585,5700795699457362713,8883928555285098974,8886437391126985596,9159894466690283449,10646265287872832755,4294450215286062907,10930754954599485213,8897737505577488252,10637357866402707836,8871383760142802299,6967186712428354939,483686917884393067,7712044953685657184,7712045243637419883,10899960800578644779,5405644122560858368,5434508501520004788,5406860182683037851,318351239575268105,16181596228601045099,12712360684696934288,3128597401450842982,4949538776087441452,12716765327057268747,6919323891902327814,13164139360237667846,4921030053300716210,5406202865670790987,4624144448320738480,699384636400386092,13117585720202469184,6946239913464433510,16130604166824741700,7712045858476113041,12730541721169644363,7740282377461871684,12722786657642677936,339089709213944644,555262444081045611,11187215381431627883,5815586654696813024,5815630408780395787,13045609484117914891,12835785881997871952,6412386756847056052,11200651333624875967,2159206987610070519,6463479808112774938,13045616077445313803,815355237290494784,8391344423684848052,817808732643700917,12733219245465935351,12880498004075434480,833372841298169328,3221745744842111278,5753341321808543532,12734332140382461432,14550278935130283504,17492175246858359490,17431479892345223453,11460412795143547421,792832593278339848,11664053701947023115,794515945647246090,49744233656005963,6197152147604287611,14262912115287283200,8132358435668503339,3315780920929195861,42535709940167947,13381524578685464757,16840283616338819508,17993210487893532144,10199829559791045149,10439330714645908379,9195036495072780177,2161269985034679477,3191807074600876438,7058863090062564171,16096058609664527862,997841362229370273,17328444434767963657,16111909331597484573,17359416137265160097,12712264271325851883,4612460113346718468,834374327489192000,10420005262063677919,10410923454902604809,12752382198868607127,648641049485349040,8897712843043156075,9939648271257127831,1006474318866613424,4571289480417095737,17363337751083841459,13767099499377580903,17944884612229297935,508255875446640774,8903751742054766382,1006474387585958039,13555689310321867705,8884365645112363927,13381519095759870750,13382926474587754393,5448031263996228052,16112554879411264302,11211631805164393137,815350592757374363,2159207000441843893,13072613490768786763,12733246297863216960,5815566935085747056,5815566935085353812,13021235485496145163,817886300619600969,12890460430876242101,4950710100541377369,13219319016393608025,16192605285449841072,12733842042940759538,17992407226993471673,796745263896832797,836275113957570575,12734222421976256735,17994617947858383031,15666037864916967402,2132348439098800049,166815348783995]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w3,w23,w67,w119]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 63 [17994622540602797533,11182716944822148109,1224365424485717519,15272022564576228367,3430497109787541279,4751809786551141114,13123259082754077983,9292930926188802521,13267355040348704667,9845162861498873]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4554053390668017390
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 48) (p1 := 50) (p2 := 58) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127246__k13

theorem PEqualNP.Outside.V_meta_127246__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554053390668017390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554053390668017390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127246__k13.upper, PEqualNP.Outside.V_meta_127246__k13.lower⟩
