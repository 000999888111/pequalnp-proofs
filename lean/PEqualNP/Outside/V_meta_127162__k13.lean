import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127162__k13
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
def w0 : Nat := 723401728380766730
def w1 : Nat := 18229723555195321596
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18374966859414961920
def w6 : Nat := 10127624197330734220
def w7 : Nat := 9838263505978427528
def w8 : Nat := 4919131752989213764
def w9 : Nat := 3472328296227680304
def w10 : Nat := 11574427654092267680
def w11 : Nat := 10304393179985645312
def w12 : Nat := 3526372316402430192
def w13 : Nat := 8102099357864587376
def w14 : Nat := 8574984534393648896
def w15 : Nat := 4539697694678990592
def w16 : Nat := 3038287259199220266
def w17 : Nat := 13889313184910721216
def w18 : Nat := 14699973487531969536
def w19 : Nat := 12249977906276641280
def w20 : Nat := 17294086455919964160
def w21 : Nat := 5787213827046133840
def w22 : Nat := 18442521884633399280
def w23 : Nat := 11577242446809702570
def w24 : Nat := 13892690936171643084
def w25 : Nat := 67555025218437360
def w26 : Nat := 17506321826814554866
def w27 : Nat := 12153149036796881064
def w28 : Nat := 2459565876494606882
def w29 : Nat := 868082074056920076
def w30 : Nat := 12252792656044403200
def w31 : Nat := 12614488001201809920
def w32 : Nat := 14703351187253283840
def w33 : Nat := 18446462603027742720
def w34 : Nat := 9838113388281462784
def w35 : Nat := 17216961135462248174
def w36 : Nat := 17361376567555522560
def w37 : Nat := 17216960113260031488
def w38 : Nat := 12297641735351828480
def w39 : Nat := 14757170082422194176
def w40 : Nat := 12297828652328593920
def w41 : Nat := 17651002172490708212
def w42 : Nat := 17506092235042726434
def w43 : Nat := 12623495346487536162
def w44 : Nat := 18379188984066604800
def w45 : Nat := 1085086035472220160
def w46 : Nat := 17651002206850446588
def w47 : Nat := 18374686483949813760
def w48 : Nat := 18446742978492890880
def w49 : Nat := 280375465148160
def w50 : Nat := 71776119077928960
def w51 : Nat := 2459791053040053998
def w52 : Nat := 17216698429492559872
def w53 : Nat := 67253750442421998
def w54 : Nat := 12297642465496268970
def w55 : Nat := 17216699451694776558
def w56 : Nat := 17506054705618485248
def w57 : Nat := 12731676149540716544
def w58 : Nat := 13527405908887011328
def w59 : Nat := 18384294162584445474
def w60 : Nat := 13527611517561453312
def w61 : Nat := 14757394382794312704
def w62 : Nat := 2459808868564401954
def w63 : Nat := 3727573117447110656
def w64 : Nat := 12259548201515919906
def w65 : Nat := 12316782909945938124
def w66 : Nat := 47851476196393130
def w67 : Nat := 14757170958595522764
def w68 : Nat := 2459715994191571626
def w69 : Nat := 18378908608601456640
def w70 : Nat := 17216960989433360076
def w71 : Nat := 2459566460610159274
def w72 : Nat := 17149969068787297792
def w73 : Nat := 66992066674950382
def w74 : Nat := 18084767257870336000
def w75 : Nat := 17578393774649966592
def w76 : Nat := 2497847057451721386
def w77 : Nat := 18082228416801733360
def w78 : Nat := 18422537230001766400
def w79 : Nat := 18389041707765399552
def w80 : Nat := 18422817605466914560
def w81 : Nat := 1085097073538173450
def w82 : Nat := 14757432788391882478
def w83 : Nat := 12297679264776069666
def w84 : Nat := 17361652519204354810
def w85 : Nat := 18389322083230547712
def w86 : Nat := 12250071364765024000
def w87 : Nat := 3689292520605548544
def w88 : Nat := 17294102948594384640
def w89 : Nat := 48038393173158570
def w90 : Nat := 3689348595698578176
def w91 : Nat := 1085102528146640640
def w92 : Nat := 17361657973812822000
def w93 : Nat := 18085043209519168250
def w94 : Nat := 18422818335611355050
def w95 : Nat := 3674993371882992384
def w96 : Nat := 18446650250148948650
def w97 : Nat := 187647121205930
def w98 : Nat := 1080880403494997760
def w99 : Nat := 18446727516610621680
def w100 : Nat := 18397485201154441040
def w101 : Nat := 11596945995831746800
def w102 : Nat := 12320347724212513530
def w103 : Nat := 14757240726044295232
def w104 : Nat := 14717834229295628352
def w105 : Nat := 14699750011793572032
def w106 : Nat := 14717988160923552832
def w107 : Nat := 18446550907555369040
def w108 : Nat := 9799982325021313024
def w109 : Nat := 14757394657672219712
def w110 : Nat := 14429753386658220096
def w111 : Nat := 12249790989299875840
def w112 : Nat := 9800057967985347788
def w113 : Nat := 18397292786619535440
def w114 : Nat := 14757245141270676548
def w115 : Nat := 12249978593471408800
def w116 : Nat := 14699974312165690560
def w117 : Nat := 9799982874777127040
def w118 : Nat := 14718964544429114436
def w119 : Nat := 18374687514741965040
def w120 : Nat := 12249791719444316330
def w121 : Nat := 14699750063333179596
def w122 : Nat := 9799982909136865416
def w123 : Nat := 13835269989369692352
def w124 : Nat := 18446743322090274640
def w125 : Nat := 280719062531920
def w126 : Nat := 18037191733322775120
def w127 : Nat := 6125175870115086080
def w128 : Nat := 5787406241581039440
def w129 : Nat := 12249978636421081770
def w130 : Nat := 14699974363705298124
def w131 : Nat := 14719114078010526788
def w132 : Nat := 14719114662126079180
def w133 : Nat := 14757394674852088900
def w134 : Nat := 18374779942438196480
def w135 : Nat := 18374967890207113200
def w136 : Nat := 18446463633819894000
def w137 : Nat := 264913582878960
def w138 : Nat := 67818908009165040
def w139 : Nat := 72056494543077120
def w140 : Nat := 1030792151280
def w141 : Nat := 12297922840961417130
def w142 : Nat := 17294087486712115440
def w143 : Nat := 5787389748906618960
def w144 : Nat := 4899991454568432708
def w145 : Nat := 186916976765440
def w146 : Nat := 18374967589559402410
def w147 : Nat := 730144440490
def w148 : Nat := 17361377598347673840
def w149 : Nat := 225176545447116
def w150 : Nat := 18432107379212156928
def w151 : Nat := 18293041148498669568
def w152 : Nat := 6196671613727866880
def w153 : Nat := 17654374426193489920
def w154 : Nat := 6182410724573992396
def w155 : Nat := 6196759574658109440
def w156 : Nat := 57421771435671756
def w157 : Nat := 8430867147260982528
def w158 : Nat := 18432388630850633676
def w159 : Nat := 17908837185407744136
def w160 : Nat := 18384537154654240546
def w161 : Nat := 15924971278159633664
def w162 : Nat := 2315115122590281968
def w163 : Nat := 15986934255957377024
def w164 : Nat := 11529479962335703280
def w165 : Nat := 4957412933946328268
def w166 : Nat := 5832250510525092080
def w167 : Nat := 18446649520004508160
def w168 : Nat := 17726151576063570160
def w169 : Nat := 13416428008381659696
def w170 : Nat := 14974187289516638208
def w171 : Nat := 17348130476094714048
def w172 : Nat := 12307399677712313036
def w173 : Nat := 17307597460963651632
def w174 : Nat := 3472540227093983472
def w175 : Nat := 18432387754677305088
def w176 : Nat := 3675217672255110912
def w177 : Nat := 1152640029898506240
def w178 : Nat := 18446726485818470400
def w179 : Nat := 6124988953138320640
def w180 : Nat := 9982943851654580874
def w181 : Nat := 3732415143318664140
def w182 : Nat := 12288259087233755784
def w183 : Nat := 1138302174930669516
def w184 : Nat := 12316969972951591662
def w185 : Nat := 17365019232399323388
def w186 : Nat := 14915938461998386944
def w187 : Nat := 18216198479838769152
def w188 : Nat := 18216212550151634124
def w189 : Nat := 18413248040372076424
def w190 : Nat := 17207390840222969548
def w191 : Nat := 17316604797659443280
def w192 : Nat := 18388477864458649392
def w193 : Nat := 14916149568230969088
def w194 : Nat := 14699749187159851008
def w195 : Nat := 3746713415867891712
def w196 : Nat := 57420895262343168
def w197 : Nat := 14771525306237779968
def w198 : Nat := 14700029562624999168
def w199 : Nat := 922126094231669964
def w200 : Nat := 768438411859724970
def w201 : Nat := 12252792698994076170
def w202 : Nat := 14703351238792891404
def w203 : Nat := 57646071807790284
def w204 : Nat := 8608480565726806016
def w205 : Nat := 18229722472863562752
def w206 : Nat := 6917527929740066560
def w207 : Nat := 17361641478454046720
def w208 : Nat := 9259542125160231152
def w209 : Nat := 9223513326783361264
def w210 : Nat := 5832426432385577200
def w211 : Nat := 8102240094808764416
def w212 : Nat := 8608630100734312192
def w213 : Nat := 6124047754004856060
def w214 : Nat := 18446744069414584320
def w215 : Nat := 11529390970613309440
def w216 : Nat := 17361464872083148880
def w217 : Nat := 17361641477096079360
def w218 : Nat := 4042322160
def w219 : Nat := 17316428875798958160
def w220 : Nat := 5497853135693827148
def w221 : Nat := 6872316418017198080
def w222 : Nat := 18446744071025196800
def w223 : Nat := 11529216141285130240
def w224 : Nat := 11529495424217972480
def w225 : Nat := 18446602241004474112
def w226 : Nat := 9223652416346455808
def w227 : Nat := 141288591651056
def w228 : Nat := 9259681763136962544
def w229 : Nat := 9223513328125538544
def w230 : Nat := 17578660955975578368
def w231 : Nat := 8608630099308248832
def w232 : Nat := 17361657969770561280
def w233 : Nat := 17940362861956597896
def w234 : Nat := 17361640450346250240
def w235 : Nat := 9187201948296675328
def w236 : Nat := 11529215048752824320
def w237 : Nat := 6917247554274918400
def w238 : Nat := 6845751813362221040
def w239 : Nat := 176609055252640
def w240 : Nat := 18446567056632405760
def w241 : Nat := 3689573990428311552
def w242 : Nat := 3472469858349789424
def w243 : Nat := 3689490427544600576
def w244 : Nat := 9165951138904694528
def w245 : Nat := 11574532107696930720
def w246 : Nat := 45212605339443360
def w247 : Nat := 11574428059419279360
def w248 : Nat := 6872316011595390720
def w249 : Nat := 3472329120861401328
def w250 : Nat := 3689349690056245248
def w251 : Nat := 12297829379609722880
def w252 : Nat := 12541412310919154700
def w253 : Nat := 11529391657808076960
def w254 : Nat := 11529479959651287040
def w255 : Nat := 868260890725363374
def w256 : Nat := 723578337436019370
def w257 : Nat := 11673509053530677922
def w258 : Nat := 18446744069632625676
def w259 : Nat := 17510263576219090944
def w260 : Nat := 9223559686670822058
def w261 : Nat := 13835269165557018864
def w262 : Nat := 18446742978477162240
def w263 : Nat := 18226345803113352192
def w264 : Nat := 9800020439108463274
def w265 : Nat := 14699973488353017072
def w266 : Nat := 768614333720210090
def w267 : Nat := 17293822573129236480
def w268 : Nat := 11529402695874030250
def w269 : Nat := 17361641477111808000
def w270 : Nat := 1085366410937368320
def w271 : Nat := 11529391700757749930
def w272 : Nat := 17294087547110031360
def w273 : Nat := 17361641477096140800
def w274 : Nat := 12252616777133591050
def w275 : Nat := 18229723502847249408
def w276 : Nat := 11574427654092267520
def w277 : Nat := 13889312361085464816
def w278 : Nat := 17524618800031334400
def w279 : Nat := 6655471822963539036
def w280 : Nat := 17294087482685521920
def w281 : Nat := 12442597689079430316
def w282 : Nat := 4026593520
def w283 : Nat := 11683079202741068450
def w284 : Nat := 868345960889908476
def w285 : Nat := 9187201404974890752
def w286 : Nat := 6845575888801652480
def w287 : Nat := 8102098876828250112
def w288 : Nat := 8070574160465653872
def w289 : Nat := 17831985136539267072
def w290 : Nat := 8575126302674188272
def w291 : Nat := 9223512778369724416
def w292 : Nat := 18410996206205468656
def w293 : Nat := 141287244230896
def w294 : Nat := 9151454081045237504
def w295 : Nat := 5787390436101386480
def w296 : Nat := 8608480056630015744
def w297 : Nat := 9838394347862163336
def w298 : Nat := 9869912329716037880
def w299 : Nat := 9259542604310151408
def w300 : Nat := 17940362382806677640
def w301 : Nat := 17908837666444081400
def w302 : Nat := 12948890169216578304
def w303 : Nat := 5498049948275244876
def w304 : Nat := 11529475409670368460
def w305 : Nat := 16095807897365105664
def w306 : Nat := 6845717502463369164
def w307 : Nat := 9259542123273814144
def w308 : Nat := 12898506148373639936
def w309 : Nat := 17027244106307136588
def w310 : Nat := 11574251045037015040
def w311 : Nat := 6845751810662137600
def w312 : Nat := 11574426966897500160
def w313 : Nat := 5497994422938029260
def w314 : Nat := 6872491933455875840
def w315 : Nat := 11529496519434608640
def w316 : Nat := 18420003542893920160
def w317 : Nat := 18401706982208700160
def w318 : Nat := 14721365585766960128
def w319 : Nat := 14757395255531667456
def w320 : Nat := 11600991167830753280
def w321 : Nat := 281470681743360
def w322 : Nat := 5476602324703038668
def w323 : Nat := 6845752904284897280
def w324 : Nat := 11574427651397386240
def w325 : Nat := 11574532513023918080
def w326 : Nat := 18374967950353367040
def w327 : Nat := 6845752905878757120
def w328 : Nat := 6872211560685568000
def w329 : Nat := 6872316014290272000
def w330 : Nat := 11529390972207169280
def w331 : Nat := 11574426968497585920
def w332 : Nat := 6872492339877707520
def w333 : Nat := 17294104039784448000
def w334 : Nat := 18446742978476179200
def w335 : Nat := 17294104043811041280
def w336 : Nat := 71776123356119040
def w337 : Nat := 280379507408880
def w338 : Nat := 263886832988400
def w339 : Nat := 17361640450330521600
def w340 : Nat := 17294087482685583600
def w341 : Nat := 17294087486712115200
def w342 : Nat := 17723342341202247680
def w343 : Nat := 6868270152401616720
def w344 : Nat := 5836471947981967440
def w345 : Nat := 15875466797899644144
def w346 : Nat := 5826796984389660924
def w347 : Nat := 6705014373813649164
def w348 : Nat := 18229710308707663872
def w349 : Nat := 17361429550272098352
def w350 : Nat := 13889312360277000192
def w351 : Nat := 11719107999768421026
def w352 : Nat := 868349203842924288
def w353 : Nat := 17578661995559780352
def w354 : Nat := 868349255382531852
def w355 : Nat := 12587279134267211694
def w356 : Nat := 11718929878884679842
def w357 : Nat := 18446744069616762636
def w358 : Nat := 17578394814234230784
def w359 : Nat := 9800020438561106602
def w360 : Nat := 18446673709260337392
def w361 : Nat := 4539908800106204928
def w362 : Nat := 13889101254852931824
def w363 : Nat := 17365863601763450880
def w364 : Nat := 18446686903399873776
def w365 : Nat := 3675217671449743104
def w366 : Nat := 14757170083230707952
def w367 : Nat := 11529391520369123456
def w368 : Nat := 17294087280553685184
def w369 : Nat := 1081144286285725440
def w370 : Nat := 18374967735588290508
def w371 : Nat := 11529400350821886088
def w372 : Nat := 17294100526232829132
def w373 : Nat := 5764700175410943044
def w374 : Nat := 11577066524949217450
def w375 : Nat := 17510051430386381568
def w376 : Nat := 18442520853841248000
def w377 : Nat := 17524350579108937728
def w378 : Nat := 868294004923223244
def w379 : Nat := 18446744069682954240
def w380 : Nat := 1085367505901322240
def w381 : Nat := 1081144290327986160
def w382 : Nat := 11574251775181455530
def w383 : Nat := 17361377658729922560
def w384 : Nat := 12659618186118823850
def w385 : Nat := 18446744069667290880
def w386 : Nat := 1085366410937303040
def w387 : Nat := 71776123104522480
def w388 : Nat := 11574438692158220970
def w389 : Nat := 18446463693949501440
def w390 : Nat := 868082077290777804
def w391 : Nat := 723402415575534250
def w392 : Nat := 868082898690641100
def w393 : Nat := 17361641481138401280
def w394 : Nat := 5764695828904038480
def w395 : Nat := 11574427654260697770
def w396 : Nat := 11574427697041940650
def w397 : Nat := 17361641541520588800
def w398 : Nat := 4557431712371441664
def w399 : Nat := 868293180289502220
def w400 : Nat := 11574251732231782560
def w401 : Nat := 1085366475109171200
def w402 : Nat := 17678306344928542720
def w403 : Nat := 723577650241251850
def w404 : Nat := 17361377594305413120
def w405 : Nat := 922125269597948940
def w406 : Nat := 11529391657986992810
def w407 : Nat := 11529402695884516010
def w408 : Nat := 17294086455935693040
def w409 : Nat := 11529391657808076800
def w410 : Nat := 18446612720724707464
def w411 : Nat := 8608349214746279936
def w412 : Nat := 9259665749612490992
def w413 : Nat := 9838387132317104376
def w414 : Nat := 2315026818062655648
def w415 : Nat := 9151454082924314368
def w416 : Nat := 18396359284067467084
def w417 : Nat := 6872493027072409600
def w418 : Nat := 18446639212082995360
def w419 : Nat := 18374862405810298880
def w420 : Nat := 281062659915680
def w421 : Nat := 18374966855136706560
def w422 : Nat := 6872211557990727680
def w423 : Nat := 18446462598732840960
def w424 : Nat := 6845575891486048000
def w425 : Nat := 18401707390224367360
def w426 : Nat := 18374742559042843392
def w427 : Nat := 18374702976624234240
def w428 : Nat := 176611750092960
def w429 : Nat := 264917625139440
def w430 : Nat := 280379743338240
def w431 : Nat := 18374967954631622400
def w432 : Nat := 18374686483949879040
def w433 : Nat := 17654379923751630080
def w434 : Nat := 17723341293061797120
def w435 : Nat := 723671108729634570
def w436 : Nat := 11673508357745975808
def w437 : Nat := 578900199373056682
def w438 : Nat := 17510262536618963712
def w439 : Nat := 17348129651460993024
def w440 : Nat := 18446686903399861248
def w441 : Nat := 18446744072850505728
def w442 : Nat := 13835322972086268144
def w443 : Nat := 3746770585305219072
def w444 : Nat := 14700027294882266352
def w445 : Nat := 18446463479201071308
def w446 : Nat := 12658210811234942890
def w447 : Nat := 18446744069666307840
def w448 : Nat := 17365599783380582400
def w449 : Nat := 17361656943020670720
def w450 : Nat := 18446726485550100480
def w451 : Nat := 17361376567555584240
def w452 : Nat := 3689560744749170688
def w453 : Nat := 67555029245030640
def w454 : Nat := 11529401965729589760
def w455 : Nat := 11574438689463336960
def w456 : Nat := 720763587668257450
def w457 : Nat := 17365598692207165440
def w458 : Nat := 1081145381250662400
def w459 : Nat := 17361658034195005440
def w460 : Nat := 1081145381502324480
def w461 : Nat := 18374950366740480000
def w462 : Nat := 281406257299200
def w463 : Nat := 18379188984082333440
def w464 : Nat := 17294102944567852800
def w465 : Nat := 17294086456171626240
def w466 : Nat := 1085102592318504960
def w467 : Nat := 17361640450598895360
def w468 : Nat := 1085366475109236480
def w469 : Nat := 17361640446303928320
def w470 : Nat := 1085103623110656000
def w471 : Nat := 1081144286285664000
def w472 : Nat := 4919281870686178508
def w473 : Nat := 13835269164735971328
def w474 : Nat := 211930866303168
def w475 : Nat := 18378344610675883788
def w476 : Nat := 18446744072837188608
def w477 : Nat := 876173328588
def w478 : Nat := 18374950366740541440
def w479 : Nat := 281406257299440
def w480 : Nat := 18442521880339415040
def w481 : Nat := 14757183328101338124
def w482 : Nat := 18446479095702163200
def w483 : Nat := 18442521884617670400
def w484 : Nat := 1080880407521591040
def w485 : Nat := 18379189048490131200
def w486 : Nat := 225179981368524
def w487 : Nat := 14699973487545339084

def s0_T : Nat := 17795682518166861558
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16,128]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 9024225452096257340
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,8,11,13,14],[0,6,9,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,16,256,2048,8192,16384]
def s1_QM : List Nat := [1,64,512,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 6 4 16 1118481 16777215 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [736]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 18409870289111154556
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,3,4,5,6,8,15],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64,256,32768]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 3 7 2 4 5461 16383 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [2016]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w7,w4,w3],[w8,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10416984888683040912
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [16,128]
def s4_QM : List Nat := [1,8,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,2,1]]
def s4_d_1 : List (List Nat) := [[w9,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w10,w4,w3],[w9,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 15625477333024561368
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [2,4,32]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 8061566342733524960
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],true),(6148914691236517205,3,[2,1,3],false),(3689348814741910323,3,[2,0,3],false),(17361641481138401520,4,[3,0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,3,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(3,[]),(4,[]),(0,[(3,0,2)]),(5,[]),(1,[(0,0,1)]),(2,[(0,0,2)]),(2,[(3,1,2)]),(5,[(0,0,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[5,6,7,8,9,10,11,13,14],[0,1,2,4,12,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384]
def s6_QM : List Nat := [1,2,4,16,4096,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 13 13 63 9 6 64 285942833483841 18014398509481983 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[8,1,2,5,3,6,14,13,4,9,23,10,18,19,0,7],[24,25,11,28,26,12,15,22,17,20,21,16]]
def s6_d_3 : List (List Nat) := [[w11,w2,w4,w3],[w12,w10,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [59]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w13,w2,w4,w3,w5],[w14,w2,w4,w3,w5],[w15,w2,w4,w3,w5],[w16,w2,w17,w3,w5],[w15,w2,w17,w3,w5],[w10,w18,w4,w3,w5],[w9,w19,w2,w3,w5],[w12,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 15 [6206628809806476321]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 8 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w7,w2,w4,w3,w5],[w10,w2,w4,w3,w5],[w10,w4,w3,w5],[w9,w2,w3,w5],[w19,w2,w4,w3,w5],[w2,w4,w20,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 8) (nx := s6_x_4) (decHints s6_P 122 [2382795918660538642,4913731905033228593,85903816998859066,482741890431269168,2323331706154195774,1449605456626704446,1239353120186913315,5369650837303617,4595682125093]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 6 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 6) (nx := s6_x_5) (decHints s6_P 28 [4745609902409781783,1955734369753611953,64]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 8391460049216894068
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 4 2 4 85 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 9182979761359585136
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s8_QM : List Nat := [1,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 3 7 2 4 5461 16383 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 18068717411758045888
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [64,128,2048,4096]
def s9_QM : List Nat := [4,8,16,32,256]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,2]]
def s10_d_1 : List (List Nat) := [[w10,w17],[w9,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w10,w4,w3],[w9,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [4896]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8946537173095054376
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 7 7 127 5 7 128 270549121 34359738367 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,6,4,2,8,0,3,5,7,10,11,9]]
def s11_d_3 : List (List Nat) := [[w6,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [5]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w7,w2,w4,w3,w5],[w8,w2,w4,w3,w5],[w2,w17,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 7 [24389168]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 23 [2381052768370114840,8623554817]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 9220135025229725684
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[2]],[2,4,7,8,11,12,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,128,256,2048,4096,8192,16384]
def s12_QM : List Nat := [1,8,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 7 8 3 8 2396745 16777215 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,7,6,3,4]]
def s12_d_3 : List (List Nat) := [[w2,w4,w20,w22],[w23,w4,w3,w5],[w2,w24,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w2,w4,w20,w3,w5],[w2,w4,w3,w5,w22],[w25,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 6 [3227682]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 10 [59727393972240]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 10376451873551978496
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[12,15],[4,7,8,11,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4096,32768]
def s13_QM : List Nat := [16,128,256,2048,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2784]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9219009108142751728
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,5,6,7,8,9,10,11,13,14],[0,1,2,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192,16384]
def s14_QM : List Nat := [1,2,4,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 10 4 16 73300775185 1099511627775 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 6904123577324298192
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,7,8,11,14],[0,5,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,128,256,2048,16384]
def s15_QM : List Nat := [1,32,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 8 4681 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 6365935209750747224
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [8,16,64]
def s16_QM : List Nat := [1,2,4,32,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w2,w26],[w27,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w7,w2,w3],[w28,w2,w3],[w2,w3,w1],[w29,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [16]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [12816]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 8572300626509622784
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,16,20),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (1080880403494997760,4,[4,0,1],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (9838263505978427528,4,[4,2,3],false) := mkSlice (w := 3) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1085102592571150095,6,[4,0,1,3],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (3689348814741910323,4,[2,3,0,4],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(71776119077928960,4,[0,1,2],false),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(1080880403494997760,4,[4,0,1],false),(6148914691236517205,4,[2,3,1,4],false),(9838263505978427528,4,[4,2,3],false),(1085102592571150095,6,[4,0,1,3],false),(868082074056920076,3,[0,4,3],false),(3689348814741910323,4,[2,3,0,4],false),(4222189076152335,4,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(2,[(0,0,2)]),(5,[(2,0,1)]),(5,[(0,0,1)]),(2,[]),(6,[(0,1,2),(1,1,2)]),(7,[]),(6,[]),(8,[]),(6,[(1,0,1)]),(0,[(2,0,2)]),(6,[(1,0,3)]),(5,[]),(6,[(0,1,2)]),(6,[(1,1,2)]),(6,[(2,1,2)]),(0,[(1,0,2)]),(6,[(0,0,1)]),(3,[(0,0,1)]),(0,[(2,1,2)]),(6,[(2,0,2)]),(6,[(0,0,2)]),(6,[(3,0,2),(3,4,1)]),(9,[]),(6,[(3,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[9,10,11,13,14,17,18,20,21,22,23,25,26,28,29,30],[1,2,3,4,5,6,7,8,12,16,19,24,27,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [512,1024,2048,8192,16384,131072,262144,1048576,2097152,4194304,8388608,33554432,67108864,268435456,536870912,1073741824]
def s17_QM : List Nat := [2,4,8,16,32,64,128,256,4096,65536,524288,16777216,134217728,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 29 29 16383 16 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,1073807364]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[8,0,1,11,3,16,4,5,6,27,17,29,2,15,21,12],[30,31,33,7,41,34,35,36,32,39,43,45,48,49,50,51],[46,38,40,42,44,56,19,24,63,64,69,9,14,18,52,53],[54,57,58,70,37,10,83,85,89,91,47,55,60,61,101,22],[111,67,68,113,114,116,71,117,72,73,120,59,62,79,80,13],[99,100,105,20,23,108,109,66,110,25,26,106,112,119,122,124],[125,129,130,126,138,139,76,28,77,142,136,143,133,81,82,84],[127,134,86,150,115,87,88,153,151,152,90,155,92,128]]
def s17_d_3 : List (List Nat) := [[w30,w31,w32,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w34,w35,w36,w5,w33],[w7,w37,w3,w5,w33],[w38,w39,w35,w36,w5],[w40,w4,w41,w5,w33],[w38,w4,w42,w5,w33],[w2,w43,w4,w5,w33],[w30,w31,w4,w44,w33],[w45,w30,w32,w33],[w40,w4,w46,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 9 [295860278632581921]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 9 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w34,w35,w3,w5,w33],[w34,w2,w4,w36,w5,w33],[w45,w34,w2,w4,w5,w33],[w7,w35,w36,w5,w33],[w7,w35,w3,w47,w5,w33],[w7,w35,w3,w5,w33,w48],[w49,w7,w35,w3,w5,w33],[w50,w7,w35,w3,w5,w33],[w51,w2,w39,w3,w5,w33],[w38,w39,w35,w3,w5,w33],[w38,w4,w35,w36,w5,w33],[w2,w4,w52,w36,w5,w33],[w2,w4,w52,w36,w5],[w53,w2,w4,w3,w5,w33],[w40,w4,w35,w3,w5,w33],[w2,w4,w37,w3,w5,w33],[w54,w4,w35,w3,w5,w33],[w2,w4,w55,w3,w5,w33],[w2,w4,w56,w5,w33],[w2,w4,w26,w47,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 50 [12721385503911807094,938358836476840112,1635007537957635712,16147094706710773761,2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w2,w4,w26,w5,w33,w48],[w49,w2,w4,w26,w5,w33],[w50,w2,w4,w26,w5,w33],[w2,w57,w58,w4,w5,w33],[w2,w58,w4,w36,w5,w33],[w2,w58,w4,w3,w5,w48],[w50,w2,w58,w4,w3,w5],[w28,w38,w4,w36,w5,w33],[w2,w4,w42,w5,w33],[w2,w4,w3,w5,w59,w33],[w2,w60,w4,w3,w5,w33],[w28,w2,w61,w3,w5,w33],[w62,w2,w4,w3,w5,w33],[w63,w2,w4,w3,w5,w33],[w45,w64,w2,w4,w5,w33],[w49,w64,w2,w4,w3,w33],[w2,w65,w4,w3,w5,w33],[w66,w2,w67,w4,w3,w33],[w68,w2,w4,w36,w5,w33],[w45,w68,w2,w4,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 43 [2319928646700145446,72210954443231819,2396103019105393411,1065459]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w38,w2,w39,w4,w36,w5],[w45,w30,w4,w5,w33],[w45,w30,w4,w44,w33],[w45,w2,w4,w69,w44,w33],[w40,w4,w70,w3,w5,w33],[w71,w2,w61,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 9) (nx := s17_x_4) (decHints s17_P 39 [1955197627605833392,2604243984619525147,12759212432212836786,73154914]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2))
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2))
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 46 = s17_d_5.length := rfl
def s17_d_6_0 : List (List Nat) := [[w34,w2,w4,w3,w5,w33],[w7,w35,w3,w5,w33],[w7,w2,w4,w36,w5,w33],[w45,w7,w2,w4,w5,w33],[w7,w2,w4,w3,w47,w5,w33],[w7,w2,w4,w3,w5,w33,w48],[w49,w7,w2,w4,w3,w5,w33],[w50,w7,w2,w4,w3,w5,w33],[w38,w4,w35,w3,w5,w33],[w2,w4,w72,w3,w33],[w73,w2,w4,w3,w33],[w2,w4,w52,w3,w5,w33],[w2,w4,w35,w36,w5,w33],[w2,w4,w35,w3,w47,w5,w33],[w2,w4,w35,w3,w5,w33,w48],[w49,w2,w4,w35,w3,w5,w33],[w50,w2,w4,w35,w3,w5,w33],[w2,w4,w26,w5,w33],[w2,w58,w4,w3,w5,w33],[w28,w38,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 46) (nx := s17_x_5) (decHints s17_P 337 [8469041369481172566,6364395859431085835,986323366809439064,11754958852417354526,15781328950918398266,4904455223373851168,8869418498653230769,1198040130338756161,7832113020373960216,2840688492681851063,135703936657138193,16243922477961581086,136337250909552898,279819131224711774,13240582991462269758,13141500643778569,306245943744803021,106679020737378240,14128035228126810252,8672999799324937,2067433996462248028,13970445242846043652,5919735557629657793,1459500539446547712,1231454078904390946,2839369006875898407,31426]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w28,w2,w4,w36,w5,w33],[w28,w2,w4,w3,w47,w5,w33],[w28,w2,w4,w3,w5,w33,w48],[w49,w28,w2,w4,w3,w5,w33],[w50,w28,w2,w4,w3,w5,w33],[w2,w4,w3,w74,w5,w33],[w2,w4,w3,w75,w5,w33],[w76,w2,w4,w3,w5,w33],[w2,w4,w77,w5,w33],[w66,w2,w18,w4,w3,w33],[w2,w4,w3,w5,w78,w33],[w64,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w79,w33],[w66,w2,w39,w4,w3,w5,w33],[w66,w45,w2,w4,w5,w33],[w49,w66,w2,w4,w3,w33],[w68,w2,w39,w4,w3,w5,w33],[w68,w2,w4,w3,w5,w33],[w38,w2,w4,w3,w5,w80,w33],[w38,w2,w39,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 46) (nx := s17_x_5) (decHints s17_P 363 [4626041713545380000,10064421467664158736,12880585000294026176,17466963769037885762,13862643843977691152,1086576990436475851,6774014731043938339,2162769814566745011,3323727941967287361,4378343301909250816,1153277823160156208,2166268817048862785,139055108293255509,1446254782963769630,217585990148113438,3530844382160822531,2238678242509979654,14185289223211431258,221995864700379758,1449613795327545603,2450261984700289268,2458422423003873808,17375521854711800082,152581758846755265,6918959924809441025,2311544197657682705,1447642714331014402,18189021069338235409]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w38,w2,w4,w36,w5,w33],[w45,w38,w2,w4,w5,w33],[w81,w2,w4,w5,w33],[w38,w2,w4,w3,w5,w33],[w2,w82,w3,w5,w33],[w83,w2,w4,w3,w5,w33],[w83,w4,w3,w5,w33],[w2,w4,w84,w5,w33],[w2,w4,w3,w85,w33],[w86,w2,w4,w3,w33],[w87,w2,w4,w36,w5,w33],[w45,w2,w4,w5,w33],[w2,w4,w3,w44,w33],[w2,w4,w88,w3,w33],[w45,w2,w4,w5,w44,w33],[w45,w2,w4,w44,w33],[w45,w2,w4,w88,w33],[w89,w2,w4,w3,w5,w33],[w40,w2,w4,w3,w5,w33],[w40,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 46) (nx := s17_x_5) (decHints s17_P 393 [16226534569371786001,1234289435530408481,1360703020423323586,8224168962506648353,16154412116246340129,3819142841899179553,2387507526542168832,16145439713171726369,2441285263797075473,8538285546088649216,1290103306029851831,17698143523046654,581335868179079472,16303334245217993006,2170139282975628817,919579345947845138,13874184181120241667,2441007338880098332,16303636345053896798,16153055072170036741,2162257914636604081,152560549269209570,16324777762987446606,1377561491027537410,2162484291815211057,1107335817042505970,2440968596629926173,14830239646867550,5404434868993073683,8049657745719308291,16210162904888918063,2166763988420194550,130580]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w90,w2,w3,w5,w33],[w91,w2,w4,w5,w33],[w54,w2,w4,w3,w5,w33],[w2,w4,w92,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 46) (nx := s17_x_5) (decHints s17_P 62 [1288050248288063456,6782949010563719198,1369152217344251360,1365401442735694114,13545847394787345,123184]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := ((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3))
def s17_x_6 := toC16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6 : 64 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w7,w2,w4,w3,w5,w33],[w2,w4,w35,w3,w5,w33],[w28,w2,w4,w3,w5,w33],[w2,w4,w3,w93,w5,w33],[w0,w2,w4,w3,w5,w33],[w19,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w94,w33],[w66,w2,w4,w3,w5,w33],[w95,w2,w4,w3,w5,w33],[w38,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w33,w96],[w97,w2,w4,w3,w5,w33],[w87,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w22,w33],[w98,w2,w4,w3,w5,w33],[w2,w4,w36,w5,w33],[w2,w4,w3,w5,w33,w99],[w45,w2,w4,w3,w5,w33],[w45,w2,w4,w5,w33],[w2,w4,w3,w47,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 64) (nx := s17_x_6) (decHints s17_P 1008 [9318970038379749376,2330636000177521748,5931893819726366128,721988834381660754,13523038486806313482,16297966498187583691,3665983946444646866,1059504826695561952,2164459970362375168,224622529184856972,1125913628531712,157068598987259905,17151155582882096430,2163086631815471148,136055944523219427,1154578482323512835,10376575041402847232,4611739026380240020,16150735096763125760,231340073431348017,1245607065877873459,81943367777259796,2692609565309076077,1306344205331276325,1382356682448904481,9089637480345506366,153687888834448929,4756419141481693461,1306608981289091810,4913216363251700002,4747150395636195363,6998067235970503983,2239490218709369362,2144296456455016721,16163419200073679169,281479275012145,7926618597363899905,3388119841161420289,1239527974533559030,6472325920757007887,1230082095872926236,1087671335940930338,2391345097420656919,2729619124738187661,2535000122247487525,1305510693761654819,135619197606695650,2529386448878050831,2476437946545942273,2171036364204823122,2382987416842715889,2163135204611514657,1288261439345339907,1288120619529932335,107524738318946648,3683383611618369326,3666543632789418800,3473124014849995523,72067497715773486,135956116046610990,6782952231801979136,16214615636303544803,4904951612151805617,17385040128278339521,2167110197684670739,3615829775116808672,1377823517809958942,144118705970745374,2590728683935105536,3688976080300872160,3675785240022036528,3471765359159358944,4592877781146263859,13984240734396272900,7201348094725885229,5264493063478054928,6778505948799505561,16213385204638763412,105419992269110]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w2,w4,w3,w5,w33,w48],[w49,w2,w4,w3,w5,w33],[w50,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 64) (nx := s17_x_6) (decHints s17_P 151 [1347775551889013675,1304705899016623134,2166992569437721105,1229515954694602260,1374545745664924944,1302347468046865168,1238776805654073837,14678323219975443696,2216300197785433049,10872011596734501934,72410610840718561,14750380805155008785,1289258824280110288,2046]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := (s17_d_7_0 ++ s17_d_7_1)
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append s17_l_7_0 s17_l_7_1)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 23 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 23) (nx := s17_x_7) (decHints s17_P 42 [12337538282268875531,4523811635035360187,18000922334163812367,4590166624845242144,14106050081266535580,4]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 6914256831107063796
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,3,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,0,2)]),(1,[(3,1,2)]),(0,[(3,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[2]],[2,4,5,6,7,8,9,11,12,14],[0,3,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,16,32,64,128,256,512,2048,4096,16384]
def s18_QM : List Nat := [1,8,8192,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 7 7 15 10 4 16 73300775185 1099511627775 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,1,9,7,13,10,16,0,3,4,5,6,8,14,15,17],[11,12,20]]
def s18_d_3 : List (List Nat) := [[w2,w4,w3,w100],[w101,w2,w4,w5],[w2,w4,w20,w22],[w102,w4,w3,w5],[w23,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [7]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w10,w2,w4,w3,w5],[w2,w4,w3,w93,w5],[w66,w2,w4,w3,w5],[w21,w2,w4,w3,w5],[w2,w4,w20,w3,w5],[w2,w4,w3,w5,w22],[w25,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 24 [1203639888658929665,374472992]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 7 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 7) (nx := s18_x_4) (decHints s18_P 27 [2572317768401551616,7735776790005743691,1972]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 4377212965800049664
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[10,12,15,17,18,20,23,27,29],[2,4,8,16,22,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [1024,4096,32768,131072,262144,1048576,8388608,134217728,536870912]
def s19_QM : List Nat := [4,16,256,65536,4194304,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 9 6 64 285942833483841 18014398509481983 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [110560]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 9218952826891291840
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,7,10,11,14,20,21,24,29,30],[2,4,5,8,15,16,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,1024,2048,16384,1048576,2097152,16777216,536870912,1073741824]
def s20_QM : List Nat := [4,16,32,256,32768,65536,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [126944]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 8935278002225314816
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[10,11,12,13,14],[2,3,4,8,9,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [1024,2048,4096,8192,16384]
def s21_QM : List Nat := [4,8,16,256,512,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 5 6 64 17043521 1073741823 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 8646910461930897216
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(11574427654092267680,4,[1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(723401728380766730,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,1),(1,4,2)]),(2,[]),(2,[(3,2,3),(3,4,0)]),(0,[]),(2,[(2,2,3),(3,4,0)]),(3,[(0,0,1)]),(1,[(0,0,2),(3,0,1)]),(1,[(3,0,1)]),(1,[]),(3,[]),(4,[]),(2,[(2,0,3),(3,4,1)]),(3,[(0,0,2)]),(2,[(3,2,3)]),(2,[(0,2,3)]),(1,[(0,2,3),(1,2,3)]),(2,[(0,2,3),(1,2,3)]),(1,[(2,2,3),(1,4,0)]),(1,[(2,2,3),(3,4,0)]),(1,[(3,2,3),(3,4,0)]),(2,[(2,2,3),(3,4,1)]),(2,[(3,2,3),(3,4,1)]),(1,[(0,0,2)]),(1,[(2,0,3)]),(1,[(0,2,3)]),(2,[(2,2,3)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(1,[(2,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[3]],[6,10,11,12,13,14,15,17,18,19,20,22,23,24,25,26,29,30],[1,2,4,7,27,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,4194304,8388608,16777216,33554432,67108864,536870912,1073741824]
def s22_QM : List Nat := [2,4,16,128,134217728,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 30 30 63 18 6 64 (ofL [18300341342965825,4467856773185]) (ofL [1152921504606846975,281474976710655]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[4,2,11,9,10,0,8,27,30,1,38,32,3,16,29,31],[35,41,42,15,26,33,36,6,34,5,40,39,43,46,50,57],[62,25,53,64,44,45,47,48,51,54,59,17,22,24,28,56],[61,67,49,93,7,99,58,122,14,69,71,72,76,20,23,37],[90,106,107,108,111,55,60,65,68,70,73,74,75,63,136,137],[79,139,140,143,85,78,52,98,103,100,110,12,13,112,115,116],[66,124,18,19,141,125,77,83,21,86,87,126,88,142,147,80],[92,89,82,109,95]]
def s22_d_2 : List (List Nat) := [[w19,w103,w48],[w2,w104,w48],[w2,w105,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 3 = s22_d_2.length := rfl
def s22_d_3_0 : List (List Nat) := [[w19,w106,w5,w33],[w19,w103,w5,w33],[w19,w4,w107,w48],[w108,w106,w5,w33],[w2,w106,w33,w48],[w49,w2,w106,w33],[w2,w109,w5,w33],[w19,w110,w5,w33],[w21,w111,w4,w48],[w21,w112,w5,w33],[w2,w104,w5,w33],[w2,w4,w113,w48],[w19,w114,w3,w48],[w115,w116,w5,w33],[w117,w116,w5,w33],[w2,w116,w33,w48],[w49,w2,w116,w33],[w2,w118,w3,w48],[w2,w4,w119,w48],[w120,w4,w3,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_0 : LevelN true s22_T 3 s22_d_3_0 := levelStep_fast (nl := 3) (nx := s22_x_2) (decHints s22_P 8 [12418018882952]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_d_3_1 : List (List Nat) := [[w2,w121,w3,w48],[w122,w123,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_1 : LevelN true s22_T 3 s22_d_3_1 := levelStep_fast (nl := 3) (nx := s22_x_2) (decHints s22_P 0 []) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_d_3 : List (List Nat) := (s22_d_3_0 ++ s22_d_3_1)
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := (LevelN_append s22_l_3_0 s22_l_3_1)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 22 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w19,w4,w5,w100,w33],[w19,w4,w5,w33,w107],[w2,w106,w5,w100,w33],[w2,w106,w5,w33],[w2,w4,w5,w107,w48],[w49,w2,w4,w100,w33],[w2,w4,w5,w33,w124],[w125,w2,w4,w5,w33],[w19,w4,w126,w5,w33],[w21,w111,w4,w5,w33],[w21,w127,w4,w5,w33],[w21,w19,w4,w33,w48],[w49,w21,w19,w4,w33],[w2,w4,w5,w113,w33],[w21,w2,w4,w47,w48],[w21,w40,w4,w5,w33],[w128,w2,w4,w5,w33],[w21,w129,w4,w5,w33],[w21,w2,w130,w5,w33],[w19,w131,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 22) (nx := s22_x_3) (decHints s22_P 37 [14232970592009264001,6597858165278873943,723678619288796081,2796994481]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w111,w2,w4,w3,w48],[w2,w132,w3,w5,w33],[w112,w2,w3,w5,w33],[w19,w114,w3,w5,w33],[w97,w19,w4,w3,w48],[w108,w131,w3,w5,w33],[w2,w131,w3,w33,w48],[w49,w2,w131,w3,w33],[w2,w133,w3,w5,w33],[w2,w4,w3,w134,w48],[w115,w4,w5,w135,w33],[w2,w116,w5,w135,w33],[w2,w116,w5,w33],[w2,w4,w5,w136,w48],[w49,w2,w4,w135,w33],[w137,w2,w4,w47,w48],[w137,w54,w4,w5,w33],[w137,w2,w67,w5,w33],[w137,w129,w4,w5,w33],[w137,w2,w130,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 22) (nx := s22_x_3) (decHints s22_P 16 [2025503607758500042,12504937620282571]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w2,w118,w3,w5,w33],[w89,w2,w4,w3,w48],[w138,w2,w4,w47,w48],[w139,w2,w4,w3,w5],[w140,w2,w4,w47,w48],[w139,w2,w4,w3,w47],[w139,w2,w4,w3,w48],[w129,w4,w3,w33,w48],[w2,w130,w3,w33,w48],[w141,w67,w3,w5,w33],[w129,w130,w3,w5,w33],[w129,w4,w142,w5,w33],[w143,w54,w4,w5,w33],[w49,w129,w4,w3,w33],[w2,w130,w142,w5,w33],[w122,w130,w3,w5,w33],[w144,w130,w3,w5,w33],[w2,w123,w130,w5,w33],[w49,w2,w130,w3,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 22) (nx := s22_x_3) (decHints s22_P 7 [62166647243062460]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ (s22_d_4_1 ++ s22_d_4_2))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 (LevelN_append s22_l_4_1 s22_l_4_2))
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 59 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w2,w4,w5,w100,w33],[w21,w19,w4,w5,w33],[w21,w2,w4,w47,w5,w33],[w21,w2,w4,w5,w33,w48],[w49,w21,w2,w4,w5,w33],[w97,w38,w4,w3,w5,w33],[w111,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w80,w33],[w145,w2,w4,w3,w5,w33],[w127,w2,w4,w3,w5,w33],[w97,w19,w4,w3,w5,w33],[w19,w2,w4,w3,w33,w48],[w49,w19,w2,w4,w3,w33],[w97,w2,w114,w3,w5,w33],[w2,w131,w3,w5,w33],[w2,w4,w3,w5,w146,w33],[w147,w2,w4,w3,w5,w33],[w2,w4,w3,w134,w5,w33],[w97,w2,w4,w3,w5,w48],[w97,w50,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 59) (nx := s22_x_4) (decHints s22_P 131 [10399076526598391817,13500539341690833817,15695127201752679439,865192191064064009,14852707794263005632,13190874048204938250,2394802438936672181,2418701191110325227,17035777000972861360,11597102205177493424,14651840516561818965,2431154425478569141,4827508040007663649,0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w2,w4,w5,w135,w33],[w137,w2,w4,w47,w5,w33],[w137,w2,w4,w5,w33,w48],[w137,w49,w2,w4,w5,w33],[w137,w50,w2,w4,w5,w33],[w89,w2,w4,w3,w5,w33],[w138,w2,w4,w47,w5,w33],[w49,w2,w4,w3,w47,w33],[w2,w4,w3,w47,w5,w48],[w2,w4,w3,w47,w48],[w40,w2,w4,w3,w5,w33],[w140,w2,w4,w5,w33,w48],[w49,w2,w4,w3,w5,w48],[w49,w141,w4,w3,w5,w33],[w49,w54,w4,w3,w5,w33],[w129,w2,w4,w3,w5,w33],[w129,w4,w3,w5,w33],[w49,w2,w67,w3,w5,w33],[w2,w130,w3,w5,w33],[w49,w2,w4,w148,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 59) (nx := s22_x_4) (decHints s22_P 121 [16311014343523897122,2435815169844628689,10046727227674074127,2292928211112349936,3166301219986288655,945241338437963051,2382669318357831695,2247841705273314732,17311927089714901684,12831634337773789058,1122225004228967361,12897481519231250866,9366694709500705839,17509082611334640671,4585226072735292701,103601872705]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w49,w50,w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 59) (nx := s22_x_4) (decHints s22_P 3 [13944225551]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 (LevelN_append s22_l_5_1 s22_l_5_2))
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 41 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w21,w2,w4,w5,w33],[w19,w2,w4,w3,w5,w33],[w97,w2,w4,w3,w5,w33],[w137,w2,w4,w5,w33],[w2,w4,w3,w47,w5,w33],[w2,w4,w3,w5,w33,w48],[w49,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 41) (nx := s22_x_5) (decHints s22_P 260 [1140220496142270737,16141168109643761182,1220792002322062945,293033056081752304,220469650502955010,22430041753275182,3687653172466594820,2324157576846168515,18086459196093680330,9064690793679160752,2382723214911610370,6782491683520119298,13310044340157620188,14081783431022185392,4578773568636785206,13681304521245837493,13453333439986859181,198352983325369334,3107269944735642855,14973021602475807697,2280450600453657077,4268129273988775938,1232212252861846323,12948894961722204909,4268175750927465913,16210078796151865243,2319]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 7 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 7) (nx := s22_x_6) (decHints s22_P 26 [12727185761358451683,1923848459498808064,482040795]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 17852541331059046336
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [64,512,1024,8192,32768]
def s23_QM : List Nat := [4,16,2048]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 18167798115411754016
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[5,10,12],[1,3,4,7,8])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [32,1024,4096]
def s24_QM : List Nat := [2,8,16,128,256]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 31 3 5 32 1057 32767 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 18442324041259830272
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,4,3],false),(14757395258967641292,4,[0,2,4,3],false),(12297829382473034410,4,[1,2,3,4],false)]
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
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[11,14,21,22,24,25,31],[3,6,9,12,15,17,18])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2048,16384,2097152,4194304,16777216,33554432,2147483648]
def s25_QM : List Nat := [8,64,512,4096,32768,131072,262144]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 127 7 7 128 4432676798593 562949953421311 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4]]
def s25_d_4 : List (List Nat) := [[w2,w18,w3,w5,w33],[w149,w2,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 2 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 2) (nx := s25_x_4) (decHints s25_P 12 [71549895843856]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 8488282544965185536
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (11574427654092267680,4,[1,4,3],false) := mkSlice (w := 5) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (12297641735351828480,4,[3,2,1],false) := mkSlice (w := 17) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(17361376567555522560,4,[0,1,3],false),(11574427654092267680,4,[1,4,3],false),(6148914691236517205,4,[1,2,3,4],false),(1085086035472220160,3,[0,3,1],false),(12297641735351828480,4,[3,2,1],false),(13889313184910721216,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,2)]),(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(0,0,1)]),(1,[(0,0,1)]),(4,[(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[12,13,14,18,19,22,23,24,26,28,29,30],[2,3,4,5,6,7,8,9,10,15,16,17,20,21,25,27,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4096,8192,16384,262144,524288,4194304,8388608,16777216,67108864,268435456,536870912,1073741824]
def s26_QM : List Nat := [4,8,16,32,64,128,256,512,1024,32768,65536,131072,1048576,2097152,33554432,134217728,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 11 11 131071 12 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[3,6,0,7,4,5,8,14,15,48,1,2,17,60,73,11],[12,13,16,20,24,34,39,50,54,62,18,21,22,23,25,29],[30,32,33,35,36,37,38,40,41,42,43,44,45,46,47,49],[51,52,53,55,59,61,64,65,66,67,68,71,113,19,26,27],[28,31,56,58,63,70,72,74,75,76,81,57,69,77,83,84],[85,87,88,93,94,97,105,106,107,108,111,9,10,78,79,80],[82,86,89,90,91,92,95,96,98,99,100,101,102,103,104,109],[110,112,114,115,116,117,118]]
def s26_d_3 : List (List Nat) := [[w13,w2,w5,w150],[w2,w4,w151,w5],[w152,w19,w4,w153],[w154,w4,w20,w33],[w19,w4,w20,w150],[w155,w4,w20,w5],[w156,w157,w3,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 7 = s26_d_3.length := rfl
def s26_d_4_0 : List (List Nat) := [[w11,w2,w4,w5,w33],[w13,w2,w5,w158,w33],[w156,w13,w2,w5,w33],[w156,w14,w2,w3,w33],[w7,w2,w3,w5,w150],[w2,w4,w159,w5,w33],[w2,w4,w20,w160,w33],[w2,w4,w161,w20,w33],[w162,w2,w4,w163,w5],[w2,w4,w163,w20,w5],[w152,w164,w2,w4,w5],[w152,w2,w4,w20,w5],[w165,w152,w4,w3,w5],[w166,w152,w4,w3,w5],[w19,w4,w20,w5,w167],[w164,w19,w4,w5,w33],[w152,w19,w4,w168,w5],[w152,w164,w19,w4,w5],[w152,w19,w4,w20,w5],[w98,w152,w19,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 7) (nx := s26_x_3) (decHints s26_P 8 [2827306680404811]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w169,w4,w3,w5,w33],[w19,w4,w170,w3,w5],[w154,w4,w3,w5,w33],[w19,w4,w20,w158,w33],[w19,w4,w171,w5,w33],[w19,w4,w3,w5,w150],[w172,w4,w3,w5,w33],[w19,w4,w173,w5,w33],[w95,w19,w4,w20,w33],[w174,w19,w4,w5,w33],[w19,w4,w3,w175,w33],[w176,w19,w4,w3,w33],[w177,w19,w4,w3,w5],[w19,w4,w20,w5,w178],[w177,w19,w4,w20,w5],[w19,w4,w20,w47,w33],[w50,w19,w4,w20,w33],[w19,w4,w20,w5,w33],[w19,w4,w142,w5,w33],[w179,w18,w4,w20,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 7) (nx := s26_x_3) (decHints s26_P 5 [8095863]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_2 : List (List Nat) := [[w179,w4,w171,w5,w33],[w179,w4,w3,w5,w150],[w179,w4,w173,w5,w33],[w156,w95,w179,w3,w33],[w156,w179,w4,w20,w33],[w177,w179,w4,w20,w5],[w157,w4,w3,w5,w33],[w156,w180,w3,w5,w33],[w181,w2,w3,w5,w33],[w2,w18,w3,w5,w150],[w182,w4,w20,w5,w33],[w183,w2,w4,w5,w33],[w2,w4,w20,w5,w150],[w184,w4,w173,w5,w33],[w64,w4,w185,w5,w33],[w64,w4,w173,w5,w33],[w64,w4,w20,w5,w33],[w98,w64,w4,w5,w33],[w2,w4,w186,w5,w33],[w2,w4,w187,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_2 : LevelN true s26_T 4 s26_d_4_2 := levelStep_fast (nl := 7) (nx := s26_x_3) (decHints s26_P 4 [8499639]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_3 : List (List Nat) := [[w2,w39,w4,w20,w47],[w2,w4,w188,w5,w178],[w50,w2,w4,w20,w47],[w129,w4,w20,w5,w33],[w50,w129,w4,w20,w33],[w129,w4,w142,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_3 : LevelN true s26_T 4 s26_d_4_3 := levelStep_fast (nl := 7) (nx := s26_x_3) (decHints s26_P 0 []) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := ((s26_d_4_0 ++ s26_d_4_1) ++ (s26_d_4_2 ++ s26_d_4_3))
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append (LevelN_append s26_l_4_0 s26_l_4_1) (LevelN_append s26_l_4_2 s26_l_4_3))
def s26_x_4 := toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4 : 66 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w13,w2,w4,w5,w33],[w2,w4,w3,w5,w189,w33],[w14,w2,w4,w3,w5,w33],[w7,w2,w3,w5,w158,w33],[w156,w7,w2,w3,w5,w33],[w7,w2,w4,w20,w5,w33],[w2,w4,w3,w5,w160,w33],[w2,w4,w161,w3,w5,w33],[w2,w4,w163,w3,w5],[w156,w28,w2,w3,w5,w33],[w28,w2,w4,w20,w5,w33],[w165,w2,w4,w3,w5,w33],[w152,w2,w4,w3,w5],[w19,w2,w4,w20,w5,w33],[w19,w4,w190,w3,w5,w33],[w165,w19,w4,w3,w5,w33],[w166,w19,w4,w3,w5,w33],[w19,w4,w3,w5,w167],[w152,w19,w4,w3,w5,w33],[w152,w19,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 93 [4996380605211260224,7712420646488113232,5742159915569665975,3436721748212396353,2023264208940176523,13911972302553095210,5833303983360245939,101481782657732]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w19,w17,w4,w3,w5,w33],[w9,w19,w4,w3,w5,w33],[w19,w18,w4,w3,w5,w33],[w19,w4,w3,w5,w158,w33],[w156,w19,w4,w3,w5,w33],[w95,w19,w4,w3,w5,w33],[w19,w39,w4,w3,w5,w33],[w87,w19,w4,w3,w5,w33],[w19,w4,w20,w3,w5,w33],[w19,w4,w20,w5,w33],[w25,w19,w4,w3,w5,w33],[w98,w19,w4,w5,w33],[w19,w4,w3,w47,w5,w33],[w50,w19,w4,w3,w5,w33],[w19,w4,w3,w5,w33],[w2,w131,w4,w3,w5,w33],[w2,w4,w191,w5,w33],[w66,w2,w4,w20,w5,w33],[w179,w18,w4,w3,w5,w33],[w179,w4,w3,w5,w158,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 66 [11243459360392824335,2219655319518972609,14991281070173847804,12684669864184566224,10669031729799550400,7855925697688109120,1]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w156,w179,w4,w3,w5,w33],[w95,w179,w4,w3,w5,w33],[w179,w4,w20,w5,w33],[w156,w2,w17,w3,w5,w33],[w180,w4,w3,w5,w33],[w2,w4,w3,w5,w192,w33],[w2,w4,w193,w3,w5,w33],[w2,w4,w170,w3,w5],[w156,w9,w2,w3,w5,w33],[w156,w2,w18,w3,w5,w33],[w156,w2,w4,w3,w5,w33],[w2,w194,w4,w3,w5,w33],[w195,w2,w4,w3,w5,w33],[w2,w18,w3,w5,w158,w33],[w2,w18,w39,w3,w5,w33],[w87,w2,w18,w3,w5,w33],[w2,w18,w4,w20,w5,w33],[w98,w2,w18,w4,w5,w33],[w182,w4,w3,w5,w33],[w2,w4,w20,w5,w158,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 69 [13330669984661622908,17600074383473248476,361501853399184129,17304327315924516868,14632962463843483776,2958841912057113856]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_3 : List (List Nat) := [[w2,w4,w171,w5,w33],[w2,w4,w3,w5,w150,w33],[w2,w4,w3,w5,w150],[w156,w184,w4,w3,w5,w33],[w156,w64,w4,w3,w5,w33],[w64,w4,w3,w5,w33],[w2,w18,w4,w3,w5,w33],[w156,w2,w4,w185,w5,w33],[w156,w2,w4,w173,w5,w33],[w2,w4,w173,w5,w33],[w196,w2,w4,w3,w5,w33],[w2,w4,w3,w5,w79,w33],[w156,w95,w2,w3,w5,w33],[w156,w2,w4,w20,w5,w33],[w156,w98,w2,w4,w5,w33],[w2,w4,w197,w3,w5,w33],[w95,w2,w39,w3,w5,w33],[w95,w2,w4,w20,w5,w33],[w174,w2,w39,w4,w5,w33],[w174,w2,w4,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 61 [3112952285165018508,62431420475478259,13897472231476161860,989055806430250971,5817332391483069421,81550188831]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_4 : List (List Nat) := [[w2,w4,w3,w5,w175,w33],[w176,w2,w4,w3,w5,w33],[w2,w39,w4,w20,w5,w33],[w2,w39,w4,w3,w47,w5],[w2,w4,w3,w5,w85,w33],[w2,w198,w4,w3,w5,w33],[w87,w2,w4,w20,w5,w33],[w199,w2,w4,w3,w5,w33],[w177,w2,w4,w3,w5],[w200,w2,w4,w20,w5,w33],[w2,w4,w20,w188,w5,w33],[w199,w2,w4,w20,w5,w33],[w2,w4,w20,w5,w178],[w177,w2,w4,w20,w5],[w2,w4,w20,w47,w5,w33],[w2,w4,w20,w47,w33],[w50,w2,w4,w20,w5,w33],[w50,w2,w4,w20,w33],[w201,w4,w3,w5,w33],[w2,w202,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 78 [6489665095093781724,14205766166962450447,17448648536705344943,8138520464522618288,13051433923231755554,15057287704083492899,87983111944994]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_5 : List (List Nat) := [[w2,w4,w20,w5,w33],[w203,w2,w4,w3,w5,w33],[w50,w2,w4,w3,w47,w5],[w50,w129,w4,w3,w5,w33],[w129,w4,w3,w5,w33],[w2,w130,w4,w3,w5,w33],[w50,w2,w4,w142,w5,w33],[w2,w4,w142,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_5 : LevelN true s26_T 5 s26_d_5_5 := levelStep_fast (nl := 66) (nx := s26_x_4) (decHints s26_P 30 [1083964190337662985,1108092282034245886,352193925646]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := ((s26_d_5_0 ++ (s26_d_5_1 ++ s26_d_5_2)) ++ (s26_d_5_3 ++ (s26_d_5_4 ++ s26_d_5_5)))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append s26_l_5_0 (LevelN_append s26_l_5_1 s26_l_5_2)) (LevelN_append s26_l_5_3 (LevelN_append s26_l_5_4 s26_l_5_5)))
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 108 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w7,w2,w4,w3,w5,w33],[w28,w2,w4,w3,w5,w33],[w19,w2,w4,w3,w5,w33],[w19,w4,w3,w5,w33],[w66,w2,w4,w3,w5,w33],[w179,w4,w3,w5,w33],[w2,w17,w4,w3,w5,w33],[w9,w2,w4,w3,w5,w33],[w2,w18,w4,w3,w5,w33],[w2,w4,w3,w5,w158,w33],[w156,w2,w4,w3,w5,w33],[w95,w2,w4,w3,w5,w33],[w2,w39,w4,w3,w5,w33],[w87,w2,w4,w3,w5,w33],[w2,w4,w20,w3,w5,w33],[w2,w4,w20,w5,w33],[w25,w2,w4,w3,w5,w33],[w98,w2,w4,w5,w33],[w2,w4,w3,w47,w5,w33],[w50,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 108) (nx := s26_x_5) (decHints s26_P 603 [16243153121696833028,12761072759249846273,4819409335879599111,13914067878522659057,4819201253570774016,1157425400054301377,1080937643409410480,1106843261757292548,1930294688297172998,53692296915041217,15290878538066033665,18543264626126338,6758580731952947344,16149369367711310189,1234922326697468145,233629877934424066,2450507338705207437,13629548301267217,8936272096181525808,1291182136957414221,16059234645803088143,3476798648992052095,17524527535797121840,4301205078065295360,5552656917366772017,17293861005334593039,5976592330642355506,17524273461941815480,230598393225027377,7898296634048639792,87573035069076275,3386709268620906753,11745123477218668327,9363846836953883155,9307366223901202,1999898659717328690,6774154846266449186,23925733041852603,22533593784980000,17316353794432311328,145941515758842098,4754129868587729909,2666142108242540319,2504558979228967487,3838175546200685855,13983993567279141875,16209011274921542925,6783355572119801542,2249054602424746241,1309456440787862041,17293841333577912561,2491602471034810739,1229220687863083008,2387719229725020429,1118479]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 20 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 20) (nx := s26_x_6) (decHints s26_P 41 [8865344023393841227,14461638924153061633,17307601415569588672,6634167293310988352]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 17726438617317963264
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[9,10,12,15],[1,2,4,8,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [512,1024,4096,32768]
def s27_QM : List Nat := [2,4,16,256,2048]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 4 5 32 33825 1048575 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w2,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2016]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 6908504237808807936
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,20,21),(1,21,23),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (11574427654092267680,4,[4,1,3],false) := mkSlice (w := 5) s28_B s16_B s16_L (by decide +kernel)
def s28_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(13889313184910721216,4,[0,3,4],false),(11574427654092267680,4,[4,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(0,0,2)]),(2,[]),(1,[]),(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[12,15,17,20,22,23,24,27,30],[4,6,8,21,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4096,32768,131072,1048576,4194304,8388608,16777216,134217728,1073741824]
def s28_QM : List Nat := [16,64,256,2097152,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 5 5 31 9 5 32 1134979744801 35184372088831 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,2,4,0,1,5]]
def s28_d_5 : List (List Nat) := [[w38,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 10 [1186270011715]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 1) (nx := s28_x_5) (decHints s28_P 20 [9079786062270160928,129585127426]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 9006350914360769536
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,28,29),(1,8,10),(2,8,12),(3,2,10),(4,2,18),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (11574427654092267680,5,[1,3,4,5],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,3,4,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829379609722880,7,[3,4,1,2],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294901760,4,[0,3,2,1],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (23925738098196565,4,[1,5,2,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (2863311530,6,[2,3,4,1],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395255531667456,6,[0,2,3,4],false) := mkSlice (w := 34) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641477096079360,5,[3,4,0,1],true) := mkSlice (w := 36) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462598732840960,5,[0,3,1,2],false) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297641735351828480,5,[3,5,2,1],false) := mkSlice (w := 17) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12273903644374837845,9,[0,4,5,1,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,5,3,4],false) := mkSlice (w := 6) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,3,4,1,2],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (93823560602965,4,[1,5,2,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4278255360,4,[0,4,2,1],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294967295,7,[0,2,3,4,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966855136706560,5,[0,4,1,2],false) := mkSlice (w := 40) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,5,2,1],false) := mkSlice (w := 9) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (858993459,5,[0,3,4,2],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,5,3,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374686483949813760,5,[0,5,2,1],false) := mkSlice (w := 24) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214294589695,6,[0,5,1,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297735558912431445,9,[0,3,5,1,2],false) := mkEqSlice (src := 0) (dst := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18374687579166474495,8,[0,1,5,2,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (281470681808895,6,[0,5,1,2,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (47851476196393130,4,[5,1,2,4],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (281470681743360,4,[0,1,3,2],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,4,5,2],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,2,3],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (71777214277877760,4,[0,1,4,2],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (17298308644996116495,7,[0,5,4,1,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361393124654452495,7,[0,5,3,1,2],false) := mkEqSlice (src := 2) (dst := 4) stop_B s28_B s28_L (by decide +kernel)
def stop_Z : List SliceD := [(11574427654092267680,5,[1,3,4,5],false),(3472328296227680304,5,[0,3,4,5],false),(12297829379609722880,7,[3,4,1,2],false),(4294901760,4,[0,3,2,1],false),(23925738098196565,4,[1,5,2,4],false),(2863311530,6,[2,3,4,1],false),(14757395255531667456,6,[0,2,3,4],false),(17361641477096079360,5,[3,4,0,1],true),(18446462598732840960,5,[0,3,1,2],false),(12297641735351828480,5,[3,5,2,1],false),(12273903644374837845,9,[0,4,5,1,2],false),(13889313184910721216,6,[0,5,3,4],false),(12297829382473034410,8,[5,3,4,1,2],false),(93823560602965,4,[1,5,2,3],false),(4278255360,4,[0,4,2,1],false),(4294967295,7,[0,2,3,4,1],false),(18374966855136706560,5,[0,4,1,2],false),(12249977906276641280,5,[4,5,2,1],false),(9838263505978427528,4,[2,3,4],false),(858993459,5,[0,3,4,2],false),(14757395258967641292,8,[0,2,5,3,4],false),(18374686483949813760,5,[0,5,2,1],false),(71777214294589695,6,[0,5,1,2,4],false),(12297735558912431445,9,[0,3,5,1,2],false),(18374687579166474495,8,[0,1,5,2,3],false),(281470681808895,6,[0,5,1,2,3],false),(47851476196393130,4,[5,1,2,4],false),(281470681743360,4,[0,1,3,2],false),(3435973836,5,[0,2,3,4],false),(2459565876494606882,5,[3,4,5,2],false),(187647121205930,4,[5,1,2,3],false),(71777214277877760,4,[0,1,4,2],false),(17298308644996116495,7,[0,5,4,1,2],false),(17361393124654452495,7,[0,5,3,1,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,2),(3,4,1)]),(2,[(0,0,1),(1,0,1)]),(3,[(0,0,1)]),(4,[]),(5,[(0,0,2)]),(0,[(3,0,3)]),(6,[(2,2,3),(3,4,0)]),(2,[(2,2,3)]),(7,[(0,0,2)]),(7,[(3,0,2)]),(8,[(0,0,1),(0,4,3)]),(9,[(0,0,2)]),(7,[]),(10,[(0,0,4)]),(11,[(0,0,2)]),(12,[(0,1,4),(3,3,4)]),(1,[(0,0,1)]),(13,[]),(1,[(3,0,1)]),(1,[]),(11,[]),(2,[(0,0,1),(3,4,3)]),(5,[(0,1,2)]),(2,[(3,2,3)]),(2,[(2,0,1),(3,0,3)]),(5,[(2,1,2)]),(2,[(1,0,1),(3,0,3)]),(14,[]),(11,[(0,2,3),(1,2,3)]),(8,[(0,0,3)]),(12,[]),(10,[]),(15,[(0,0,1)]),(2,[]),(11,[(3,0,1),(0,0,2)]),(6,[(0,0,1)]),(11,[(3,0,1),(2,4,2)]),(16,[(0,0,3)]),(11,[(3,0,1)]),(11,[(3,0,1),(0,0,3)]),(11,[(3,0,1),(1,4,3)]),(2,[(0,2,3)]),(5,[(2,0,2)]),(15,[(0,0,1),(0,5,2)]),(2,[(3,0,3)]),(15,[(0,0,1),(3,5,2)]),(11,[(1,1,2),(2,4,0)]),(2,[(0,0,3)]),(9,[(2,1,3)]),(2,[(0,0,1)]),(15,[(3,1,4),(0,0,2)]),(17,[(2,1,3)]),(18,[]),(19,[(0,0,3)]),(3,[]),(5,[(3,0,2),(3,4,1)]),(20,[]),(17,[]),(7,[(0,2,3)]),(16,[(3,1,3)]),(11,[(2,2,3),(3,4,0)]),(21,[(0,0,2)]),(11,[(3,2,3),(3,4,0)]),(22,[(0,1,3)]),(17,[(0,1,2)]),(9,[(3,0,2)]),(7,[(0,1,2)]),(9,[(0,1,2)]),(23,[(0,2,4),(0,0,4)]),(21,[(0,1,2)]),(24,[(0,0,3),(0,2,3)]),(7,[(3,1,2)]),(2,[(0,0,1),(0,4,3)]),(24,[(3,2,3),(0,0,3)]),(23,[(0,0,4)]),(23,[(3,2,4),(0,0,4)]),(10,[(0,2,4),(0,0,4)]),(10,[(3,2,4),(0,0,4)]),(2,[(2,1,3)]),(2,[(0,1,2),(3,4,3)]),(2,[(0,1,2)]),(24,[(0,0,3),(3,3,4)]),(11,[(2,2,3),(3,4,1)]),(2,[(3,0,1),(0,1,3)]),(2,[(2,0,1),(0,4,3)]),(21,[(3,0,2)]),(22,[(3,0,3)]),(9,[]),(24,[(3,0,3),(0,2,3)]),(11,[(1,2,3)]),(16,[(3,0,3)]),(17,[(0,0,2)]),(5,[(0,1,2),(1,1,2)]),(25,[(3,1,3)]),(2,[(0,1,3),(1,0,1)]),(24,[(2,1,3),(3,5,0)]),(24,[(2,1,3),(3,5,2)]),(26,[]),(22,[(3,1,3)]),(11,[(2,1,2),(2,4,3)]),(27,[]),(20,[(2,2,4),(0,0,1)]),(2,[(0,1,2),(1,4,3)]),(6,[(1,2,3)]),(16,[]),(8,[]),(16,[(0,1,3)]),(24,[(0,2,3),(3,3,4)]),(24,[(0,3,4),(0,2,3)]),(2,[(0,0,3),(3,4,1)]),(25,[(0,1,3)]),(11,[(3,2,3)]),(11,[(2,2,3)]),(22,[(2,1,4)]),(25,[(2,1,4)]),(11,[(3,2,3),(3,4,1)]),(2,[(1,0,1),(0,4,3)]),(21,[(3,1,2)]),(21,[(2,1,3)]),(21,[]),(28,[]),(11,[(2,2,3),(1,4,0)]),(17,[(3,1,2)]),(25,[(3,0,3)]),(15,[(3,1,3),(3,5,0)]),(5,[]),(20,[(0,0,1)]),(15,[(0,2,3)]),(23,[(0,0,3),(3,5,4)]),(19,[]),(2,[(2,0,2)]),(23,[(1,0,1),(0,0,4)]),(11,[(3,0,2)]),(25,[]),(12,[(2,1,3),(0,0,4)]),(20,[(3,0,2),(0,0,3)]),(15,[(0,1,2)]),(2,[(3,1,3)]),(23,[(0,0,3),(3,5,2)]),(20,[(3,0,2),(0,3,4)]),(2,[(1,0,1)]),(20,[(3,0,2),(1,3,4)]),(2,[(2,0,1)]),(20,[(2,3,4),(3,0,2)]),(11,[(0,0,3)]),(1,[(0,0,2)]),(20,[(0,0,3),(0,5,4)]),(20,[(0,0,4),(3,5,3)]),(20,[(0,0,3),(1,3,4)]),(20,[(2,3,4),(0,0,3)]),(23,[(2,3,4),(0,0,3)]),(12,[(0,1,4),(1,5,3)]),(2,[(0,0,3),(1,0,1)]),(2,[(3,1,3),(3,0,1)]),(23,[(0,0,3),(0,2,4)]),(20,[(0,3,4),(1,3,4)]),(2,[(1,0,1),(2,4,2)]),(20,[(2,3,4),(1,5,0)]),(2,[(2,0,1),(1,4,2)]),(2,[(3,0,1),(3,4,3)]),(20,[(3,3,4),(3,5,1)]),(11,[(0,2,3)]),(22,[]),(23,[(0,0,4),(3,5,3)]),(23,[]),(12,[(3,1,2),(3,5,4)]),(12,[(0,1,4),(1,1,2)]),(11,[(3,0,3),(3,4,2)]),(2,[(2,1,3),(3,4,0)]),(23,[(2,0,4),(3,5,1)]),(2,[(2,0,3)]),(5,[(3,0,1)]),(29,[]),(12,[(3,2,4),(3,1,2)]),(12,[(0,3,4),(3,5,0)]),(24,[(0,0,3)]),(12,[(0,2,4),(3,5,1)]),(23,[(0,1,4),(3,5,0)]),(11,[(3,0,3)]),(12,[(2,1,2),(0,1,4)]),(11,[(3,0,3),(1,4,2)]),(11,[(3,0,2),(1,4,3)]),(10,[(2,1,4),(3,5,0)]),(11,[(3,0,3),(3,4,1)]),(2,[(0,1,3)]),(23,[(0,2,3),(0,0,4)]),(12,[(3,1,2),(3,5,0)]),(12,[(0,0,2),(3,5,4)]),(11,[(0,1,3)]),(23,[(2,0,4),(3,5,2)]),(2,[(3,0,2),(3,4,3)]),(12,[(2,1,2)]),(5,[(1,1,2)]),(17,[(3,0,2)]),(24,[(0,1,3)]),(23,[(2,3,4),(3,5,0)]),(23,[(2,3,4),(3,5,2)]),(23,[(2,3,4),(0,2,3)]),(24,[(2,1,3)]),(30,[]),(2,[(0,0,2),(3,4,1)]),(31,[]),(2,[(0,1,2),(3,4,0)]),(20,[(2,2,3),(3,5,1)]),(20,[(2,2,4),(0,1,3)]),(2,[(2,0,1),(0,0,3)]),(2,[(0,0,2),(1,4,3)]),(2,[(0,0,2)]),(2,[(3,1,2),(3,4,0)]),(23,[(0,0,1),(0,5,4)]),(19,[(0,2,3)]),(6,[(0,2,3),(1,2,3)]),(24,[(0,1,2)]),(10,[(0,2,3),(0,0,4)]),(6,[(3,2,3),(3,4,1)]),(11,[(2,0,3)]),(10,[(2,0,1),(0,0,4)]),(2,[(0,1,3),(3,4,2)]),(24,[(3,3,4)]),(24,[(0,3,4)]),(5,[(0,0,1)]),(19,[(0,1,3)]),(2,[(0,1,3),(3,4,0)]),(2,[(3,1,3),(3,4,0)]),(24,[(0,2,3)]),(23,[(2,0,1),(0,2,4)]),(15,[(3,1,2),(3,5,0)]),(15,[(3,1,2),(3,5,3)]),(15,[(3,1,2)]),(23,[(0,2,4),(3,5,3)]),(10,[(0,2,4),(2,0,4)]),(5,[(1,1,2),(0,4,0)]),(11,[(2,2,3),(1,4,1)]),(23,[(2,2,4),(3,5,0)]),(24,[(2,2,3)]),(2,[(2,0,1),(3,4,3)]),(11,[(3,2,3),(1,4,0)]),(24,[(3,1,3)]),(20,[(2,3,4),(3,5,1)]),(12,[(0,3,4)]),(12,[(0,1,3)]),(10,[(0,0,3)]),(12,[(2,1,3)]),(20,[(3,0,2)]),(20,[(0,0,3)]),(12,[(3,2,4)]),(23,[(0,0,3)]),(10,[(0,2,4)]),(23,[(0,2,4)]),(20,[(0,3,4)]),(12,[(1,1,2)]),(20,[(1,3,4)]),(20,[(2,3,4)]),(23,[(1,0,1)]),(10,[(2,0,4)]),(23,[(0,0,4),(3,5,1)]),(12,[(3,2,3)]),(10,[(1,0,1),(0,0,4)]),(11,[(1,0,2)]),(20,[(0,2,3),(0,0,1)]),(23,[(2,0,4)]),(2,[(3,1,2)]),(10,[(0,0,1),(3,5,4)]),(10,[(0,3,4),(1,0,1)]),(23,[(0,3,4)]),(23,[(0,0,1),(0,3,4)]),(10,[(2,3,4),(1,0,1)]),(23,[(2,3,4)]),(23,[(2,3,4),(0,0,1)]),(23,[(0,0,1)]),(2,[(1,1,3)]),(23,[(0,0,1),(0,2,4)]),(23,[(0,0,1),(1,0,1)]),(23,[(0,3,4),(1,0,1)]),(10,[(2,0,1),(0,3,4)]),(10,[(2,3,4),(3,5,0)]),(23,[(2,3,4),(1,0,1)]),(10,[(2,0,1),(2,3,4)]),(10,[(0,1,3),(3,5,4)]),(10,[(0,1,3),(3,5,0)]),(2,[(3,1,3),(0,1,2)]),(19,[(3,2,3)]),(2,[(0,0,2),(0,1,3)]),(2,[(3,1,3),(0,0,2)]),(10,[(0,0,3),(0,2,4)]),(23,[(0,1,3),(0,2,4)]),(20,[(3,3,4)]),(6,[(0,1,2)]),(2,[(3,1,2),(0,1,3)]),(6,[(2,1,3)]),(6,[(0,2,3)]),(23,[(0,2,3)]),(6,[(2,2,3)]),(24,[]),(10,[(0,1,4),(3,5,0)]),(32,[]),(23,[(0,1,4),(0,2,4)]),(23,[(0,1,4),(1,0,1)]),(8,[(0,1,3)]),(23,[(0,1,2)]),(23,[(2,0,1)]),(2,[(2,0,3),(1,4,1)]),(20,[(2,2,4),(3,1,4)]),(20,[(2,2,4),(3,1,3)]),(11,[(3,1,2)]),(10,[(0,2,4),(1,0,1)]),(23,[(0,2,4),(1,0,1)]),(10,[(2,0,1),(0,2,4)]),(23,[(3,2,4)]),(23,[(2,2,4)]),(20,[(0,3,4),(3,5,0)]),(10,[(0,3,4)]),(10,[(2,3,4)]),(23,[(0,1,3)]),(6,[]),(23,[(0,1,4)]),(2,[(1,0,3)]),(33,[]),(23,[(2,1,4)]),(10,[(1,0,1)]),(10,[(2,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[3]],[10,11,12,13,14,15,18,19,20,21,22,23,26,27,28,30,36,37,38,42,43,44,45,46,47,50,52,53,54,55,59,60,61,62],[2,3,4,5,6,7,9,16,17,24,25,29,31,33,34,35,39,40,48,57,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,67108864,134217728,268435456,1073741824,68719476736,137438953472,274877906944,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,1125899906842624,4503599627370496,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [4,8,16,32,64,128,512,65536,131072,16777216,33554432,536870912,2147483648,8589934592,17179869184,34359738368,549755813888,1099511627776,281474976710656,144115188075855872,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 322 322 2097151 34 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,2251800887427584,8589938688]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[21,4,0,34,20,30,13,33,90,18,68,38,58,31,113,57],[62,162,127,88,50,48,29,120,65,2,28,22,112,14,163,25],[126,54,27,176,15,130,75,64,134,106,36,32,143,12,55,138],[141,173,43,81,84,8,70,73,26,165,251,11,105,121,137,71],[74,99,192,77,208,17,6,185,225,45,160,246,83,66,87,69],[111,56,116,171,294,202,107,117,166,86,24,262,44,199,167,5],[102,257,63,110,195,80,153,9,154,60,223,61,145,174,322,241],[323,206,94,342,372,240,324,325,406,180,3,332,334,53,362,370],[378,177,187,346,326,328,337,357,341,379,380,383,384,386,526,397],[78,109,124,128,156,649,352,330,331,335,338,46,348,349,377,389],[82,132,133,525,189,193,200,220,224,699,252,329,339,23,355,361],[363,368,371,76,93,101,433,445,210,344,42,353,358,359,360,367],[513,375,376,385,405,415,419,420,430,431,432,442,444,446,456,188],[222,701,333,336,340,343,345,347,350,351,364,366,508,374,520,392],[394,539,79,402,399,403,404,411,412,414,435,118,119,369,381,169],[509,515,555,569,571,598,645,672,696,249,469,485,354,521,72,388],[390,532,393,396,407,409,410,85,413,417,418]]
def stop_d_3 : List (List Nat) := [[w204,w111,w3,w205],[w206,w10,w4,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w208,w111,w4,w3,w48],[w209,w4,w3,w5,w33],[w210,w204,w4,w3,w48],[w204,w111,w3,w1,w48],[w29,w204,w111,w3,w48],[w211,w4,w3,w5,w33],[w29,w212,w3,w5,w33],[w204,w164,w1,w5,w33],[w204,w19,w3,w205,w33],[w204,w2,w3,w205,w47],[w213,w7,w3,w48,w214],[w7,w111,w3,w205,w214],[w215,w4,w216,w217,w48],[w210,w10,w4,w217,w48],[w218,w210,w10,w4,w48],[w10,w4,w219,w217,w48],[w218,w10,w4,w219,w48],[w220,w206,w4,w3,w214],[w221,w206,w4,w3,w214],[w206,w10,w4,w217,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 2 [123711]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w218,w206,w10,w4,w3],[w206,w10,w4,w3,w222],[w206,w223,w10,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 1 [1343]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 23 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w13,w224,w4,w33,w214],[w13,w111,w4,w3,w48,w214],[w13,w164,w4,w5,w33,w214],[w208,w2,w4,w3,w5,w225],[w226,w208,w2,w4,w3,w33],[w227,w208,w4,w3,w5,w33],[w208,w111,w4,w3,w5,w33],[w127,w208,w4,w3,w5,w33],[w208,w19,w4,w3,w33,w48],[w49,w208,w19,w4,w3,w33],[w208,w2,w4,w3,w47,w48],[w208,w40,w4,w3,w5,w33],[w228,w2,w4,w3,w5,w33],[w229,w2,w4,w3,w5,w33],[w208,w129,w4,w3,w5,w33],[w204,w224,w4,w3,w33],[w49,w166,w204,w4,w3,w33],[w210,w204,w4,w3,w5,w33],[w204,w111,w3,w1,w5,w33],[w29,w204,w111,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 19 [4605792695980449570,4589441039348281119,18104222772396798195,610243]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w204,w111,w4,w3,w48],[w212,w4,w3,w5,w33],[w204,w164,w4,w3,w5,w33],[w127,w204,w3,w1,w5,w33],[w29,w127,w204,w3,w5,w33],[w137,w152,w204,w4,w3,w5],[w29,w204,w19,w3,w33,w48],[w49,w29,w204,w19,w3,w33],[w204,w19,w3,w1,w33,w48],[w49,w204,w19,w3,w1,w33],[w29,w204,w2,w3,w47,w48],[w204,w2,w3,w230,w5,w33],[w29,w204,w40,w3,w5,w33],[w29,w231,w2,w3,w5,w33],[w29,w204,w129,w3,w5,w33],[w138,w204,w2,w4,w3,w48],[w204,w2,w3,w1,w47,w48],[w231,w2,w3,w1,w5,w33],[w204,w2,w142,w1,w5,w33],[w210,w7,w4,w3,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 35 [17416529389599792959,16137522538346201075,1271412577947416385,1132082464467449151,6900634865313359099,4599859942366621948,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w29,w7,w111,w3,w48,w214],[w7,w111,w4,w217,w3,w48],[w7,w111,w3,w1,w48,w214],[w7,w164,w1,w5,w33,w214],[w7,w19,w4,w3,w232,w33],[w2,w4,w3,w233,w47,w48],[w2,w4,w234,w233,w5,w33],[w129,w4,w3,w233,w5,w33],[w220,w111,w4,w3,w48,w214],[w215,w4,w216,w217,w5,w33],[w97,w215,w4,w217,w3,w48],[w215,w4,w216,w3,w48,w214],[w49,w166,w10,w4,w217,w33],[w210,w10,w4,w217,w5,w33],[w210,w10,w4,w3,w48,w214],[w210,w10,w4,w48,w214],[w10,w111,w4,w217,w3,w48],[w10,w4,w219,w217,w5,w33],[w89,w10,w4,w217,w3,w48],[w10,w4,w191,w217,w33,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 18 [11458560703543726059,18171758504807696375,5743495111094722533,50427]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w49,w10,w4,w191,w217,w33],[w10,w4,w219,w3,w48,w214],[w10,w4,w219,w48,w214],[w235,w224,w4,w3,w33],[w220,w236,w4,w3,w48,w214],[w49,w220,w237,w4,w3,w214],[w221,w236,w4,w3,w48,w214],[w236,w10,w4,w217,w3,w48],[w218,w236,w10,w4,w3,w48],[w206,w10,w4,w3,w48,w214],[w206,w10,w4,w3,w214],[w49,w221,w237,w4,w3,w214],[w49,w237,w10,w4,w217,w3],[w238,w10,w4,w3,w5,w33],[w218,w49,w237,w10,w4,w3],[w239,w215,w4,w217,w3,w48],[w174,w10,w4,w5,w240,w214],[w241,w10,w4,w3,w5,w240],[w242,w10,w4,w5,w240,w214],[w243,w10,w4,w3,w5,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 29 [2211548203562172639,18253060675034673535,9199148756329054089,18252977075878199070,5902452573970307]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w244,w10,w4,w3,w5,w33],[w174,w245,w4,w5,w33,w214],[w241,w245,w4,w3,w5,w33],[w246,w10,w4,w217,w3,w48],[w10,w4,w234,w217,w47,w48],[w218,w246,w10,w4,w3,w48],[w10,w247,w4,w3,w47,w48],[w139,w248,w10,w4,w3,w214],[w249,w10,w4,w47,w48,w214],[w250,w10,w4,w3,w47,w48],[w210,w2,w4,w217,w3,w48],[w210,w251,w4,w3,w48,w214],[w218,w210,w2,w4,w3,w48],[w2,w252,w4,w3,w48,w214],[w213,w2,w4,w3,w48,w214],[w111,w2,w4,w3,w205,w214],[w253,w254,w4,w3,w5,w33],[w255,w19,w4,w3,w48,w214],[w256,w19,w4,w217,w3,w48],[w19,w4,w216,w217,w3,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 8 [358211980331711311,1374111]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w257,w4,w3,w5,w33,w258],[w257,w4,w3,w259,w5,w33],[w260,w261,w4,w3,w5,w33],[w2,w261,w4,w3,w33,w262],[w129,w261,w4,w3,w5,w33],[w2,w4,w234,w263,w5,w33],[w129,w4,w3,w263,w5,w33],[w264,w265,w4,w3,w5,w33],[w266,w2,w4,w217,w3,w48],[w218,w266,w2,w4,w3,w48],[w249,w2,w4,w267,w48,w214],[w250,w2,w4,w267,w3,w48],[w268,w4,w20,w269,w5,w33],[w270,w2,w4,w20,w217,w48],[w2,w4,w20,w216,w217,w48],[w271,w4,w217,w3,w33,w48],[w270,w2,w4,w234,w217,w5],[w271,w4,w272,w3,w5,w33],[w270,w2,w4,w36,w273,w5],[w271,w4,w272,w3,w33,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 2 [24911]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w2,w4,w219,w217,w3,w48],[w274,w2,w4,w217,w3,w48],[w2,w4,w3,w275,w47,w48],[w2,w61,w4,w234,w217,w47],[w2,w4,w234,w275,w5,w33],[w276,w4,w234,w217,w5,w33],[w218,w274,w2,w4,w3,w48],[w2,w4,w219,w1,w48,w214],[w9,w2,w4,w219,w48,w214],[w218,w2,w4,w219,w3,w48],[w89,w2,w4,w3,w205,w214],[w2,w277,w4,w3,w47,w48],[w253,w4,w3,w278,w5,w33],[w279,w4,w148,w5,w33,w214],[w253,w4,w280,w1,w5,w33],[w9,w253,w4,w280,w5,w33],[w281,w4,w148,w5,w33,w214],[w282,w283,w4,w3,w5,w33],[w284,w2,w4,w148,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 23) (nx := stop_x_4) (decHints stop_P 3 [257891151]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 139 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w285,w2,w4,w3,w5,w33,w214],[w13,w215,w4,w5,w33,w214],[w286,w13,w4,w5,w33,w214],[w13,w10,w4,w5,w33,w48,w214],[w13,w111,w4,w3,w5,w33,w214],[w127,w13,w4,w3,w5,w33,w214],[w13,w19,w4,w3,w33,w48,w214],[w49,w13,w19,w4,w3,w33,w214],[w13,w2,w4,w20,w33,w48,w214],[w13,w2,w4,w3,w47,w48,w214],[w287,w2,w4,w3,w5,w33,w214],[w13,w2,w4,w234,w5,w33,w214],[w288,w2,w4,w3,w5,w33,w214],[w13,w2,w4,w142,w5,w33,w214],[w2,w4,w3,w289,w5,w33,w214],[w290,w2,w4,w3,w5,w33,w214],[w291,w208,w2,w4,w3,w5,w33],[w208,w2,w4,w3,w5,w292,w33],[w293,w208,w2,w4,w3,w5,w33],[w294,w208,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 96 [11599600287449521196,10530150546861597084,1005165692303819231,1332797213228734769,15946386406526285119,2149556868435916737,1530966570065138713,1212438836508560683,18108921063657125675,14632039118548574431,2368685548996005375,2160671680324374361,29]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w208,w19,w4,w3,w5,w33],[w208,w2,w4,w3,w47,w5,w33],[w208,w2,w4,w3,w5,w33,w48],[w49,w208,w2,w4,w3,w5,w33],[w204,w215,w4,w3,w5,w33],[w286,w204,w4,w3,w5,w33],[w204,w10,w4,w3,w5,w33,w48],[w295,w204,w4,w3,w5,w33],[w204,w111,w4,w3,w5,w33],[w127,w204,w4,w3,w5,w33],[w29,w204,w19,w3,w5,w33],[w137,w204,w19,w4,w3,w5,w33],[w204,w19,w4,w3,w33,w48],[w49,w204,w19,w4,w3,w33],[w29,w204,w2,w3,w47,w5,w33],[w29,w204,w2,w3,w5,w33,w48],[w49,w29,w204,w2,w3,w5,w33],[w204,w2,w4,w20,w3,w33,w48],[w137,w50,w204,w2,w4,w3,w5],[w138,w204,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 220 [12754052501489262815,1130678451502522237,18090872793710175483,6846873378121146309,360222759560674300,13627324092240490831,1085677637135957343,8003348504510009630,1232492280941776368,1184359773736082937,12750000267822430991,1006590660972453828,1117471015592648979,15933156248918798587,1231718713854464639,1231804393661767569,11174523448617246685,13398733392796922131,12752242609852717135,2368668064006475693,935991904915337459,17460196480473559407,14267326636314369952,10485498222563269115,4584593714493128633,18289643176890412575,2809858662946173397,17397133732673674575,14087178248304688669,1243435981833370326,3304389651]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w204,w2,w4,w3,w47,w48],[w204,w2,w4,w234,w3,w5,w33],[w231,w2,w4,w3,w5,w33],[w204,w2,w4,w142,w3,w5,w33],[w7,w224,w4,w3,w33,w214],[w296,w10,w4,w3,w5,w33,w214],[w49,w166,w7,w4,w3,w33,w214],[w210,w7,w4,w3,w5,w33,w214],[w29,w7,w111,w3,w5,w33,w214],[w7,w111,w4,w217,w3,w5,w33],[w7,w111,w4,w3,w48,w214],[w7,w164,w4,w3,w5,w33,w214],[w29,w127,w7,w3,w5,w33,w214],[w137,w152,w7,w4,w3,w5,w214],[w127,w7,w4,w217,w3,w5,w33],[w29,w7,w19,w3,w33,w48,w214],[w49,w29,w7,w19,w3,w33,w214],[w7,w19,w4,w217,w3,w33,w48],[w49,w7,w19,w4,w217,w3,w33],[w29,w7,w2,w3,w47,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 127 [16999700988258398699,6852506873164956657,3601748426017980347,15932277388509828348,6877299542840955153,2386381220445405982,17734912618277172031,9158057408158884532,6337267277864693956,67570847626029841,5183943904691612651,6337041534386041265,5536645725304864747,15254551741493213906,12857579175700527053,18113455560911443967,52]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w7,w2,w3,w230,w5,w33,w214],[w29,w297,w2,w3,w5,w33,w214],[w2,w4,w3,w233,w47,w5,w33],[w2,w4,w3,w233,w5,w33,w48],[w49,w2,w4,w3,w233,w5,w33],[w7,w2,w4,w217,w3,w47,w48],[w296,w2,w4,w217,w3,w5,w33],[w7,w2,w4,w234,w217,w5,w33],[w297,w2,w4,w217,w3,w5,w33],[w7,w2,w4,w3,w232,w5,w33],[w298,w2,w4,w3,w5,w33,w214],[w138,w7,w2,w4,w3,w48,w214],[w299,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w300,w5,w33,w214],[w2,w4,w3,w301,w5,w33,w214],[w220,w111,w4,w3,w5,w33,w214],[w220,w127,w4,w3,w5,w33,w214],[w220,w19,w4,w3,w33,w48,w214],[w49,w220,w19,w4,w3,w33,w214],[w220,w2,w4,w3,w47,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 40 [15316573554581356687,17690134152130992887,3391403197672455015,17604350127500936446,6609916799833788931,17649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w2,w302,w4,w3,w5,w33,w214],[w303,w2,w4,w3,w5,w33,w214],[w304,w2,w4,w3,w5,w33,w214],[w97,w215,w4,w217,w3,w5,w33],[w215,w2,w4,w217,w3,w33,w48],[w97,w215,w4,w3,w48,w214],[w2,w4,w305,w3,w5,w33,w214],[w174,w286,w2,w4,w5,w33,w214],[w306,w2,w4,w3,w5,w33,w214],[w137,w166,w10,w4,w5,w33,w214],[w295,w10,w4,w217,w5,w33],[w49,w166,w10,w4,w3,w33,w214],[w149,w166,w10,w4,w5,w33,w214],[w49,w166,w10,w4,w33,w214],[w210,w10,w4,w3,w5,w33,w214],[w210,w10,w4,w5,w33,w214],[w10,w111,w4,w217,w3,w5,w33],[w10,w111,w4,w3,w48,w214],[w164,w10,w4,w3,w5,w33,w214],[w137,w152,w10,w4,w3,w5,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 80 [10663619292139302673,17401024227463716879,2502038979327115008,1004904355976060684,5488469093172436788,894231369339427618,17298668087095244687,18356307383377284968,17838495472783724288,15530512973148470]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w127,w10,w4,w217,w3,w5,w33],[w10,w19,w4,w217,w3,w33,w48],[w49,w10,w19,w4,w217,w3,w33],[w89,w10,w4,w217,w3,w5,w33],[w10,w2,w4,w217,w3,w47,w48],[w97,w10,w4,w217,w3,w5,w48],[w10,w2,w4,w234,w217,w5,w33],[w97,w50,w10,w4,w217,w3,w5],[w10,w4,w219,w3,w5,w33,w214],[w10,w4,w219,w5,w33,w214],[w89,w10,w4,w3,w48,w214],[w138,w10,w2,w4,w3,w48,w214],[w235,w215,w4,w3,w5,w33],[w286,w235,w4,w3,w5,w33],[w235,w10,w4,w3,w5,w33,w48],[w307,w224,w4,w3,w33,w214],[w285,w10,w4,w3,w5,w33,w214],[w10,w308,w4,w3,w33,w48,w214],[w215,w4,w309,w3,w5,w33,w214],[w220,w295,w310,w4,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 111 [14047665111426360351,16986958722122056367,10660936158289392975,14836249926553489203,7931225263536517215,6562007118488399967,1014139081575022415,12752242623495870991,1085683896530606863,8052486681494892315,17415695801160544496,2454778201536272816,2238588146406342433,300058870]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w220,w236,w4,w3,w5,w33,w214],[w220,w311,w4,w3,w5,w33,w214],[w220,w215,w4,w3,w33,w48,w214],[w49,w220,w215,w4,w3,w33,w214],[w220,w10,w4,w3,w47,w48,w214],[w10,w302,w4,w3,w5,w33,w214],[w220,w312,w4,w3,w5,w33,w214],[w303,w10,w4,w3,w5,w33,w214],[w220,w253,w4,w3,w5,w33,w214],[w313,w295,w10,w4,w5,w33,w214],[w295,w310,w10,w4,w217,w5,w33],[w218,w295,w310,w10,w4,w5,w33],[w295,w221,w310,w4,w5,w33,w214],[w221,w236,w4,w3,w5,w33,w214],[w236,w10,w4,w217,w3,w5,w33],[w218,w236,w10,w4,w3,w5,w33],[w236,w10,w4,w3,w48,w214],[w311,w221,w4,w3,w5,w33,w214],[w137,w237,w10,w4,w3,w5,w214],[w311,w10,w4,w217,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 48 [6845739025855525471,4306108740530200354,14919377690351694386,8655339277259837717,67570680666723503,17784474534677531889,5578611428161]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w218,w311,w10,w4,w3,w5,w33],[w49,w237,w10,w4,w3,w214],[w221,w215,w4,w3,w33,w48,w214],[w49,w221,w215,w4,w3,w33,w214],[w304,w10,w4,w3,w5,w33,w214],[w137,w215,w10,w4,w3,w48,w214],[w239,w215,w4,w217,w3,w5,w33],[w215,w10,w4,w217,w3,w33,w48],[w49,w215,w10,w4,w217,w3,w33],[w218,w239,w215,w4,w3,w5,w33],[w218,w215,w10,w4,w3,w33,w48],[w218,w49,w215,w10,w4,w3,w33],[w314,w10,w4,w3,w5,w33,w214],[w314,w10,w4,w3,w5,w48,w214],[w239,w215,w4,w3,w48,w214],[w315,w10,w4,w3,w5,w33,w214],[w174,w10,w4,w5,w316,w33,w214],[w241,w10,w4,w3,w5,w316,w33],[w10,w18,w4,w3,w317,w33,w214],[w10,w318,w4,w3,w317,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 80 [1662636577479426527,16076039778119797497,10157217485761090433,67884384539963407,8060112887408030239,6871071018210969076,17636660146484281589,17967978871092591756,1305782368994266624,2391256096372551695,7706399131068601055,202563339]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w10,w319,w4,w3,w5,w240,w214],[w149,w10,w320,w4,w3,w5,w214],[w224,w10,w4,w3,w33,w48,w214],[w321,w10,w320,w4,w3,w5,w214],[w322,w10,w320,w4,w3,w5,w214],[w323,w10,w320,w4,w3,w5,w214],[w224,w324,w4,w3,w33,w214],[w149,w224,w10,w4,w3,w33,w214],[w224,w10,w319,w4,w3,w33,w214],[w321,w224,w10,w4,w3,w33,w214],[w10,w325,w4,w3,w5,w33,w48],[w49,w10,w325,w4,w3,w5,w33],[w10,w4,w305,w3,w5,w33,w214],[w174,w286,w10,w4,w5,w33,w214],[w241,w286,w10,w4,w3,w5,w33],[w306,w10,w4,w3,w5,w33,w214],[w286,w10,w4,w3,w5,w326,w33],[w327,w10,w4,w3,w5,w33,w214],[w137,w328,w10,w4,w3,w5,w214],[w329,w10,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 59 [1810765436398018849,2310066173531709230,17366125496505440542,16101256501899399680,11166546593647140481,500782007172772393,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w330,w10,w4,w3,w33,w48,w214],[w221,w10,w4,w3,w47,w48,w214],[w331,w10,w4,w3,w5,w33,w214],[w221,w312,w4,w3,w5,w33,w214],[w332,w10,w4,w3,w5,w33,w214],[w221,w253,w4,w3,w5,w33,w214],[w174,w10,w4,w5,w33,w48,w214],[w49,w174,w10,w4,w5,w33,w214],[w241,w10,w4,w3,w5,w33,w48],[w49,w241,w10,w4,w3,w5,w33],[w245,w39,w4,w3,w5,w33,w214],[w10,w319,w4,w3,w47,w48,w214],[w245,w319,w4,w3,w5,w33,w214],[w10,w4,w267,w3,w48,w214],[w10,w4,w20,w333,w3,w5,w33],[w270,w10,w4,w3,w5,w48,w214],[w10,w4,w20,w3,w5,w326,w33],[w10,w4,w20,w3,w33,w334,w214],[w10,w4,w335,w3,w5,w33,w214],[w137,w336,w10,w4,w3,w5,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 35 [17990465696585160113,12318079108760824994,6264994284258310901,7846027967419]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w10,w4,w217,w3,w47,w48,w214],[w10,w4,w234,w217,w5,w33,w214],[w246,w10,w4,w217,w3,w5,w33],[w10,w4,w217,w3,w47,w5,w48],[w10,w4,w217,w3,w47,w48],[w239,w10,w4,w217,w3,w5,w48],[w10,w4,w234,w217,w5,w33,w48],[w10,w4,w234,w217,w5,w33],[w239,w50,w10,w4,w217,w3,w5],[w218,w246,w10,w4,w3,w5,w33],[w218,w10,w4,w3,w47,w48],[w337,w10,w4,w3,w5,w33],[w218,w239,w50,w10,w4,w3,w5],[w246,w10,w4,w3,w48,w214],[w138,w10,w4,w3,w48,w214],[w248,w10,w4,w3,w47,w48,w214],[w10,w61,w4,w3,w47,w48,w214],[w10,w4,w234,w3,w47,w48,w214],[w10,w247,w4,w3,w5,w33,w48],[w249,w10,w4,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 98 [13540988145224708917,13527500170532025455,1097457805570063679,17523509711683739428,13498794207149355564,1133706014027135979,1292848980586263893,17658356786074292893,1859873352133505360,1061479502134098705,9880322628316478299,13531898222414057307,13616793863874524431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w250,w10,w4,w3,w5,w33,w48],[w10,w4,w280,w142,w3,w5,w33],[w282,w10,w4,w142,w3,w5,w33],[w338,w10,w4,w3,w5,w33],[w10,w4,w339,w3,w5,w33,w214],[w10,w4,w340,w3,w5,w33,w214],[w10,w4,w341,w3,w5,w33,w214],[w2,w4,w3,w342,w47,w48],[w21,w4,w267,w3,w48,w214],[w343,w4,w36,w3,w5,w33,w214],[w343,w4,w3,w5,w33,w214],[w128,w4,w20,w3,w33,w214],[w137,w344,w4,w3,w5,w214],[w21,w4,w217,w3,w47,w48],[w21,w4,w234,w217,w5,w33],[w128,w4,w217,w3,w5,w33],[w138,w21,w4,w3,w48,w214],[w21,w4,w280,w142,w3,w5,w33],[w2,w4,w345,w3,w5,w33,w214],[w68,w166,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 105 [12974712969257614511,14344524254441461040,13095319739209314994,1061460703710944187,14608475619092839967,6558349637282825211,4540740164549090139,13743780102271522992,16121656225249016766,5494948118638668112,2243353064779038540,2448757196116976114,1142523127360369183,240873498533684]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w346,w2,w4,w3,w5,w33,w214],[w295,w2,w4,w173,w5,w33,w214],[w256,w166,w4,w3,w5,w33,w214],[w97,w166,w4,w217,w3,w5,w33],[w49,w166,w2,w4,w217,w3,w33],[w210,w2,w4,w217,w3,w5,w33],[w210,w2,w4,w3,w48,w214],[w111,w2,w17,w4,w3,w48,w214],[w2,w252,w4,w3,w5,w33,w214],[w29,w111,w2,w4,w3,w48,w214],[w111,w2,w4,w217,w3,w48],[w111,w2,w4,w3,w1,w48,w214],[w9,w111,w2,w4,w3,w48,w214],[w253,w164,w4,w3,w5,w33,w214],[w254,w164,w2,w4,w3,w5,w33],[w164,w2,w4,w1,w5,w33,w214],[w9,w164,w2,w4,w5,w33,w214],[w164,w2,w4,w217,w3,w5,w33],[w347,w2,w4,w3,w5,w33,w214],[w137,w152,w2,w4,w217,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 90 [13671891491172974635,2295418054989824765,9160869332292607774,16293763346341110260,2211226670182948080,16942174187530693611,14821290211814996351,13064920477207986092,729004431108714174,13743156126687109023,18228107495414422302,8292103348423582175,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w97,w19,w17,w4,w3,w48,w214],[w97,w29,w19,w4,w3,w48,w214],[w68,w19,w4,w217,w3,w5,w33],[w19,w2,w4,w3,w348,w5,w33],[w19,w2,w4,w349,w217,w5,w33],[w256,w19,w4,w217,w3,w5,w33],[w256,w19,w4,w3,w48,w214],[w19,w2,w4,w36,w217,w3,w48],[w97,w19,w4,w217,w3,w48],[w19,w2,w4,w3,w232,w33],[w89,w2,w17,w4,w3,w48,w214],[w2,w350,w4,w3,w47,w48,w214],[w2,w17,w61,w3,w47,w48,w214],[w351,w4,w3,w47,w48,w214],[w352,w2,w4,w3,w5,w48,w214],[w2,w4,w3,w353,w47,w48],[w29,w2,w319,w3,w47,w48,w214],[w2,w319,w3,w230,w5,w33,w214],[w89,w29,w2,w4,w3,w48,w214],[w2,w4,w3,w230,w47,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 78 [18392420441965788047,1778938421871906688,5827597413436379359,3700303006282611919,18014662459612051775,791560148988242675,1996607243656545018,1061460145421282225,1007605330858211711,16942173625215482646,1358674303]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w354,w355,w4,w3,w5,w33,w214],[w354,w356,w4,w3,w5,w33,w214],[w354,w2,w4,w3,w5,w33,w357],[w354,w2,w4,w3,w358,w5,w33],[w174,w2,w4,w20,w33,w48,w214],[w49,w174,w2,w4,w20,w33,w214],[w174,w2,w4,w234,w5,w33,w214],[w174,w2,w4,w148,w5,w33,w214],[w359,w2,w4,w217,w3,w5,w33],[w97,w195,w2,w4,w217,w3,w5],[w2,w261,w4,w3,w5,w33,w360],[w361,w2,w362,w4,w3,w5,w33],[w2,w261,w4,w3,w5,w33,w48],[w49,w2,w362,w4,w3,w5,w33],[w241,w2,w4,w20,w3,w33,w48],[w49,w241,w2,w4,w20,w3,w33],[w241,w2,w4,w234,w3,w5,w33],[w241,w2,w4,w148,w3,w5,w33],[w97,w2,w4,w3,w348,w5,w33],[w97,w2,w4,w3,w263,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 37 [3665669709769350961,3311868737899126578,17858341249441895203,15424674741429941037,11072086905814461943,2491115244957691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w2,w4,w3,w263,w5,w33,w48],[w49,w2,w4,w3,w348,w5,w33],[w2,w18,w4,w234,w217,w5,w33],[w2,w18,w4,w3,w363,w5,w33],[w2,w265,w4,w3,w5,w33,w364],[w365,w2,w366,w4,w3,w5,w33],[w367,w4,w368,w3,w5,w33,w214],[w369,w2,w4,w36,w3,w370,w214],[w371,w4,w372,w3,w5,w33,w214],[w373,w4,w372,w3,w5,w33,w214],[w149,w374,w4,w36,w3,w5,w214],[w2,w319,w4,w267,w3,w48,w214],[w268,w319,w4,w3,w5,w33,w214],[w138,w2,w319,w4,w3,w48,w214],[w256,w2,w4,w217,w3,w5,w48],[w49,w200,w2,w4,w217,w3,w33],[w2,w4,w3,w375,w376,w33,w214],[w2,w4,w20,w3,w377,w48,w214],[w378,w374,w4,w3,w5,w33,w214],[w266,w2,w4,w217,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 31 [3312222565277868511,6896976656149694067,3665803725853188319,1288577864966328008,15635295044264066242]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w266,w2,w4,w3,w48,w214],[w2,w4,w267,w217,w3,w48,w214],[w2,w4,w267,w217,w3,w48],[w218,w2,w4,w267,w3,w48],[w2,w61,w4,w267,w3,w48,w214],[w2,w4,w20,w36,w217,w5,w178],[w2,w4,w20,w234,w217,w5,w33],[w2,w4,w234,w217,w5,w33],[w268,w4,w20,w3,w33,w48,w214],[w268,w4,w20,w3,w5,w33,w379],[w268,w4,w20,w333,w3,w5,w33],[w380,w374,w4,w3,w5,w33,w214],[w268,w4,w20,w217,w3,w5,w33],[w218,w268,w4,w20,w3,w5,w33],[w2,w4,w20,w333,w3,w33,w48],[w369,w2,w4,w36,w273,w5,w33],[w369,w2,w4,w20,w36,w217,w33],[w381,w2,w4,w36,w3,w5,w33],[w268,w2,w4,w217,w3,w5,w33],[w268,w4,w217,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 56 [10316923010989347089,2214602222033955069,13524868648972106700,18139126773457860191,1133606365516697440,10051948604500455926,11357430312318595379,36865147254158047]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w268,w4,w217,w3,w5,w33],[w218,w268,w4,w3,w5,w33],[w97,w177,w2,w4,w217,w3,w5],[w381,w2,w4,w3,w5,w33],[w2,w4,w20,w36,w217,w48,w214],[w2,w4,w20,w36,w217,w5,w48],[w2,w4,w20,w36,w217,w48],[w270,w2,w4,w20,w3,w48,w214],[w97,w2,w4,w20,w217,w3,w48],[w270,w2,w4,w217,w3,w5,w48],[w2,w4,w20,w234,w217,w33,w48],[w337,w2,w4,w20,w3,w33],[w270,w382,w4,w3,w5,w33,w214],[w270,w2,w4,w383,w3,w5,w33],[w249,w2,w4,w20,w33,w48,w214],[w250,w2,w4,w20,w3,w33,w48],[w2,w4,w20,w272,w3,w33,w48],[w270,w384,w4,w36,w3,w5,w214],[w270,w382,w4,w36,w3,w5,w214],[w270,w2,w4,w36,w3,w5,w385]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 66 [3423570449919752207,9437345189940122103,3462987700122285871,3310647660739895125,18082439683906681827,12700959725696704460,4818682236530326267,3119975230585565313,3621702938358928731,5919715609036779807,145874793]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w270,w2,w4,w36,w383,w3,w5],[w270,w382,w4,w3,w5,w48,w214],[w270,w2,w4,w383,w3,w5,w48],[w270,w2,w4,w234,w3,w5,w214],[w386,w2,w4,w36,w3,w5,w214],[w137,w387,w2,w4,w3,w5],[w388,w4,w3,w5,w33,w389],[w390,w2,w4,w3,w47,w48,w214],[w138,w2,w4,w217,w3,w48,w214],[w390,w2,w4,w217,w3,w47,w48],[w390,w2,w4,w234,w217,w5,w33],[w390,w129,w4,w217,w3,w5,w33],[w2,w4,w219,w217,w3,w5,w33],[w89,w2,w4,w217,w3,w48],[w274,w2,w4,w217,w3,w5,w33],[w138,w2,w4,w217,w3,w48],[w2,w61,w4,w217,w3,w47,w48],[w2,w4,w234,w217,w3,w47,w48],[w2,w4,w234,w217,w47,w48],[w91,w2,w4,w217,w47,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 83 [4818645090485776671,13865208842187902452,5845474778423622110,16990966482017857467,16982721594837213117,13483209780417767950,13538648324958043084,12483916593104927677,9199371610991366075,13455554733833317292,12253937613017951199,43994]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w2,w4,w3,w275,w5,w33,w48],[w2,w61,w4,w234,w217,w5,w33],[w312,w2,w4,w234,w217,w5,w33],[w391,w2,w4,w234,w217,w5,w33],[w2,w350,w4,w234,w217,w5,w33],[w392,w2,w4,w234,w217,w5,w33],[w2,w4,w234,w217,w393,w5,w33],[w97,w2,w4,w3,w363,w5],[w253,w4,w142,w217,w3,w5,w33],[w394,w4,w142,w217,w3,w5,w33],[w218,w138,w2,w4,w3,w48],[w218,w253,w4,w142,w3,w5,w33],[w395,w4,w3,w47,w48,w214],[w2,w4,w219,w1,w5,w33,w214],[w9,w2,w4,w219,w5,w33,w214],[w2,w4,w219,w3,w48,w214],[w89,w2,w4,w3,w1,w48,w214],[w89,w9,w2,w4,w3,w48,w214],[w274,w2,w4,w3,w48,w214],[w138,w251,w2,w4,w3,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 101 [18194537177166078623,17662900789848308673,15794385237180363789,13492138037352641551,873118609061379631,13704188388792055311,1996701081329004731,17373794384777112497,17320583381585570845,13969915484047593749,4331882983749505298,16135010297253577183,1237396977491092673,2445773392179175921,13970090306417135963,16]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w249,w2,w4,w3,w47,w48,w214],[w250,w2,w61,w4,w3,w47,w48],[w250,w2,w4,w3,w47,w48],[w2,w61,w4,w234,w3,w47,w214],[w392,w2,w4,w3,w47,w48,w214],[w396,w4,w3,w47,w48,w214],[w2,w4,w3,w397,w47,w48],[w249,w2,w4,w234,w5,w33,w214],[w2,w277,w4,w3,w5,w33,w48],[w250,w2,w4,w234,w3,w5,w33],[w398,w2,w4,w234,w3,w5,w33],[w253,w2,w4,w280,w3,w5,w33],[w253,w123,w4,w3,w5,w33,w214],[w399,w400,w4,w3,w5,w33,w214],[w253,w4,w142,w1,w5,w33,w214],[w9,w253,w4,w142,w5,w33,w214],[w253,w4,w280,w142,w3,w5,w33],[w253,w4,w280,w3,w5,w33,w214],[w253,w4,w280,w3,w5,w33],[w282,w253,w4,w142,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 73 [13970160956978558459,13254350438426341301,13582799009404940735,13048351691995044789,13456117675025148859,18105051024239493042,1526145617538007567,2157427679378428639,11519041312420256668,3595014942662335987,741599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w282,w253,w4,w3,w5,w33],[w401,w400,w4,w3,w5,w33,w214],[w2,w4,w142,w3,w402,w5,w33],[w403,w2,w4,w404,w3,w5,w33],[w394,w4,w142,w1,w5,w33,w214],[w9,w394,w4,w142,w5,w33,w214],[w394,w4,w280,w142,w3,w5,w33],[w282,w2,w123,w4,w3,w5,w33],[w283,w4,w142,w3,w5,w33,w214],[w2,w4,w142,w3,w278,w5,w33],[w282,w405,w2,w4,w3,w5,w33],[w2,w4,w280,w142,w1,w5,w33],[w9,w2,w4,w280,w142,w5,w33],[w406,w4,w142,w3,w5,w33,w214],[w407,w4,w408,w3,w5,w33,w214],[w409,w4,w341,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 50 [5827577713397796363,4024832747449024763,15813824621802632207,3111060514126492687,8511640696787165036,17554762775097733619,11249426398606751021,13650656224037251884,1244594]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15))) ++ ((stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)) ++ (stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15))) (LevelN_append (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 436 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w307,w19,w4,w3,w5,w33,w214],[w307,w2,w4,w3,w5,w33,w48,w214],[w13,w10,w4,w5,w33,w214],[w13,w19,w4,w3,w5,w33,w214],[w13,w2,w4,w20,w5,w33,w214],[w13,w2,w4,w3,w47,w5,w33,w214],[w13,w2,w4,w3,w5,w33,w48,w214],[w49,w13,w2,w4,w3,w5,w33,w214],[w14,w2,w4,w3,w5,w33,w410,w214],[w14,w411,w2,w4,w3,w5,w33,w214],[w14,w7,w19,w4,w3,w33,w214],[w412,w2,w4,w3,w5,w33,w214],[w14,w10,w4,w3,w5,w33,w214],[w14,w2,w4,w36,w3,w5,w33,w214],[w137,w14,w2,w4,w3,w5,w33,w214],[w14,w2,w4,w217,w3,w5,w33],[w204,w7,w19,w4,w3,w5,w33],[w204,w7,w2,w4,w3,w5,w33,w48],[w208,w2,w4,w3,w5,w33],[w204,w10,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 513 [940436214480167120,11275741729218500017,11081601809348895388,2385213988535325969,1458606284973545396,17375696870470619460,1332834530854310483,4546911731708800498,14551686113784699164,3166578279679318790,11598376185846415659,11245504899421949727,17500870444789122367,11246222922880119291,4899916942807198153,306538392601693484,16069140282248261904,14265452948711542800,902392675029795009,5727590084406056177,16115282716248458576,16124558207532006642,4464551390772592370,2247364315462890016,1188691700919618255,13050051908613773658,16254250478699518128,4039150392075817393,3110715339108848207,1228087527845088032,8882392857843038464,4612015302751517474,4905571403959704001,8572996585645137684,217070929859792724,12450698424074266416,14143414853473423866,1232314631957787466,11597227473260057103,1233917653872341985,13950479979781503503,2374576887594875671,14974410553228654017,18401557943716148293,17727258664047468311,14403796104093069373,6655388919067018229,5029130299669873631,4466339274158966014,1578303754828244944,1262398997792927988,4465628956417182193,4907028659699967216,9970483020945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w204,w19,w4,w3,w5,w33],[w29,w204,w2,w3,w5,w33],[w204,w2,w4,w20,w3,w5,w33],[w137,w204,w2,w4,w3,w5,w33],[w204,w2,w4,w3,w47,w5,w33],[w204,w2,w4,w3,w5,w33,w48],[w49,w204,w2,w4,w3,w5,w33],[w7,w215,w4,w3,w5,w33,w214],[w286,w7,w4,w3,w5,w33,w214],[w7,w10,w4,w3,w5,w33,w48,w214],[w295,w7,w4,w3,w5,w33,w214],[w7,w111,w4,w3,w5,w33,w214],[w127,w7,w4,w3,w5,w33,w214],[w29,w7,w19,w3,w5,w33,w214],[w137,w7,w19,w4,w3,w5,w33,w214],[w7,w19,w4,w217,w3,w5,w33],[w7,w19,w4,w3,w33,w48,w214],[w49,w7,w19,w4,w3,w33,w214],[w29,w7,w2,w3,w47,w5,w33,w214],[w29,w7,w2,w3,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 702 [14398539468356568513,15402737292264055029,17384754317865896215,17595809047159042464,16109830648628449597,1119159875056759571,17949676835986978298,1121954450858708772,10628233230586284282,14616092681932136420,12424495054757576266,3363544585617058924,7052459178691138527,8190817634721187060,12337698155293405967,1448665578598382259,2165972023015195151,15497606571257576721,1004651482019100631,12797293085222753464,644547448509046719,17571150814553914701,8673786232904457016,11185168898194119441,7052575503834782483,1809906637034814484,13726967246265332985,13356857357409939951,1590860546844466431,3878465385325900125,14194307763382681823,12771645260663160767,10463261702798802749,1689166106710184345,4754705546908611377,2115875648239956289,9156131479992532433,17372900067590869267,12775476616336884029,14034693753450119716,11278415007838836146,2464472998935087947,3119669776588843932,3612517991333933611,6560350149683634739,14121104992987705825,4760746188453391441,12746507729516929403,17383650689836326424,16090602439995957011,15077938449421226640,5410143989170829492,13380576098965851148,13767868321839946521,17604352200492519698,5425498454259506039,12876093398386359793,8367108992720384786,10439319686072085009,1285654214343731956,12962163616838789393,15712954588861703348,5701041868232522458,17541277202969148916,10307067860177236308,3677205630307494128,11599524166567520783,11286297580172015631,9165841862007511808,14065350832774331895,14393713038452913605,17298203087868678039,13392538834346043648,6417050823386462481,1575784380489642863,5497802338121689934,17424727128998348785,10439221965212422455,5052459072445437174,18334680782443848783,2851024658201014212,959]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w49,w29,w7,w2,w3,w5,w33,w214],[w2,w4,w3,w159,w5,w33,w214],[w7,w2,w4,w20,w3,w33,w48,w214],[w413,w2,w4,w3,w5,w33,w214],[w137,w50,w7,w2,w4,w3,w5,w214],[w2,w4,w3,w233,w5,w33],[w7,w2,w4,w217,w3,w47,w5,w33],[w7,w2,w4,w217,w3,w5,w33,w48],[w49,w7,w2,w4,w217,w3,w5,w33],[w138,w7,w2,w4,w3,w5,w33,w214],[w7,w2,w4,w3,w47,w48,w214],[w296,w7,w2,w4,w3,w5,w33,w214],[w296,w2,w4,w3,w5,w33,w214],[w7,w2,w4,w234,w3,w5,w33,w214],[w297,w2,w4,w3,w5,w33,w214],[w7,w2,w4,w142,w3,w5,w33,w214],[w220,w19,w4,w3,w5,w33,w214],[w220,w2,w4,w3,w47,w5,w33,w214],[w220,w2,w4,w3,w5,w33,w48,w214],[w49,w220,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 381 [5506967179803902047,12877112171335840143,13020672405039616692,937945038435128498,18185402475494051853,12876552958008004530,799670695334556340,11033334423503245579,14404233733715718468,7482106076940584917,1584957240151237726,6851653110761650319,4043655737115983176,16498039487827261583,5111660039148348383,17530926703058623984,15935414193258215693,4949784837682569039,16999887632369745676,12805232245409037233,13741414759141170878,16975177416053799867,12804788816257659371,5886744814203424529,2665445843186428747,5425477777944693529,13884792655314964267,11032491938731349401,13267025991847694097,12778959679807554801,12758182162313725106,278941782261412532,3688862976058395922,12889736516444485489,17712382450381822136,6853375760635394317,17603210973703827710,13385299367086004749,8897895851869909682,3088011683466441186,12723196278879144658,9336488849822604070,11166867850281696267,1809869025148355551,15310912781933718258,160387327833802]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w256,w10,w4,w3,w5,w33,w214],[w149,w215,w2,w4,w3,w5,w33,w214],[w137,w215,w2,w4,w3,w5,w33,w214],[w215,w2,w4,w217,w3,w5,w33],[w215,w2,w4,w3,w33,w48,w214],[w224,w2,w4,w3,w33,w214],[w286,w2,w39,w4,w3,w5,w33,w214],[w149,w286,w2,w4,w3,w5,w33,w214],[w295,w10,w4,w3,w5,w33,w214],[w295,w10,w4,w5,w33,w214],[w10,w111,w4,w3,w5,w33,w214],[w127,w10,w4,w3,w5,w33,w214],[w149,w10,w19,w4,w3,w5,w33,w214],[w137,w10,w19,w4,w3,w5,w33,w214],[w10,w19,w4,w217,w3,w5,w33],[w10,w19,w4,w3,w33,w48,w214],[w49,w10,w19,w4,w3,w33,w214],[w414,w2,w4,w3,w5,w33,w214],[w68,w10,w4,w3,w5,w33,w214],[w174,w10,w2,w4,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 630 [5167794518726193852,14033705429816750780,1308070823414902802,2384017181354680850,14041595962181099501,13695221804006677548,14204144266511131181,2994656322619780905,14759417685887593372,10581648488808635289,17298062350685803311,17499073872168751004,1004650360701923283,13770058025025126794,11592193013461688084,17955057411166040618,9089987309048225633,13343114421588562649,17879199201375325592,15875225132448533005,8884408762677110469,12121775080739963,3323408178169984811,2383514852416344738,15777466473107112927,3032398062456491298,10063497962322047531,2387274647921631770,17375205270004769057,2183571445292195603,15081731978088319905,5039810626505579156,8870325112471096332,17073324166779835515,1855429836992647441,13599764910850554105,12791698417638684593,3688855681598034617,2167573711893239665,7646541880965058986,17299764038444585245,14623752390579499498,9291491191169883637,13628597199815518656,15780650986245980316,2252362554041253362,3441580494668774900,854444375323319804,17366145680109402379,10797696830409968384,11032569565562002395,2382788456925935899,2158598134587109650,1283808399826111497,11664201064948551441,1449830002820452824,3707798257493150989,303779028407319,4683763112341126161,8875235298259419501,12989666728538633015,4941208228068954338,11743450529946112480,1910551557546745]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w10,w2,w4,w20,w3,w33,w48,w214],[w137,w50,w10,w2,w4,w3,w5,w214],[w10,w2,w4,w217,w3,w47,w5,w33],[w10,w2,w4,w217,w3,w5,w33,w48],[w49,w10,w2,w4,w217,w3,w5,w33],[w89,w10,w4,w3,w5,w33,w214],[w138,w10,w2,w4,w3,w5,w33,w214],[w10,w2,w4,w3,w47,w48,w214],[w10,w2,w4,w234,w3,w5,w33,w214],[w10,w2,w4,w142,w3,w5,w33,w214],[w415,w10,w4,w3,w5,w33,w214],[w235,w10,w4,w3,w5,w33],[w307,w215,w4,w3,w5,w33,w214],[w286,w307,w4,w3,w5,w33,w214],[w307,w10,w4,w3,w5,w33,w48,w214],[w10,w4,w3,w5,w416,w33,w214],[w10,w308,w4,w3,w5,w33,w214],[w220,w215,w4,w3,w5,w33,w214],[w220,w10,w4,w3,w47,w5,w33,w214],[w220,w10,w4,w3,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 470 [15123425071166724041,11181262274095620377,18059961419354292175,1092140133594946515,4467381574666418728,17546291883538505653,17448105671847365149,13676436194042584897,300595626515962,15632275855797367057,12876578321688415887,1229694670800007874,2274136502892093275,13919266476112654529,2160526818287532016,2067452653636152089,13527439670064035153,13326466770181811179,13741979911926705131,16981418310960592222,3182652040745645327,3111083672564052267,4022262784966011661,5202318457973883,1243401654696516628,17588218237248880961,2157593248846332336,1830218408079200555,4940805118430166521,1491218251253892121,11246094868305594297,1238232273244656959,1709038829469373169,11284932286196361665,2461712124691026457,2386397421922303481,17325099370025106239,12817011794211234554,2412594668663594838,8875604253555695794,12882461799842428850,10113689612333513511,3205203986416864085,12883047800979448443,11273415406689331127,10024434529178952348,12767461243404560834,16071642976685520823,2494045255617929059,17440736176184488351,3126588134064589609,17326437494181453605,703728669]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w49,w220,w10,w4,w3,w5,w33,w214],[w313,w310,w10,w4,w3,w5,w33,w214],[w295,w310,w10,w4,w3,w5,w33,w214],[w295,w310,w10,w4,w5,w33,w214],[w236,w10,w4,w3,w5,w33,w214],[w311,w10,w4,w3,w5,w33,w214],[w417,w310,w10,w4,w3,w5,w33,w214],[w215,w4,w3,w5,w33,w418,w214],[w215,w324,w4,w3,w5,w33,w214],[w221,w215,w4,w3,w5,w33,w214],[w149,w310,w10,w4,w3,w5,w33,w214],[w149,w215,w10,w4,w3,w5,w33,w214],[w215,w10,w319,w4,w3,w5,w33,w214],[w137,w310,w10,w4,w3,w5,w33,w214],[w137,w215,w10,w4,w3,w5,w33,w214],[w215,w10,w4,w217,w3,w5,w33,w214],[w215,w10,w4,w217,w3,w5,w33],[w218,w215,w10,w4,w3,w5,w33],[w215,w10,w4,w3,w5,w33,w48,w214],[w215,w10,w4,w3,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 400 [8892144099480313330,3154697318007491284,16114621345354080017,13592633068801094849,16229880078395353642,11177355369725895201,12889702484367024657,1233650990305068983,12762318232641549177,11249415310549053717,1309452107849523089,4463068638260346044,3688855057279881605,2168007250992371569,17330941101361533275,4465619329313922077,12835981418029630264,1102864223646684597,13984505946460782832,12362700801622946610,18066957429055237939,2455294888219782162,3434860008730964271,2716245768614841121,8943570665676339890,16078434487624496095,3153558636402176209,9128551344538254282,1090205228021281276,6669756462441153210,2158011600513724945,8302351819862158141,18067368319435076267,4465094153567060608,4752317000271655559,16290349554388038687,12365799160662884594,3950184621541409522,14003364829913068459,2513275323466498057,2899746961722294751,17857299336064590492,4464507289534958877,795748640391629800,17983344031799816633,67891514851326013,67570679584588017,18155085280998186898,18403807]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w49,w215,w10,w4,w3,w33,w214],[w321,w310,w10,w4,w3,w5,w33,w214],[w321,w215,w10,w4,w3,w5,w33,w214],[w10,w18,w4,w3,w5,w33,w418,w214],[w10,w319,w4,w3,w5,w316,w33,w214],[w10,w4,w3,w419,w5,w33,w214],[w420,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w421,w5,w33,w418,w214],[w10,w4,w3,w5,w317,w33,w214],[w10,w4,w3,w5,w240,w214],[w224,w10,w4,w3,w5,w33,w214],[w224,w10,w4,w3,w33,w214],[w10,w325,w4,w3,w5,w33],[w286,w324,w4,w3,w5,w33,w214],[w149,w422,w10,w4,w3,w5,w33,w214],[w286,w10,w39,w4,w3,w5,w33,w214],[w149,w286,w10,w4,w3,w5,w33,w214],[w286,w10,w319,w4,w3,w5,w33,w214],[w286,w10,w4,w3,w5,w33,w48,w214],[w49,w422,w10,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 398 [14928897376156459553,9160253333050599677,15122823730360631068,13581442306081103345,3392861015141595042,2971797492342853409,2483651877463757345,6591882417565516321,13599915528442358907,13569876450759358219,12881074625500919733,16308133631198712361,13991626452482067284,1004496990653850146,2314900956471866459,5963575924838075454,12756443885948940997,7714091484657423797,2153401279531114975,2504535048226934613,2306621993791963422,17392375589688922402,17915564586369710861,10470339105649686845,1005114814654139377,16332653631248396667,16074683084437577489,11592140258424073107,11592148766154420778,11592175409640119800,5474545535008328696,3611447233448123897,12745024347222520354,7821360543289964232,11376620210073722409,10655395920979636402,801976144598610732,502185517369088779,2793812995366605119,14472679408053429215,17428792018953249062,16275817816977956640,16081824266882018387,16093948679351123603,17369012715757344915,1110768392112090397,10290173179157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w321,w422,w10,w4,w3,w5,w33,w214],[w286,w10,w4,w3,w5,w423,w33,w214],[w321,w286,w10,w4,w3,w5,w33,w214],[w424,w10,w4,w3,w5,w33,w214],[w137,w324,w10,w4,w3,w5,w33,w214],[w324,w10,w4,w3,w5,w33,w48,w214],[w10,w4,w3,w5,w425,w33,w214],[w330,w10,w4,w3,w5,w33,w214],[w221,w10,w4,w3,w47,w5,w33,w214],[w221,w10,w4,w3,w5,w33,w48,w214],[w49,w221,w10,w4,w3,w5,w33,w214],[w414,w10,w4,w3,w5,w33,w214],[w174,w10,w4,w5,w33,w214],[w10,w4,w3,w5,w175,w33,w214],[w176,w10,w4,w3,w5,w33,w214],[w241,w10,w4,w3,w5,w33],[w10,w18,w4,w3,w5,w33,w48,w214],[w49,w10,w39,w4,w3,w5,w33,w214],[w10,w4,w3,w5,w370,w33,w214],[w10,w4,w3,w426,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 449 [2986940013762206735,6048861108020270885,2504853476493709842,5884923782807386899,1231768660913361557,8581470515153989996,6112353601177024543,17428697837203681759,13988755635153539477,7791831756623851698,2461183075807638539,16212412592283329315,3687370793203488140,1306663107165663532,2792546412690848085,2716422276570537758,16072079461800746481,17428689948015286001,11465589073575222776,17448544874474184178,1233174795428035133,14033618042965687228,4716174239374015250,10571121819028361537,10511469982936613344,3399830561179488735,14509456361007377562,7825619627193377526,9275201649927493851,9835873715358250363,827348943515684363,12950021241848269619,3997883082787237891,12572101703430812019,2159837572900683380,5286735481816349181,18370710204394366100,16091854822353534749,13171015223280079539,3232419046334225395,13885092479243529227,12808249442514810808,827390862711370181,13164604549426262795,13164139362418931383,6283489839475701078,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w10,w319,w4,w3,w47,w5,w33,w214],[w10,w319,w4,w3,w5,w33,w48,w214],[w49,w10,w319,w4,w3,w5,w33,w214],[w137,w10,w4,w36,w5,w33,w214],[w10,w4,w267,w3,w5,w33,w214],[w10,w4,w20,w3,w5,w33,w178,w214],[w10,w4,w3,w5,w376,w33,w214],[w369,w10,w4,w36,w3,w5,w33,w214],[w369,w10,w4,w3,w5,w33,w214],[w380,w10,w4,w36,w3,w5,w33,w214],[w10,w4,w20,w3,w5,w33,w48,w214],[w10,w4,w20,w3,w33,w48,w214],[w49,w10,w4,w20,w3,w33,w214],[w49,w10,w4,w36,w3,w5,w33,w214],[w321,w10,w4,w36,w3,w5,w33,w214],[w10,w4,w20,w3,w5,w423,w33,w214],[w321,w10,w4,w20,w3,w5,w33,w214],[w10,w4,w3,w5,w135,w33,w214],[w140,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w427,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 331 [8885537568770323895,18184040917825877391,16285064339071464309,13606132222845599233,1419033107192329910,1639188679936390940,3173798428913288465,579706170113532610,12706062717205657605,4464764927078347568,13551908711807160715,1418639635654589372,1383474800295743595,4112087604392079735,3670637179158942055,7780268182455066904,13294635487518989457,12754195122642624787,1241607781279141891,12961193202063981457,16101342110231629594,15842316678528833282,16267577047930112812,795097204022884272,1011903207503344064,3182685029833837367,3698951409514297269,7719499712265578661,2191852998433139579,3966352888559278933,347716997491]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w137,w10,w4,w3,w5,w48,w214],[w137,w50,w10,w4,w3,w5,w214],[w137,w10,w4,w3,w421,w5,w33,w214],[w10,w4,w217,w3,w47,w5,w33,w214],[w10,w4,w217,w3,w5,w33,w48,w214],[w49,w10,w4,w217,w3,w5,w33,w214],[w10,w4,w217,w3,w47,w5,w33],[w10,w4,w217,w3,w5,w33,w48],[w49,w10,w4,w217,w3,w5,w33],[w218,w10,w4,w3,w47,w5,w33],[w218,w10,w4,w3,w5,w33,w48],[w218,w49,w10,w4,w3,w5,w33],[w246,w10,w4,w3,w5,w33,w214],[w138,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w47,w5,w48,w214],[w10,w4,w3,w47,w48,w214],[w312,w10,w4,w3,w5,w33,w48,w214],[w248,w10,w4,w3,w5,w33,w48,w214],[w10,w61,w4,w3,w5,w33,w48,w214],[w10,w4,w234,w3,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 515 [11551739143416808725,9824752268249734648,12760306009262018565,6566852666235875781,13997006614717013083,7434586703417529057,6159238599116561255,3709280401247710710,11193471986495135527,1038972529884241819,12712368067873277616,9724414267040730886,9962230721910260703,3312823995719352255,578862257751461872,16069175466739066709,2035055762401132818,4752440253367776095,12979165167586780175,8363015612992303107,9515942464367625143,12949753142926242746,1052468202236523859,13969897817409958763,7712045386114981673,13073093259018176176,2159414196162811216,6855990858695510925,12704801336701814821,17677566767487438672,6376880598812938541,6030325982596911650,2158566473309960960,5815646525216513949,14884353824284717329,8271929178098680523,206984236735973171,1256836304276106748,12784447737228866225,8302222086016532566,16624394472635698188,16959249432173721008,12731870831818379755,830627917593664283,6128848585161510741,17370079378364150027,17676935382225234973,2214503408429273389,13498872676981521329,17706947291857114511,3313441334781247789,16505617235982901152,2670838684019545360,17666519149459559691,17911147723940938029,16093016430986645805,16092857561799952914,7008274]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w10,w4,w234,w3,w5,w33,w214],[w245,w4,w3,w5,w33,w214],[w10,w4,w142,w3,w5,w33,w214],[w10,w4,w3,w47,w5,w33,w214],[w10,w4,w3,w5,w33,w48,w214],[w10,w4,w3,w5,w326,w33],[w428,w10,w4,w3,w5,w33,w214],[w429,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w5,w33,w334,w214],[w430,w10,w4,w3,w5,w33,w214],[w10,w4,w408,w3,w5,w33,w214],[w10,w4,w3,w5,w431,w33,w214],[w10,w4,w3,w432,w5,w33,w214],[w2,w4,w3,w433,w33,w48,w214],[w2,w4,w3,w342,w47,w5,w33],[w2,w4,w3,w342,w5,w33,w48],[w49,w2,w4,w3,w342,w5,w33],[w0,w2,w4,w3,w47,w48,w214],[w2,w4,w3,w434,w5,w33,w214],[w435,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 726 [13293368375383960364,8094582616418862423,18087264817150736179,3108084844539154733,12931748624076770,16092804225325653845,13065313008549243504,3110908912936427093,2052264965304401183,363432620876110971,16084464313206308971,13898610974315982882,8893238314992947448,6168641791087836011,6396531606963292939,3180320962499083275,362636576548027266,3683470285044255576,833420259373817749,6599755922735750923,13170530185897232731,13094621295850680496,8606925004640280469,10787732398152813323,824357808031669771,18162828711535530167,13563658741450196416,2184549967765552179,13237612791597462871,3842415118884631879,6293102039314420533,3173797246677767511,16103561323390706370,6156508798345328386,2689552034466975925,9024633133789066514,5509401207654136245,16536571177515159884,13453011586201769330,17345521035813104506,12946574962205076704,13454410912282358586,13885382538651216762,4663126356948823074,12700764438211005307,3718598950426556160,867911267488566795,6563914782471168268,807159550211808001,11063263576094094235,9225773132016266257,13164368683110484248,14533233674051860921,15797403145554560688,3362092953214253582,577279323686339491,15828554197782718311,16937469352463737786,7396945785159090235,13448790517961357222,16986361436679943363,4331261885750885260,13501428550805968315,13528456745539788779,3111011092452327102,3135833874984702641,6177813547759207093,13599763540571796336,12948608370097212219,3681618293769162963,1241651067464939283]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w176,w21,w4,w3,w5,w33,w214],[w21,w4,w173,w5,w33,w214],[w21,w4,w3,w426,w5,w33,w214],[w21,w4,w267,w3,w5,w33,w214],[w21,w4,w20,w3,w5,w33,w178,w214],[w369,w21,w4,w36,w3,w5,w33,w214],[w369,w21,w4,w3,w5,w33,w214],[w21,w4,w20,w3,w33,w48,w214],[w49,w21,w4,w20,w3,w33,w214],[w21,w4,w3,w427,w5,w33,w214],[w137,w50,w21,w4,w3,w5,w214],[w21,w4,w217,w3,w47,w5,w33],[w21,w4,w217,w3,w5,w33,w48],[w49,w21,w4,w217,w3,w5,w33],[w138,w21,w4,w3,w5,w33,w214],[w21,w4,w3,w47,w48,w214],[w21,w4,w234,w3,w5,w33,w214],[w128,w4,w3,w5,w33,w214],[w21,w4,w142,w3,w5,w33,w214],[w295,w2,w18,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 657 [4268005325995339051,7057224711661697792,13174950518217645875,5599150845925127139,2007227946982133172,6791480877661232091,15788453831364041499,16284929253210829023,7740891082399618155,7740287737792235184,2248248364552471482,15911988046750726822,16282402371630708412,3732670667027586828,7074577578248072141,17330644982426705709,3599554353675006509,16097258283327682399,266471824054089762,17323995314310591408,3600099037984619569,7274359953407734579,3599470899354727345,16370445983270002446,3310940808262917761,9799982516485827938,4580774340994084155,266504026625663998,17167505369782735568,2246501594022427408,3128621539116954323,13865183232578497419,1883204547930880,12156938549680791071,4549759459481746059,2593545490813016242,126595840985408223,4549745916174792864,11184321242377340338,7057352548751423923,15797396499466707446,2209203142921026062,7358737188299252643,578725896037525610,11791473702006946523,4251463141333020154,12683183105887332010,5524293495252753315,13889869653380643660,4281764320377221808,879060005982792448,7740528834434263838,2449433589079482124,13974313121645248031,2286476150932500152,16986429610829921214,18311560640263823291,18355470019065537069,5827406936771640187,3106123765213213113,12141845890716932891,3702504507017377800,2512940390825035295,13441991069617858700,2208110396077747144,1959613258323938380,14177851398144671515,1953315589445321716,2128982762906899423,10017115892339253983,13025750560628515258,17491170735660779697,3210171474893548497,2018119644589116703,7712655213935575488,17545287471734922240,2050824196583273456,2422992535571737870,2204373880267743]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w149,w166,w2,w4,w3,w5,w33,w214],[w295,w2,w4,w20,w3,w5,w33,w214],[w137,w166,w2,w4,w3,w5,w33,w214],[w295,w2,w4,w217,w3,w5,w33],[w49,w166,w2,w4,w3,w33,w214],[w210,w2,w4,w3,w5,w33,w214],[w111,w2,w17,w4,w3,w5,w33,w214],[w29,w111,w2,w4,w3,w5,w33,w214],[w111,w2,w4,w217,w3,w5,w33],[w111,w2,w4,w3,w48,w214],[w164,w2,w4,w3,w5,w33,w214],[w127,w2,w17,w4,w3,w5,w33,w214],[w29,w127,w2,w4,w3,w5,w33,w214],[w137,w152,w2,w4,w3,w5,w214],[w127,w2,w4,w217,w3,w5,w33],[w19,w2,w17,w4,w3,w33,w48,w214],[w49,w19,w2,w17,w4,w3,w33,w214],[w351,w19,w4,w3,w5,w33,w214],[w29,w19,w2,w4,w3,w33,w48,w214],[w49,w29,w19,w2,w4,w3,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 475 [16078590631197162997,796469640095795171,15981613594657758157,15875239400849607762,45655172350868655,17111543278154612,2462817132473357299,17528255099097965535,13988090548849357837,12835061562165294276,5497883566690854081,14177928723191889359,14028939473079971316,14777519063890571952,17348763829422198794,931383800981359659,1228370962912517902,16078400153990651801,17348217613655865394,17348160505204568203,4612983221426343719,13449774745537771111,18228797227897716157,12736396485752298395,16990933347904708525,16085753700542059457,10660845714931824690,17199728488858201835,3665820133485415412,13448225601047142846,3665752988387770033,13021052994231386831,57743100153158468,17812845879644925433,16554422753384421149,4818592314062532849,17497292758680730002,16070182041613765123,18290456308715488322,15891842949481515779,5527518842241528155,18288325493314134020,13092596723001474920,18243893171815699189,4614573284953111105,9168748344143931047,15742599928906135994,5524452324940046253,13811900871318948940,14998325029125455000,15144245630279164112,11275742002552119504,2794027896663056386,12031306659320934802,13914758641857526207,22814739476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w68,w19,w4,w3,w5,w33,w214],[w174,w19,w2,w4,w3,w5,w33,w214],[w137,w19,w2,w39,w4,w3,w5,w214],[w19,w2,w39,w4,w217,w3,w5,w33],[w19,w2,w4,w349,w3,w5,w33,w214],[w149,w19,w2,w4,w36,w3,w5,w214],[w149,w19,w2,w4,w217,w3,w5,w33],[w256,w19,w4,w3,w5,w33,w214],[w19,w2,w4,w36,w217,w3,w5,w33],[w19,w2,w4,w36,w3,w48,w214],[w137,w19,w2,w4,w217,w3,w5,w33],[w388,w19,w4,w3,w5,w33,w214],[w19,w2,w4,w217,w3,w33,w48],[w49,w19,w2,w4,w217,w3,w33],[w89,w2,w17,w4,w3,w5,w33,w214],[w2,w17,w4,w3,w47,w5,w48,w214],[w2,w17,w4,w3,w47,w48,w214],[w2,w350,w4,w3,w5,w33,w48,w214],[w2,w17,w61,w3,w5,w33,w48,w214],[w351,w2,w4,w3,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 321 [15046927783375724753,3665670718523910928,12761386617977508113,1006846127056690621,3311231823946495020,15788720583161864068,16099544823930752433,14617349535094929986,1012494365742047484,12757867733574094609,1307225725674132146,3312709854680709393,17591020342439842244,4818795370302534481,15875434535035935133,11259807834684758201,3312601668068674443,15909769710142545876,2364618684589013563,2364620887219093517,2306577485600467755,2484567875303227682,3313202213085174553,16118307084006304451,14099150040369899425,16921200261094111175,3313575833895580467,3313746406223392756,16117779387144448611,16086859296182806689,13481859439900954706,373227846513716155,1526152606705065659,5971543013052889941,18121369100565539762,10543735192274686687,1301849882362990859,18]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w436,w351,w4,w3,w5,w33,w214],[w351,w4,w3,w47,w5,w33,w214],[w351,w4,w3,w5,w33,w48,w214],[w49,w351,w4,w3,w5,w33,w214],[w437,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w438,w33,w48,w214],[w2,w4,w3,w353,w47,w5,w33],[w2,w4,w3,w353,w5,w33,w48],[w49,w2,w4,w3,w353,w5,w33],[w29,w2,w319,w3,w47,w5,w33,w214],[w29,w2,w319,w3,w5,w33,w48,w214],[w49,w29,w2,w319,w3,w5,w33,w214],[w89,w29,w2,w4,w3,w5,w33,w214],[w29,w2,w4,w3,w47,w5,w48,w214],[w29,w2,w4,w3,w47,w48,w214],[w2,w4,w3,w230,w5,w33,w48,w214],[w2,w4,w3,w230,w5,w33,w214],[w354,w2,w4,w3,w5,w33,w214],[w137,w76,w2,w4,w3,w5,w33,w214],[w68,w2,w4,w217,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 480 [2861952473373580321,3326408355132576034,2381448835221230113,482003337957042977,1641105887440497515,1232182845715590649,9259451994324304402,1421198567400143128,1004604129410836076,4251463174898531148,6541128154262017713,12763642321652355404,1211699115615667380,2387227155722580656,9784219799634055458,5616491297123106824,2878407052423674752,7712045792213272242,16118892912058988144,13434106826116640243,9260239943500670719,18115561310227299456,13813049954409832253,16131116657318682547,8336166980549850560,10355662131295577661,4268088891872721723,561471162861484861,14321692752045626079,13840231115837064783,12820487196628683792,2521928590791785237,3310633616885398459,13959957952048577333,13095266590905424819,13491646845012392798,13771650891221942030,6344307639042894778,12792631361279438320,5971574664320264978,49733695326959751,3144970429831513424,12949186893065674510,16672218198291636,17524567376237252715,2518127085985715501,3693501729884958189,9294519236462801951,4818603387392935951,777649997915224280]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w174,w2,w4,w20,w5,w33,w214],[w174,w2,w4,w3,w5,w33,w48,w214],[w49,w174,w2,w4,w3,w5,w33,w214],[w241,w2,w4,w3,w5,w175,w33],[w2,w4,w20,w3,w175,w33,w214],[w2,w4,w439,w3,w5,w33,w214],[w2,w4,w20,w3,w33,w440,w214],[w2,w4,w217,w3,w5,w175,w33],[w176,w2,w4,w3,w5,w33,w441],[w176,w241,w2,w4,w3,w5,w33],[w359,w2,w4,w3,w5,w33,w214],[w2,w442,w4,w3,w5,w33,w214],[w137,w195,w2,w4,w3,w5,w214],[w176,w2,w4,w217,w3,w5,w33],[w218,w176,w2,w4,w3,w5,w33],[w2,w261,w4,w3,w5,w33],[w241,w2,w4,w20,w3,w5,w33],[w137,w443,w2,w4,w3,w5,w33],[w137,w241,w2,w4,w3,w5,w33],[w241,w2,w4,w3,w5,w33,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 547 [10683676359127698500,18325955682450538505,12645257852705174829,15852779401967382001,3310172174428372997,16094726858314755862,14472191486105767762,13711448267719723722,12732776317982847721,12891554692225122752,5441677144748110531,6124907635835341704,16722180429472805744,13294635453498099121,4039509031538886675,9828938008886773896,987730722419116040,7369086038888219576,5098979441313094036,15625076645868489108,18129686584006072696,2182438505270233565,7998425600172822937,4004459492246870475,17396720439632424307,14029041703845832237,5814178531331322081,10511902029025117872,2058639539700436508,13970664900261600017,7438539464568075068,267971548982295414,14101816158509087547,17555580355925304250,16083305294196915040,12986974204845906880,16096133021304650758,15404350736051715008,9033232788807472583,5530665827664952668,1126456394497095492,1504098871567950326,1109624893030465097,4913698983147294198,17430212145449071375,10683940460896967693,17898113402543881533,2261353984941332013,16438067932993545238,17569743075570866129,16472154065654568731,15124244233863813521,12808023572356155351,10194134284623760895,10653950574220734943,3311605075193420173,18107393962751622022,1134301936545996724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w49,w241,w2,w4,w3,w5,w33],[w2,w4,w20,w3,w187,w5,w33,w214],[w2,w4,w3,w187,w5,w33,w214],[w2,w18,w4,w36,w3,w5,w48,w214],[w49,w2,w39,w4,w20,w3,w33,w214],[w2,w444,w4,w3,w5,w33,w214],[w2,w4,w3,w263,w5,w33],[w2,w18,w4,w217,w3,w5,w33,w48],[w49,w2,w39,w4,w217,w3,w5,w33],[w2,w265,w4,w3,w5,w33],[w2,w18,w4,w234,w3,w5,w33,w214],[w2,w18,w4,w142,w3,w5,w33,w214],[w2,w4,w173,w217,w5,w33],[w2,w4,w368,w3,w5,w33,w214],[w2,w4,w20,w3,w33,w445,w214],[w2,w4,w217,w3,w5,w370,w33],[w2,w4,w217,w3,w426,w5,w33],[w218,w2,w4,w3,w426,w5,w33],[w2,w4,w20,w372,w3,w5,w33,w214],[w2,w4,w372,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 452 [10222493295832519639,3410056939218484494,13815244180890598725,17428683019466440159,18127480626880290271,1347007331686271483,9226477643071010859,3984372075961823262,5619119165753129075,17744170634573808065,5408291173841344045,13045603329241779019,14246494427836057268,14404233722206138849,4466656195053882876,13898062468141342687,2298584460358344303,17520374521506168000,14699875486326842925,17781659246280105869,1116402226883851821,16793771160032789993,11669515889290571712,1147926488751219935,9349613636757164278,4953419591418385631,9231255196043964848,1086739636100063004,14822713349562432620,15847953727319887286,16202601483645017021,12442561405979991617,15834053472592637036,1957679022031953708,2169691705376119851,2017730302468426507,3255289012428698423,4277045510628260667,5204818794545209133,9291912283398593308,796486347096079795,2025508982451824395,14729985594597550760,12424141673505438675,12950671033243232107,14081538079683620873,15050807919550131262,481901012965157681,411271590114757717,17487807034609032984,5412283376166729517,126294311158684700,3971131758724071600,12715981299997555]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w149,w200,w2,w4,w3,w5,w33,w214],[w149,w256,w2,w4,w36,w3,w5,w214],[w149,w369,w2,w4,w36,w3,w5,w214],[w2,w319,w4,w267,w3,w5,w33,w214],[w369,w2,w319,w4,w3,w5,w33,w214],[w2,w319,w4,w20,w3,w33,w48,w214],[w49,w2,w319,w4,w20,w3,w33,w214],[w2,w319,w4,w3,w427,w5,w33,w214],[w137,w50,w2,w319,w4,w3,w5,w214],[w138,w2,w319,w4,w3,w5,w33,w214],[w2,w319,w4,w3,w47,w48,w214],[w2,w319,w4,w234,w3,w5,w33,w214],[w2,w319,w4,w142,w3,w5,w33,w214],[w256,w378,w2,w4,w3,w5,w33,w214],[w256,w2,w4,w3,w5,w376,w33,w214],[w256,w2,w4,w36,w217,w3,w5,w33],[w256,w2,w4,w36,w3,w5,w48,w214],[w137,w200,w2,w4,w3,w5,w33,w214],[w256,w2,w4,w217,w3,w5,w33],[w256,w2,w4,w3,w5,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 195 [3312398768558628845,4399452547885009751,16085013847386193863,8277412913526636068,8484719287820728073,13082709440273970251,5552370699411476718,13527682252440712625,13498902149046466911,16135266854153843423,18105807267591861712,16077002395539132639,12687609510987347920,15182116963722986164,18095222643703814432,3247682251727671734,2536216221297419551,2450856277114884044,10164046175295718111,16124907516000531101,12771115725021581620,10020821719411952408,17658047284300287473,2461]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w49,w200,w2,w4,w3,w33,w214],[w2,w4,w20,w3,w377,w5,w33,w214],[w378,w2,w4,w3,w5,w376,w33,w214],[w378,w369,w2,w4,w3,w5,w33,w214],[w378,w2,w4,w36,w3,w5,w48,w214],[w378,w2,w4,w3,w5,w33,w48,w214],[w49,w378,w2,w4,w3,w5,w33,w214],[w137,w2,w4,w36,w217,w5,w33],[w266,w2,w4,w3,w5,w33,w214],[w2,w4,w267,w217,w3,w5,w33,w214],[w2,w4,w267,w217,w3,w5,w33],[w218,w2,w4,w267,w3,w5,w33],[w2,w4,w267,w3,w48,w214],[w2,w4,w20,w36,w3,w5,w178,w214],[w2,w4,w20,w234,w3,w5,w33,w214],[w2,w4,w20,w217,w3,w5,w33,w178],[w218,w2,w4,w20,w3,w5,w33,w178],[w2,w4,w20,w3,w33,w48,w214],[w2,w4,w20,w3,w376,w33,w214],[w2,w4,w234,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 351 [10492558051719090913,7738307254571623409,3311184293046209360,50863126360296439,16099555805303421700,12823659987427655810,9493796666217805023,15585557377964133179,13171569717473316342,7052845553602912277,13020413488313819141,15182392788570016836,15117796483156093724,10506080091519438108,3706677159299023583,1742316689303665879,3708352212011902643,13605881090320809159,13604464640750910662,4383898943924026582,891977068586644429,8357307740262217231,3295433277516610495,13168262699721757633,3247888500895439803,17504282064137818833,13362989039380817965,16085798003305853435,13530777141987187664,13495086807311694637,12822552018417351455,12734060085104103725,3310650180900876416,6201184884321607544,13294934554088705820,613283160826386368,13884793263741974656,3110926900055871921,12881795459681125041,12733703028981104816,150246480905552]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w2,w4,w217,w3,w5,w376,w33],[w369,w446,w4,w36,w3,w5,w33,w214],[w369,w374,w4,w36,w3,w5,w33,w214],[w268,w4,w20,w3,w5,w33,w214],[w2,w4,w20,w142,w3,w5,w33,w214],[w369,w2,w4,w36,w3,w5,w48,w214],[w369,w2,w4,w36,w3,w5,w33,w447],[w369,w2,w4,w36,w3,w448,w5,w33],[w2,w4,w20,w333,w3,w5,w33],[w369,w380,w2,w4,w3,w5,w33,w214],[w369,w2,w4,w20,w36,w3,w33,w214],[w137,w177,w2,w4,w20,w3,w5,w214],[w369,w2,w4,w36,w217,w3,w5,w33],[w218,w369,w2,w4,w36,w3,w5,w33],[w268,w2,w4,w3,w5,w33,w214],[w268,w4,w3,w5,w33,w214],[w137,w177,w2,w4,w3,w5,w214],[w369,w2,w4,w217,w3,w5,w33,w214],[w369,w2,w4,w217,w3,w5,w33],[w218,w369,w2,w4,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 429 [592240084457872264,9839723515124321032,5908086884286488539,11323861301878030555,5617592609186714671,11029391216080714211,4849804155280343521,1563049628686147345,1257332524092763929,12118623109891239409,18064799030515671745,4962880961390108518,17347642424680607508,17407221422140618417,16113311037707792295,16084339923838956612,4624623007902438256,17807070688374018271,13200317755546347277,17995748142807646143,17807228509013217072,15038536695565715757,10070553965933112825,17475392700552288536,18212698335744631885,15245493231657606993,4566914457707798313,17090110228819702775,3110805508455586797,3393514095844471673,9435482515119288087,17373061024506151665,13182555021922201970,8005200122435789083,13094521261661254395,8284423685422636949,10583342257070781873,10583321647507910133,12780050388022817527,1287021634619267861,14988474124530160073,17518471335429036882,3419137046931149901,17889669687948397775,7380492945574306893,13865400431569237964,16126329490299894668,14703755748068015172,10583284298468892430,3455091866603564857,17730446604461339583,23555953140228082,13026603781309468475,12952123773858066435,2040358491873523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w380,w2,w4,w36,w3,w5,w48,w214],[w2,w4,w20,w36,w217,w5,w33,w214],[w2,w4,w20,w36,w217,w5,w33],[w2,w4,w20,w36,w3,w5,w48,w214],[w2,w4,w20,w36,w3,w48,w214],[w2,w4,w20,w3,w135,w33,w214],[w137,w2,w4,w20,w3,w48,w214],[w2,w4,w20,w217,w3,w33,w48,w214],[w49,w2,w4,w20,w217,w3,w33,w214],[w2,w4,w20,w217,w3,w5,w33,w48],[w2,w4,w20,w217,w3,w33,w48],[w49,w2,w4,w20,w217,w3,w33],[w49,w2,w4,w36,w217,w3,w5,w33],[w218,w2,w4,w20,w3,w33,w48],[w218,w49,w2,w4,w20,w3,w33],[w270,w2,w4,w3,w5,w33,w214],[w2,w61,w4,w20,w3,w33,w48,w214],[w270,w2,w4,w36,w3,w5,w48,w214],[w270,w2,w4,w36,w3,w5,w214],[w270,w2,w4,w3,w5,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 397 [13391976996366973727,9812769508370021050,44312219759686879,12370091087583740639,11591041878275295,3314443578443166182,17875099531938783177,10456937331785129905,15083926365656813884,17871083824169827202,12808739321303509293,6132636813979926961,15064852031310928896,3244843635358569170,12715974477473837,761916917101230216,15788684361121270575,18216146283926360799,16073432799783477203,16091920883171364498,17533884561987781762,14496523446848481458,12748779808009011080,13602672754301075683,13651219490141945859,4562692797189898723,3416052825994949558,12896169631886901412,3437082702517340975,13544364090046068875,12684530252390856207,17411724716908962035,17561293495500947299,13118704243373903715,7203014499041865731,4543675678474582843,14682476814080379671,1025413699670946747,14102115997971091456,4284957539494521979,4268097108956649787,12895110714034157753,17757526402330370783,18286203616351983718,12950279809215101270,11736257484615092403,4290691549683658233,17920137632495022585,14636444550092143149,18204358599251803165,12825568800540413997,18095455803639964383,356182]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w2,w4,w20,w234,w3,w33,w48,w214],[w2,w4,w3,w449,w5,w33,w214],[w2,w4,w20,w3,w5,w326,w33],[w2,w4,w20,w3,w5,w33,w450,w214],[w429,w2,w4,w20,w3,w5,w33,w214],[w2,w4,w20,w3,w33,w334,w214],[w2,w4,w20,w335,w3,w5,w33,w214],[w2,w4,w335,w3,w5,w33,w214],[w2,w4,w20,w451,w3,w5,w33,w214],[w137,w452,w2,w4,w3,w5,w33],[w2,w4,w217,w3,w5,w135,w33],[w140,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w427,w5,w33,w214],[w2,w4,w217,w3,w427,w5,w33],[w218,w2,w4,w3,w427,w5,w33],[w137,w50,w2,w4,w217,w3,w5,w214],[w137,w2,w4,w217,w3,w5,w48],[w137,w50,w2,w4,w217,w3,w5],[w218,w137,w50,w2,w4,w3,w5],[w137,w453,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 451 [14994759483533495051,9913180531200674802,9837366269190649931,8091979777385761536,6930470114640369459,8133344756771023899,826163630875652530,12733681196484826891,8529565978874311152,1113797701764861979,4930434557165828499,536405976951651339,3527762422736564464,1350375822563801135,3528622238271549227,3443945247586601007,558639915086852344,4048515557343638379,3400484706048749815,11344767009153822968,17858880825115738395,12958049228115287905,2181949840959471551,1142537836849022013,2034979973063835064,13147834387272502704,12297093832584666221,612756971432116379,13464542838275651456,968098825826031747,13635992259929273143,7451042679408494259,13433038582617387115,12451806521267239347,13650365350654487823,15489768893118770998,866573952035837683,1080871266863724208,17754614005699375285,779400682909903570,12143504876208947328,16203878605554567168,13672155460736406002,14456567819333868572,16132735193983414721,3446082528464797602,17064980320173339085,2081504357462118301,815368257079148572,537101983991]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w137,w336,w2,w4,w3,w5,w214],[w454,w388,w4,w3,w5,w33,w214],[w455,w388,w4,w3,w5,w33,w214],[w388,w4,w3,w5,w33,w48,w214],[w49,w388,w4,w3,w5,w33,w214],[w388,w4,w3,w421,w5,w33,w214],[w321,w23,w4,w3,w5,w33,w214],[w321,w388,w4,w3,w5,w33,w214],[w456,w2,w4,w3,w5,w33,w214],[w2,w4,w88,w3,w33,w48,w214],[w321,w2,w4,w3,w457,w5,w214],[w456,w2,w4,w3,w457,w5,w214],[w458,w2,w4,w3,w457,w5,w214],[w321,w2,w4,w88,w3,w33,w214],[w2,w4,w3,w459,w5,w33,w48],[w49,w2,w4,w3,w459,w5,w33],[w98,w2,w4,w3,w5,w326,w33],[w460,w2,w4,w3,w5,w33,w214],[w390,w2,w4,w3,w47,w5,w33,w214],[w390,w2,w4,w3,w5,w33,w48,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 619 [12761470078823775549,9032913876848958325,2403615787791667919,13916733952671613084,16329162803888888779,5156237659415058,3007485557245525028,10814869098058555678,588778290376579013,15875566940095809541,13569946404761459541,6247964930636514748,1246459926056097326,1302124360975584827,1825388684696903744,25634157356995942,12731870807565140068,6586019734765515621,413243456851326390,3683470973792683328,1361594890882774361,945421733904206610,3706464877756337421,1768103839007904295,4364406405252387345,1421026971970247825,7205831018393527839,7390884155608163840,12926340715497088662,16222564001777787244,2459284397232682594,7376903061648843025,17755835607497552369,7093415044056501773,7002437650233954849,17735006653760562688,11686463378273232481,7424187183264727170,12266575901944904551,12683190642481439274,12068070758886146995,4272855748791994987,8429004708344736315,8211966908083675037,17805950830310246175,17975961716249267057,14337616186052480113,17806964035643565855,379626954106777969,446807223705475536,16203782660608439920,7833672242382632549,6152395238608886558,7295959567]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w49,w390,w2,w4,w3,w5,w33,w214],[w138,w2,w4,w217,w3,w5,w33,w214],[w2,w4,w217,w3,w47,w48,w214],[w2,w4,w234,w217,w3,w5,w33,w214],[w2,w4,w234,w217,w5,w33,w214],[w2,w4,w142,w217,w3,w5,w33,w214],[w390,w2,w4,w217,w3,w47,w5,w33],[w390,w2,w4,w217,w3,w5,w33,w48],[w49,w390,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w461,w5,w33],[w462,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w5,w463,w33],[w2,w4,w464,w217,w3,w5,w33],[w89,w2,w4,w217,w3,w5,w33],[w138,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w47,w5,w48],[w2,w4,w217,w3,w47,w48],[w2,w61,w4,w217,w3,w5,w33,w48],[w2,w4,w234,w217,w3,w5,w33,w48],[w2,w4,w234,w217,w3,w5,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 519 [7207695504944472309,17349892700680274871,17202064884014721837,13545626029656883124,6195569582486698987,3111410661007801339,1133758523222260731,17004461808759357684,8445230201791445739,12402821150296475443,18425689739102386427,6128004891500737473,2283252151786142600,17812704866208321452,7666167664991786736,17742825667032904207,7450090012431706656,7689439242912349382,13141751036939496975,11826227504969791353,8337852205220918272,6187218725996226999,15842369207722747613,15781980728797902863,7380853790307561648,2188855938128796587,4455129253788103967,13972042927713406054,13291932360945426684,18214366510661625459,13652212845073124433,1124548890363879168,11226519057357976376,12889211633217942815,12684034029440064423,13164025794190062454,17779297363054473229,15841889838283189073,14766137606145804027,15842480462019419067,15833490514591468748,15842327572597680859,18356600319702696415,13527465256311319447,13685246494977277931,13816686228230615775,13671745594895052283,1075159282304081851,14770587401344237004,13518449266228757215,7636902908867247727,18050704294007596047,11534527521952955181,4993926548924566968,9083183758826244746,9982247463211900403,8302137975342113503,10096792978411192458,12160649150060856031,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w2,w4,w234,w217,w5,w33,w48],[w2,w4,w234,w217,w5,w33],[w91,w2,w4,w217,w5,w33,w48],[w2,w4,w3,w232,w5,w33],[w2,w4,w142,w217,w3,w5,w33],[w2,w4,w217,w3,w47,w5,w33],[w2,w4,w217,w3,w5,w33,w48],[w218,w138,w2,w4,w3,w5,w33],[w218,w2,w4,w3,w47,w48],[w218,w2,w4,w234,w3,w5,w33],[w337,w2,w4,w3,w5,w33],[w218,w2,w4,w142,w3,w5,w33],[w395,w4,w3,w47,w5,w33,w214],[w395,w4,w3,w5,w33,w48,w214],[w49,w395,w4,w3,w5,w33,w214],[w2,w4,w465,w3,w33,w48,w214],[w466,w2,w4,w3,w47,w48,w214],[w2,w4,w467,w3,w5,w33,w214],[w466,w2,w4,w234,w5,w33,w214],[w468,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 726 [13798088802078422506,12320450595563371964,12311621795973880827,3312973867500717818,13464541194733206044,9494396717158575789,13260618172252158203,14042218735505563533,15842405845259001652,13672294843626507768,6380961494210359231,588321092527599237,13449612905631120136,11389034426495810477,16122234942813666922,14689577352127490420,7163503933549334012,1099153928943035958,4026463498739133944,2018105274874184415,15813052051215945500,17361869173454385371,1139676534670088988,7712048891188328116,11559340249317425344,12145569176799337275,8937402497383272222,579380655358961532,11797983700547459848,879060006472528067,7710257902000996459,17777413125107810315,17925134709490150259,16986274554988867339,16567439789200109237,13505449477724159665,1089514779295280059,1133594206452579254,13514227093864168438,4332323087853508076,17534196012516602716,795735602472977345,5497863050162623744,5845492403453162781,15372277480872040428,14200657891975886017,5484623609136419316,17730423320450780189,17374700359820316433,5616286780050562912,6191343333281963830,3874205034978854159,3311657678907363575,2035362320107265948,12685244990776000526,8354371586249633872,2387203138700513052,11199052253166481515,17657377409982991189,1517917018005023789,362636576423969362,16504379457423084376,12541945872362328881,2186978359078268933,5828697045517816627,8973564199923157845,9799983401255648401,13528460044185071931,13498729249509342907,6607838090336361403,16986376925859266485,6608394444292733931,9836619334904701151,3108341710895179,795823348766699605,3160703654919534677,5425495794842156302,6126777873030395195,12818290715468709232,4031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w2,w4,w219,w3,w5,w33,w214],[w89,w2,w4,w3,w48,w214],[w274,w2,w4,w3,w5,w33,w214],[w138,w2,w4,w3,w48,w214],[w2,w61,w4,w3,w47,w48,w214],[w2,w4,w234,w3,w47,w48,w214],[w91,w2,w4,w3,w47,w48,w214],[w249,w2,w4,w3,w5,w33,w48,w214],[w250,w2,w61,w4,w3,w5,w33,w48],[w250,w2,w4,w3,w5,w33,w48],[w2,w61,w4,w234,w3,w5,w33,w214],[w392,w2,w4,w3,w5,w33,w48,w214],[w312,w2,w4,w234,w3,w5,w33,w214],[w391,w2,w4,w234,w3,w5,w33,w214],[w2,w350,w4,w234,w3,w5,w33,w214],[w392,w2,w4,w234,w3,w5,w33,w214],[w2,w4,w469,w234,w3,w5,w33,w214],[w470,w2,w4,w234,w3,w5,w33,w214],[w396,w4,w3,w5,w33,w48,w214],[w2,w4,w3,w397,w5,w33,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 505 [15185243752017108941,14785877077191022844,13559763108277049183,15072188737596998367,12889246280933618364,14640600053557542102,13596872074112781291,17200670972309392156,16095560620252592378,3312488647624618066,12257424805949217788,870864575713504027,15063462320774886577,14064967855943819472,13889395991880207376,12758929601993694192,12741492360284863669,5833766533515164597,13095956836683307963,16120619609303514364,18312444371892156434,2241998707431791393,13527883006577992434,13528302813946182581,3111420800720944316,13313449614439461599,12820364670822769403,6128866521972322750,13919832582481072863,6824621373377958136,5971576490875409119,18139186187344778738,1971782775275184123,2216247915855917791,5971507141838549483,13101780262057802673,1109566402870048081,8069137694136684789,18137503940365563324,7349802903275568102,17418722605732182811,10140904960217021741,13524797536694156172,13514508633197898587,13532009624191572923,18139292722404219829,16104022916298272598,3312490843929967890,5742669500859152541,2232568453367321311,8045397141364637623,18114034531943514042,13088268799734138399,18107798583025946111,15933448840585404340,13977434775966746875,3312592931986854623,6102524282939826171,16073833240740100168,17632088279619907778,16089335266168249645,2257214006379197122,8962088626839354236,9246033161065140409,3311565573670328331,11686463371804890493,7424187183264727170,13464543034292755303,163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w253,w2,w4,w142,w3,w5,w33,w214],[w253,w4,w142,w3,w5,w33,w214],[w403,w2,w4,w148,w3,w5,w33,w214],[w394,w4,w142,w3,w5,w33,w214],[w2,w123,w4,w142,w3,w5,w33,w214],[w399,w2,w4,w148,w3,w5,w33,w214],[w2,w4,w280,w142,w3,w5,w33,w214],[w2,w4,w280,w142,w3,w5,w33],[w282,w2,w4,w142,w3,w5,w33],[w401,w2,w4,w148,w3,w5,w33,w214],[w338,w2,w4,w3,w5,w33],[w2,w4,w339,w3,w5,w33,w214],[w2,w4,w340,w3,w5,w33,w214],[w471,w2,w4,w451,w3,w5,w33,w214],[w2,w4,w341,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 436) (nx := stop_x_6) (decHints stop_P 394 [15937672966408493867,17357350964215021327,17811518058295979309,12880489212341587501,17501796936006570160,6786344873208266285,795933503666708235,1120442128535838617,17920325729107753157,10092234699018575405,15933684873111084844,3314052151040151030,3088112262416883630,15429277545213665997,6907355667242094391,3255523052575749623,2084619022210355935,17923731541223673332,11880474429061016141,18306556016595906035,3899904169425035116,16131099983234404107,13660789702724023010,3314388601865645565,17500831981701655794,1221584902209613297,8213929872156515086,18283969209047315743,1076628659708960593,17365053128517319951,17577817000170087135,16009732690298139632,16104043234651725820,6689623059263961040,1113505383030948597,18234854597511041265,14253037316663639597,6302766428596543317,1292849048539022828,1292848730972998863,14758116539282869455,1295561015467767125,17730410003468197804,13915935845999755025,3310903475055949150,5887787233480809250,3708245475995988677,12766328489002447031,15873856853582687730,57813471014357821,17859472094408439767,16113173515705716720,3443872304888592548,12881969349499162111,16263662496237955858,15050885978588990272,795783631189268983,8290876592205663020,18211625266214539063,3526795364807937840,3855]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)))) ++ (((stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15)) ++ ((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19))) ++ ((stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22)) ++ ((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ stop_d_7_26)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15)) (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19))) (LevelN_append (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22)) (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 stop_l_7_26)))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 535 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w307,w2,w4,w3,w5,w33,w214],[w13,w2,w4,w3,w5,w33,w214],[w108,w2,w4,w3,w5,w33,w214],[w7,w2,w4,w3,w5,w189,w33,w214],[w14,w7,w2,w4,w3,w5,w33,w214],[w14,w2,w4,w3,w5,w33,w214],[w204,w7,w2,w4,w3,w5,w33],[w204,w2,w4,w3,w5,w33],[w7,w10,w4,w3,w5,w33,w214],[w7,w19,w4,w3,w5,w33,w214],[w29,w7,w2,w3,w5,w33,w214],[w7,w2,w4,w20,w3,w5,w33,w214],[w137,w7,w2,w4,w3,w5,w33,w214],[w7,w2,w4,w217,w3,w5,w33],[w7,w2,w4,w3,w47,w5,w33,w214],[w7,w2,w4,w3,w5,w33,w48,w214],[w49,w7,w2,w4,w3,w5,w33,w214],[w307,w10,w2,w4,w3,w5,w33,w214],[w220,w2,w4,w3,w5,w33,w214],[w215,w10,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1596 [942396091157426176,14550319889555132625,8889107595956340509,1891266803784605790,2288420419099251679,2008797277143413500,14554673855656957247,12694287254395596806,12876922389778148100,4918410473227400194,4847499506816926940,810383085077480244,17434263132477267758,17434263132498165535,17311801924690849567,2159441752819425428,17433543967113891700,13879039913107603806,17086332910497252361,6662023498548321737,16232271151874296257,13915731886588662162,11261748518748527689,11260296809062091201,10862993570679331908,4702281219888158991,6562801360986510353,1202759115690360305,17371542310024794028,13020668146243153677,3116847259903404818,12759054003309587275,13020202366185707793,5425477777944679092,3682001319129776427,1230627570144317804,2664654461436976916,17371528440579075089,4918287132949287172,12876155353282843825,73249544976667825,12953409451391704892,3547182230394407960,1951207564970235820,1436893546246566111,1289185156134539697,17615535784244560308,17646775814285882486,9286319029041677449,12401525451255820611,2176864676059675167,4137783937304630244,17384251083735506484,4694150769814880548,17501906464319677689,4486116938261652469,10685093862806459457,14347964574006843377,14365486411547002693,9507912267080096885,1005501063618228963,4760095964497835087,521842408880554511,11494581228472253940,13020161280657266428,12745951882215687351,3176193594671105975,11223459090515563201,16698590079965553631,17369868262350238896,1317089524982092326,8863620301441154546,11462192130236212078,15081162393245333790,14538533363837614528,949993375610675449,11348821167165083857,12806479787882574819,14538304668891920836,644311801537622457,17999132768025311513,1989493462841188109,11246020006375967132,17553982542142086171,10560678957539255236,3315405975149610467,5457800780625129515,765521563029331982,16332090687069090366,3815814667010321109,15476280210759975903,9156171054933527258,10732098666313629973,13142593451920114369,1923600053112083178,1153689731359486575,4685063348556575147,12362815352945631307,1522110021440154419,1480353688449223661,17356618636905684756,12804025387162316807,3315212740417290257,6073303472205575604,17294385568973407565,14996707451785397789,3472468325010316804,14358711776496088094,9292209221267643909,17600618112993244404,231306335636129341,16413155480387777251,14251292698127638017,9177779441907451334,11199212290246126582,1257663141407427596,12889649653315580180,11173652436642019605,11212574142973921359,12766468180300990705,12770232655850412825,1852807966881827652,1266629808997644561,1991990186384063624,4733717882865388299,1970076282201945371,1727066512647639727,18296427401813204829,8349545203070726585,12766437266578079005,4935935252503904210,13807837563140224027,17301429607059701233,13914320857457581355,1547251586665202486,1004602757699867020,665952208159027583,6659719059040180657,572999151676832571,1495710477072028385,1086708586702270237,1661670968200327447,5717387833132314847,1327899618644436,13912396337144403890,12683762810834361291,1302123102770766311,4540191382525055506,554525572941877786,3349318555890580270,8884330254037616562,12835888005251211819,8895227404924756520,17501644500777691058,16694979242569636157,18397174773279783754,14324502180761165627,17442673090806602454,3318908042303592765,1309055706510179346,1302140755248294338,12339345942555339442,2461976594376367660,25]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w215,w2,w4,w3,w5,w33,w214],[w286,w2,w4,w3,w5,w33,w214],[w10,w19,w4,w3,w5,w33,w214],[w10,w2,w18,w4,w3,w5,w33,w214],[w149,w10,w2,w4,w3,w5,w33,w214],[w10,w2,w4,w20,w3,w5,w33,w214],[w137,w10,w2,w4,w3,w5,w33,w214],[w10,w2,w4,w217,w3,w5,w33],[w10,w2,w4,w3,w47,w5,w33,w214],[w10,w2,w4,w3,w5,w33,w48,w214],[w49,w10,w2,w4,w3,w5,w33,w214],[w307,w10,w4,w3,w5,w33,w214],[w220,w10,w4,w3,w5,w33,w214],[w215,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w5,w316,w33,w214],[w286,w10,w4,w3,w5,w33,w214],[w324,w10,w4,w3,w5,w33,w214],[w221,w10,w4,w3,w5,w33,w214],[w10,w18,w4,w3,w5,w33,w214],[w149,w10,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1688 [5448312783700180139,4328560541379441724,12335617480225267417,3218713303332219571,12333868316152177196,12333866979888562091,11284263344914834076,10528046770170740831,3078969596652426738,170762486975689137,2459742485559257890,12826817073017827915,3382449108754285090,3617268093927021598,17356835776434128674,16321592743851666991,5113678278155770645,12761826826096080751,2174146263567637265,3742775020920507661,15051804984562624962,3278370604882907840,4735457800669631459,16076472990261455916,5400113009953471891,14259252106484259785,17999089028159881769,17479062939874073690,17415734463361628189,1225082701445198149,8872415226160554276,16076921449268071243,12766369134711413651,16695601568908439826,1458935468782583809,1360222425139909695,8725919421942087152,554359998905398065,2473079748865162270,5959023979671571396,1288165402496740139,8863210748797195291,17705251432321207115,8893577288832355142,13093564331128258590,14219770780069880565,4472021386596875158,949182185404567084,1306657608440687659,1021224212316729874,14030282800434457643,2386393965537526450,34629875347401505,771024527868100609,12893168366640955408,14248470627004129970,14461817831738256331,12804222544324004811,1580802916119674897,2653220866636850610,3135032015043485733,2162381262380642907,3882155907404738057,17447649683836564110,3675819387495024957,16358168286744228611,4463968284583365874,3463233149225612090,13471920595069790003,1852876808242067855,2576358882113710955,10474016013539807521,14535009019846462619,13019643643630631344,13380961742011677106,1362815641965402898,13470417247140295803,17949574850355990939,9004094806200684972,2157427679042845052,17660190005247679264,5963419205979900774,11483471498444911117,11520163628108994702,15132621463706951451,15451658270499900191,14207778558633423567,8885555154410001074,17922536370732726196,12464017467875897532,17130662961062406337,13599845905428795937,2002906850450911921,11174191395820043131,4268106713123618769,4328324607186809777,13946334205220614417,13026397194260960452,2157531051574215603,1104808649830765032,15274701264740373783,12834831575691497757,1351409828055942151,12961249508990393775,13677278424781309715,2391040938185073639,12961114698410826383,8863620297561981462,18165568859394531502,8872627513155425985,3372952178349552304,2461414967290613538,2861794722021225439,16081839213105917563,12572651248729074355,6493623932036442036,12514778628425687519,4687733107421178988,16090996291074292636,4466888991613779891,13960202964964614889,17558192130202263451,13326885971662683197,2157807112507013810,17486120070715797978,8952586244225932520,12876318673823451548,2966398667705666234,7718595480684638687,17920349662751881906,16117163815504812829,3192526155515925203,799919225919758894,4465233416725733643,804441197830167373,3179016606860828427,1021329891992404523,2480707080114868401,2464087411903962610,2504605783580791775,144725572314102562,18001977456055165618,15267129335558061085,15942169982204583468,17429773943386056946,17392382524577153053,8573096529732296566,9366293015565091295,2072182623013632031,17718250653699335135,3517838533259688989,8206481541614237491,8606891120515296375,2392036903445317564,13969921048684213025,4527207383897988887,10479027646315807294,3018501508602359036,16073878628706934569,3690469234186982353,3328920172695630370,18154610762494124587,14861300576427045410,3327754556017615651,2171547710315217887,18189190540064259180,15122839274734645987,18320072439494417910,12831023477785105891,17422160731758854631,555204358392843837,4904674745693176942,8160309170349994975,8885388722035569476,17086078497231189086,7853186827391286769,4778965465902677100,17706118942653971388,16695373643064348189,3387243169322325840,10352682584571084550,7961075880451241311,7807928232032266164,105303946648405]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w10,w319,w4,w3,w5,w33,w214],[w10,w4,w20,w3,w5,w33,w214],[w137,w10,w4,w3,w5,w33,w214],[w10,w4,w217,w3,w5,w33,w214],[w10,w4,w217,w3,w5,w33],[w218,w10,w4,w3,w5,w33],[w10,w4,w3,w47,w5,w33,w214],[w10,w4,w3,w5,w33,w48,w214],[w49,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w421,w5,w33,w214],[w321,w10,w4,w3,w5,w33,w214],[w10,w4,w3,w5,w33,w214],[w2,w4,w3,w433,w5,w33,w214],[w2,w4,w3,w342,w5,w33],[w0,w2,w4,w3,w47,w5,w33,w214],[w0,w2,w4,w3,w5,w33,w48,w214],[w49,w0,w2,w4,w3,w5,w33,w214],[w21,w18,w4,w3,w5,w33,w214],[w149,w21,w4,w3,w5,w33,w214],[w21,w4,w20,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1371 [3693769398231181175,16099539578623041011,1005943049139649473,8608032889254436779,14373234325951313916,16388171342160296767,3323078057385658291,4320041994181403103,12745963960386314334,1302123179010992898,16175522519648840370,16275747235587551263,16108285099484519926,4229912977124225028,16199234493736944863,2157749916865257241,351188047255363566,5976804108900703735,3324575993737916,10113889383481847931,17705041976588623707,527857215801941789,17463592326428368686,167245742805951226,2158732261851072510,6409149481781409135,3687097009239381429,2886567332051890867,2513979615981913055,3475618356332572672,8603976899379802158,424286156937983847,18154537516122370527,8278587477316542797,1091755531794805216,1143954021682503464,17717274627889640240,3824928201637216026,12817019353830404254,2918102502356639527,17294631805868060640,13587196708509769560,206904013476532457,17994609023993647634,6591980407014255901,13166673025977267892,17396169076444624565,1183158030085877277,2159112867770227563,7781971639518998431,8481293195455686849,207079056246759259,11211071054599326741,6493619469093395355,836295109780639485,14114224186188750603,4485011761959615999,206932839969981151,16752579128398569255,6862914133510921713,17850093519079405653,16275954206455971357,3480711660571766973,3240462106353730783,17331243207456588511,13258647834707603229,5777549964049657333,5816619648807909573,3834096988006928565,2715721095060374901,13077111417021909185,16108255480740399303,6007674739391992612,2656975093568343127,1040602689017953046,17676938397292235249,2178490004573117469,4275601726342804401,13754520012705817055,6909048751622321587,17680835130389558197,1217396369732483928,7787851713220008789,8585232028561535795,16073841708869815058,8359208014369928931,795755834993258679,3747522020974130881,541080601378912030,17428763453083922609,10542346973474943848,1202803298350861175,5943561230478467851,8450858842454342770,3312245459626951943,14083287516286776657,12799004976339702518,17679920333728904629,5978078538311658525,5977779485307263852,2159013551893607139,6581266615805302031,16335092078955651955,8871583354833658560,3458971222052823966,16396634506778320432,12745963063969848837,3077052296275344050,21196396621902507,3170581477549016240,10032960109558115371,12946495338570827969,1962468907446639290,16419576560096599723,1359919306303299075,1391042818894540280,54256392209406827,13937240828219404395,11211348118650689203,1359976496564472987,13380961650056677048,13164139387277739698,17949574850238561049,14394041202676076906,1359835852040091783,1019185206026524807,3310629568412080136,3311791129656854721,1346877114666174609,10486640540907997227,12914020510287337135,4277595971050721361,16073644123193621388,1418637952908768513,4277431267509764507,1419677064711354561,13309636305269504971,3310659974393545651,2178353791144573857,4912094857070416145,4552606489552896736,4895892453061816756,5617190000174686272,416534875910300755,3598854523121960030,10444726668193111835,5360121571831254811,11976442519472046778,11529217442463750980,7129271742069187396,7130018870909401723,12155355995511481082,13699671881949575354,3076768474044533672,12324868606917323563,3076710247092105772,121808161604285099,12836067157132648222,12920258010991505912,12817433291409002155,2256916879381601793,104088991837683]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w137,w21,w4,w3,w5,w33,w214],[w21,w4,w217,w3,w5,w33],[w21,w4,w3,w47,w5,w33,w214],[w21,w4,w3,w5,w33,w48,w214],[w49,w21,w4,w3,w5,w33,w214],[w472,w2,w4,w3,w5,w33,w214],[w295,w2,w4,w3,w5,w33,w214],[w111,w2,w4,w3,w5,w33,w214],[w127,w2,w4,w3,w5,w33,w214],[w19,w2,w17,w4,w3,w5,w33,w214],[w29,w19,w2,w4,w3,w5,w33,w214],[w19,w2,w39,w4,w3,w5,w33,w214],[w149,w19,w2,w4,w3,w5,w33,w214],[w19,w2,w4,w36,w3,w5,w33,w214],[w19,w2,w4,w3,w5,w33,w99,w214],[w137,w19,w2,w4,w3,w5,w33,w214],[w98,w38,w2,w4,w3,w5,w33,w214],[w19,w2,w4,w217,w3,w5,w33],[w19,w2,w4,w3,w33,w48,w214],[w49,w19,w2,w4,w3,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1802 [16153039808696918706,10023783210388424886,15232129252163265247,17437971842562131156,142461658449703425,10234624079026057826,7266596342278437515,424193663256810710,9036427011443340254,13808649955526532614,11172475865825299959,12738917198115401502,12738907401295083954,3598911228900651209,7724219179579934388,14535007942284897051,482204977116852416,7724219181527072287,17993772456105437979,10055301683259150893,878423726710961935,15145034563991484851,11172318635913612171,15550886068022414491,15815795110541914607,3133658337931590909,16725943494899126234,9519354557199253937,16076592586916136096,14073177880227710242,13405212977825090472,6736396178637049985,12806779585269182904,12517693320534536637,9014983555619600143,10061803261645013884,1102380231906162447,5237751253733388983,8380627917394393274,5515695483959085963,14251597833630921611,14466097530983740340,14343807534812328180,3598907930432916644,13966711634307783483,12949576120561546436,15256572156863270385,10055195590054935537,1967030914763514298,3144281019785170059,5351413270765129434,13424002035066642868,5351530050560338852,3433483762036680239,12285338622481936038,13450199181346883764,10062948946130695880,12875825568543509418,10037297275703324066,13410465747424557236,11725695584242485425,3125218828082623703,16095003184788873247,2314570872418084737,2245650253187510303,17438485644714347424,17380199188735803137,4587632088332951315,12992306801661830353,3665733881805977778,17922791223736487205,14671501468076201037,13926190738510201243,10022535430102123459,14054779627593504527,12738907362074467120,11212569557334686137,11172475254857243404,12745408706444623771,16108236295771467257,13369933374120727440,10056849246104109257,11172318670589901195,13369808229242706702,12736401545575319985,11724209821443747241,13022804334124854667,6115759694204680776,12669111921901538067,10037531995332999820,2085549776013839411,13928645123974152524,1087354656020066548,13434506838152121847,16100633533144679624,1008299301162319154,2128982763136725321,5616465595904904268,301162663250538853,13410497794076920908,5515532183153455537,14167227387835447884,5448310796982009865,3665686675123379275,7801727662129421816,3142434142231293030,135006774135368604,11817304272917905192,11284276539054398498,11250727013816573037,2314889988208254734,16335158110800845787,15790229157590200864,14614800031302595090,3009729160918605301,2520891951057871360,9195267172753298655,14996408600742542883,16078585887209956013,11363867847490925634,4950785617248948507,10173236668271554569,7218699636556109513,10173236668427458859,15821554706614412025,3718175162208213787,3312851184474951059,1556232921759801220,13937881862033337837,1347339017825228211,15842284988719590809,5023123077187881409,11687649174172748619,11598674866864478394,13428427483252455951,17986423180658668981,12250631300549686317,12954907795916861323,41018222888164253,14524368049243047135,3106375005930102173,13905193514787476153,15693286554798244082,13335193248346380742,1095379816651010493,1007697889321982252,703225208607996357,1780426749792758208,15110381510768731074,6566911460486927699,17488087731249733410,4479157218297704477,6664520415524823466,5890067017365599011,13654656457001081819,7898359838780077490,5562874773655892377,3310147234724862811,13897924511842116163,16090610836945369266,12826809748938683489,3310180143222957493,13029004842166225796,2345146160663661480,5616587843308470560,3076558964508586630,17452348153220205474,16221968331708652673,2454991865127506465,4039501344709419297,13221809501957113036,2317260116727323757,3313738052942036400,16130559044413807523,17501933930541954900,80488526809260940,14538228493688883155,16112916492010240460,15806750122940419138,12883774327492533340,14708847501499359021,15795581831687102427,11365356614115778523,17920307921583714911,1953395776081865371,8977857204756924361,18280066672893491709,8939959689515040124,13241147914661836746,1454099527417321410,10777359392219435231,15548613743089924522,12257558738390671253,15409004287499394331,13959606869450756005,13025169571611060167,3119916406004157202,12158183700840556730,1781372426744691995,13914734927493583071,13441861920564646323,17373563877227346337,16725790058568829992,13434506838761849164,16100633533144679624,1005783619094835778,12185980056532330857,15119926192177618330,172772497]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w2,w473,w4,w3,w5,w33,w214],[w474,w2,w4,w3,w5,w33,w214],[w2,w17,w4,w3,w47,w5,w33,w214],[w2,w17,w4,w3,w5,w33,w48,w214],[w49,w2,w17,w4,w3,w5,w33,w214],[w351,w2,w4,w3,w5,w33,w214],[w351,w4,w3,w5,w33,w214],[w2,w4,w3,w5,w475,w33,w214],[w2,w4,w3,w438,w5,w33,w214],[w2,w4,w3,w353,w5,w33],[w29,w2,w319,w3,w5,w33,w214],[w29,w2,w4,w3,w47,w5,w33,w214],[w29,w2,w4,w3,w5,w33,w48,w214],[w49,w29,w2,w4,w3,w5,w33,w214],[w68,w2,w4,w3,w5,w33,w214],[w149,w2,w39,w3,w5,w33,w214],[w174,w2,w4,w3,w5,w33,w214],[w2,w194,w4,w3,w5,w33,w214],[w2,w18,w4,w3,w5,w33,w440,w214],[w2,w4,w3,w5,w175,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1436 [16248427466661736769,18133243768149714,2144993360266468868,14979074015045563463,14323348609708407824,15720749887066131146,4979674471188136974,527857215801969499,6155476599454723454,6155395212866551306,7740294038469862747,3344807086602597087,1183044117799022657,9653102647714732907,7731391156225510412,10589010762194945712,5617487229764398108,8958778066494734278,17870810074146441160,17478503079344047437,14414627385167216669,6342480551550158173,3311245772417861636,9236465812859303045,12392891184986323072,10589010760872163631,11813666371486377580,13082989872826782450,4879983349621569731,3403314197806402363,17867630160263706297,13025453291200090870,16407477517523219379,15941429710385003281,537864898825292,3102552619985079931,15149021387143465851,3374019851640245536,4469795907468207906,2468286996568878578,2471365629134065138,13694856794233514706,7393457452824735217,17487613122015296429,1679264597568300333,16031449263645658610,3313614546608716768,7695181075180740565,998427694951434950,2716263397305922226,5404324753515262491,12539340777811266784,6570201874414898011,832052724313557963,795919359201194167,8421470384927793243,2747513673846172453,201782696052307168,14105557698413068363,3906434917513042099,4340378581671352236,2845723861856208481,16151529339660426278,7451037802432757822,17465767591249208031,16478674348889118541,336958807399960064,16430325518435265854,3311098864152405173,13107382903151714118,5971516579470427830,915838968065550011,12784412483349033067,908333405351359926,16623787906258460523,12891187135321902064,12712372253626775220,2027450728895441670,16667249799995352684,15548820852458414815,16772862936071768015,10327562346464129203,578278106989955928,3312787712977673048,3314570695051872422,2158423649252835094,134915703056949168,5441670959994101548,3312538814224032479,17451314613184683894,7380312319415229474,6585071050251306348,2459794630178999355,4305474211966558962,16681456198634299,2519421094053687099,5493049782243096166,16410363735269754639,6141568572167337395,15941418994724715484,4818585773763879647,13070254389520834037,10226852598739301091,73353857803137323,7859011203857739117,10192010525125874865,16074545044936774419,1604089715107119249,1788366183599279377,5280146294890947725,13011242705908978829,1480995215985577368,10203144155837862283,13060444601856009637,11140377041227701077,6459668908379250692,1029993586583669157,4973258609111880793,6252603037307962432,5309539092218074549,337852435496350763,12701306829100286976,3765930435558452740,15122807799759636291,1287927201313795594,3393477687419642615,3318698685369287402,8277605317521957084,18071478760724155840,1644142704315740066,4930152145190564139,1460411024435942113,14164880844269487796,7736186091349493533,13000562511517757726,7730069680826706758,12400974597275806532,4946881238279165633,5225401914510913809,15909894465080541576,13296963639243097412,208374241220134325,12401588579490415620,13295871833727046060,15788454299012297149,796534443212475163,6618913952523684651,12988918827793980379,13276810372520100016,16076584791260379204,8277364883959362162,9574594568486846643,817172412524878731,14653460345696358155,5429966810668305419,13189718446659403019,6560350117448321840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w176,w2,w39,w4,w3,w5,w33,w214],[w176,w2,w4,w3,w5,w33,w214],[w2,w18,w4,w3,w5,w33,w476],[w241,w2,w39,w4,w3,w5,w33],[w241,w2,w4,w3,w5,w33],[w2,w18,w4,w20,w3,w33,w214],[w137,w2,w39,w4,w3,w5,w33,w214],[w137,w2,w39,w4,w3,w5,w214],[w2,w18,w4,w36,w3,w5,w33,w214],[w137,w2,w18,w4,w3,w5,w33,w214],[w2,w18,w4,w217,w3,w5,w33],[w218,w2,w18,w4,w3,w5,w33],[w2,w18,w4,w3,w5,w33,w48,w214],[w49,w2,w39,w4,w3,w5,w33,w214],[w2,w4,w173,w3,w5,w33,w214],[w2,w4,w3,w5,w370,w33,w214],[w477,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w426,w5,w33,w214],[w149,w2,w4,w20,w3,w5,w33,w214],[w149,w2,w4,w36,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1553 [5425502420863604953,14175282913495744580,11044024123008800982,4944024511548994628,14143117984797047611,4878747751761260026,12766319291258411326,4272574144501309202,17564103433831662667,2295908593968417101,12407762355101580428,12951457384458042135,2157527419914680019,13173430329805705601,12987048391962005987,16126048019944848195,18069493610109448596,4307462120892249901,13952699051173262273,1374753241671269066,16232121227450331501,1460411062819821266,17024767418381506116,5028567247297049665,1289180562182967102,18229464148097308644,10202570497154535361,14611585823998298476,10708092532095294150,5279508029054048653,4941649589336378772,4940856569455985812,5604699306227888863,11370966262622643348,5028065930647533783,15518407914800674247,4985294521997490392,15403938914654871388,3335150582624736712,17667415932524250415,16090733000223156013,2895235679872893058,17383333678079402460,17411462780136007181,21115777218258445,4703778862147699888,12700156103216940052,2239345903447879172,17699003642540728266,16183923688984944545,14667040409474348209,183280258488560640,14653406155369474224,589399617583793152,13597177462898577408,209627152076552376,14666831729825696558,17045433606342429579,13598821672202142180,16159069311075425784,2157312046852256836,1274845429014260897,18056302291618889755,301193383165147469,10974701321365849311,17626456695839246660,4901236130748620610,1953173327459909707,14636143328614596609,12762635734888476672,13313011150344622559,12700512363561017164,13835369333318681780,199897752057925574,18209276728924046768,3312349511774676781,14640653401035833591,9574445293426040590,489424577598718788,17946792966757534782,652987989840823885,4928213623236752388,4956297101438748103,10445220043677060596,14324486718983161536,18215476974745994954,3787808525640276557,4914611059017683188,10448298086495175392,1151955032964332796,1116333369958024265,4922087241750414825,17730634368319460575,8942877940764774160,12761812733288960479,9829191916493779121,13768030843925386699,16139560194454327551,14174036700036827284,1949076636451991987,16262846572273837552,13361332355576434929,17922058085274282200,17296272604395433974,10199365127708953165,16090258390741977870,17560588027357085649,15254731324162901805,3314048737949830861,14751121524783397672,11292980491716524221,4918691845218823307,16266741128101093419,12744936029628550641,337770092228899263,12694521725063285504,4939116517133404932,3315126378301764724,12889557417712419019,18090381062633730492,12464571785513249819,15784586668087037364,15842268259754433308,15784284548500364045,2007299055535463211,795804655284849419,12810701022346625476,12808431627858041668,862489844734013617,13232947668122185904,799720963851466165,12733281711413071627,12734409201245795761,12901529496342279604,960868368607808304,595957571025326778,6293978742256256005,13017800178563240787,9967992807700345021,9607450503070921758,4937164844266359620,816571050742219861,12817771293267661285,3104036783293650614,15090741784414461105,6578469608132144406,13000561400342689460,7727076024810649014,13165629957126010288,7721753591202297532,12793754670582652908,13193515855586309561,14465996701440880949,1566907126342834968,17623393795428073762,1449600258668845357,1129184422973948340,5404330999703799283,14627697843175949488,16166515752666188629,2502877820728038098,15276433466344737212,10016191090425788889,360292987970039838,7806264279784184779,13310596162802896896,37560565452]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w149,w2,w4,w36,w3,w5,w214],[w149,w137,w2,w4,w3,w5,w214],[w149,w2,w4,w217,w3,w5,w33],[w218,w149,w2,w4,w3,w5,w33],[w2,w319,w4,w20,w3,w5,w33,w214],[w137,w2,w319,w4,w3,w5,w33,w214],[w2,w319,w4,w3,w47,w5,w33,w214],[w2,w319,w4,w3,w5,w33,w48,w214],[w49,w2,w319,w4,w3,w5,w33,w214],[w256,w2,w4,w36,w3,w5,w33,w214],[w256,w2,w4,w3,w5,w33,w214],[w378,w2,w4,w36,w3,w5,w33,w214],[w378,w2,w4,w3,w5,w33,w214],[w137,w2,w4,w36,w3,w5,w33,w214],[w137,w2,w4,w36,w5,w33,w214],[w137,w2,w4,w3,w5,w33,w214],[w2,w4,w267,w3,w5,w33,w214],[w2,w4,w20,w3,w5,w33,w178,w214],[w2,w4,w3,w5,w376,w33,w214],[w369,w2,w4,w36,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1471 [5162496558138393060,10050114589812711502,16108192293104514016,12683456002189209889,3313730949003062788,15051026574481349769,918398714448412163,746001803179132080,16526879997279100420,12700233432689583522,6901199447549916424,16187441993078061024,11791584520935034959,8388627731147833251,3311353377739261664,12016976173200591385,16914865178686655148,12424305674912312834,16189504610030627948,6003350338354719703,3387883398018117460,14222302764750533888,4612517477732578655,10583252764283131616,16141733750746623491,12333880284415844422,5122574852249303730,16211855249219002847,9534194763176721,12961442483080809216,4412851632472128266,1130415271370142943,12745126669813210880,14150244322495484730,275849936610817871,3706477417800137533,13093140615685001799,386750832774880757,908576133418770493,11185175327496146075,2440787632610918595,18191648564335898995,13356369799758421953,5423287089138366902,11037749500764075188,2107011200255077872,13780447078827949051,2159412076875854812,14394536910410112318,796006312339607479,14266418144587676667,6980448567588320639,13021115228333944312,18138579519475057855,1130432291136517343,15127517202925444603,3683288146729205681,14111876884219417555,13021164216071774159,13381278288706551108,5482989417396008415,5497784764139959489,6582878515555417053,16072770598296968657,3311188908237480671,13813615232778821577,14032022644299961311,16987778978420604939,10533296225847713168,16112080732751371279,10922037895525955792,15697615468190626187,13904198503935164665,1005459187340583647,12892984084253461389,1211815877978041122,13588117824511131917,2387325682319596913,3310639347294215666,1090202894989398740,16078568710710569436,10509798411473983696,2022008058585648011,18162780569642683890,16107989112255056429,18003650904887728546,689659601743370688,3192476864696306432,15978934410139223520,4468855061765303798,16130783084693196804,16099243705017158818,16068858588856961744,7873053196519591586,12989507547444666432,21115777218004033,16634010316148323444,3315861016664266437,11736341050770599428,7830823435638615551,16193856552789912684,11352167340356450481,932406249246699421,13093578989581830656,410051305256321036,12748652613405195614,13546980512762584248,657050558105236779,11120982165526522272,14485178162662644309,6583013954627876109,6392115565108920523,3374011251288820571,5405638970784789035,13050125003629572096,8445715452831511985,2244246330702690272,6597220057760146720,16526897050178771125,1350186817632824081,13178059256233112287,14779917953134286518,4344684193231215825,7767419706959771316,14802093022975407801,15869721655913663339,13164437460363758961,17560343551138305724,1636410713912855341,14500489857741896907,14685620021767294227,16104342280244951612,14186202220790354466,9825547084857293955,14750358298520964273,3312497974542947293,11181857448816266107,1946613667614864095,12902550265236713261,16076684672447347386,12732166192642951393,15038276379424436656,12807592741646286256,13261705738827182256,13315819753748237121,14640623736412961669,12685349262315948811,3314570554109886896,10127482310980471787,2164978027103767387,792836707036737627,796006220619788471,3310920825899448667,14684901398266378508,16071545884801796891,62077521574278082,18004282578582762543,7273838200059026477,3615820824352660977,18285667419281939609,13387860398779894061,18388157950540451324,16492054489512206322,16117307691318948784,62097958989962178]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w369,w2,w4,w3,w5,w33,w214],[w380,w2,w4,w36,w3,w5,w33,w214],[w2,w4,w20,w5,w22,w33,w214],[w2,w4,w20,w36,w3,w5,w33,w214],[w137,w2,w4,w20,w3,w5,w33,w214],[w2,w4,w20,w217,w3,w5,w33,w214],[w2,w4,w20,w217,w3,w5,w33],[w218,w2,w4,w20,w3,w5,w33],[w2,w4,w20,w3,w5,w33,w48,w214],[w2,w4,w20,w3,w33,w48,w214],[w49,w2,w4,w20,w3,w33,w214],[w49,w2,w4,w36,w3,w5,w33,w214],[w321,w2,w4,w36,w3,w5,w33,w214],[w2,w4,w20,w3,w5,w423,w33,w214],[w321,w2,w4,w20,w3,w5,w33,w214],[w2,w4,w3,w478,w5,w33,w214],[w479,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w5,w480,w33],[w2,w4,w3,w421,w5,w33,w99,w214],[w137,w2,w481,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1465 [4328716990823535553,5420998381041607903,265777850835815227,14749353909530730300,3418513850864771027,1569289661427430351,12950912026725530427,16073694602244089075,17365913085758478113,13597406443365265764,4299017844168048067,16492123815725481775,18171448063304778677,12813550124386013919,1005372203434982419,18388158391684100541,11357304223674518514,4826931017827748019,15857061090075413119,11079132030869291257,15050990513832464236,13816418944454476019,11356344851801845247,18162809447565323279,16184178890940099885,2395354298842223121,17310718755731087649,12731871632376824349,9080066849731779343,2387234535080922107,18430101710887787488,57293977770570089,10033261275480514448,18003654287420282079,3310636953859312450,1080929987615202251,12682359752357493427,17295180325255507980,8029124274866314541,13313011996302624508,14635321483659587068,9020131421419516865,12370034608916515611,11385797145699676943,3311706331419770971,564453942568668060,3310951336904426928,12874448503124471181,16914922249464250410,13695412320555676465,16127658356178354191,3723126328543463140,1974382793672274703,18094907160179832422,16071863493359119856,1129185027153590738,14708196798878134515,3437618479869667471,9291713547918782707,18303352492904566258,17326208936216873994,16090004657318956109,5619665280441383346,17756779271619403550,17429039475661432368,13970250903798713421,3313748631906758140,3317659972022886365,12730456998277262251,12910336554949323530,12850443929065302714,2162025814525389610,18359683503306438159,16180956216806075488,3310444110176850161,13956953273772937213,3394337316233789879,3180316575016164851,9347287576133731266,6038396398255932420,13327522505373224017,1948681000237647823,17301437510875688440,14038068356352818477,1277666712584511923,17910709184268808433,18281482197311372338,10223698416986164301,7371815162302378744,17497381350598169391,12894702603722501426,16081938399996658479,3279797203604704404,1016559177223561092,14038519052215532604,5619072727415344627,18099882187610709951,15595171648848764493,3244964675243027954,12896283130323984136,2440735752218202847,12894598546236568283,4268076798106669357,1423423011737900092,4336188244685241403,1425986401807048303,11736118103853972283,18320426937750515994,16425159944047780397,3310959037292602353,17563074134306274152,1423933258332846947,2240047253364358204,18073753699846178554,4255389233557789997,10068972774193045983,12970450265444630770,15338979454964596168,10055180405943351705,17644895501098422173,11064216314179570719,6394482209618607068,12776981590186377621,14683702725364798387,10060706022675928379,7367894196461278815,14667040412560001206,16085748719694749085,17781670847224803569,14651690613079792722,8302728382589393755,3444000000901604694,4229913168410427636,17780962478821339615,4631283000606157974,11398038298373980080,10761763836894977733,18115636252848139179,3526510020557600507,1088713183166837163,13484304715423527875,17431942187576930554,17804207090674346800,3527970172212272944,16347785382626144503,12335635059109993246,13901119951734485931,12379086910355428086,14651840605441078031,6587274469683409679,12902581131608651355,12843166488440025338,1302123111095913234,14845183787029889634,13946341392637747244,13092375005070037224,13145661749452377112,4180528474549589,13094433329670041675,6005356591658507089,2677994375320831827,5887712224985895563,9079790504190483291,2720838443820233243,8531838609499635680,4424337376483679179,7188340897953619442,4620119713924531043,6142159193254528518,17729264839122446141,6581272765458176784,10048434805430511181,2162859540734504301,14321460802617913483,360292543025825982,15367511237176177710,409828657783624788,916679201644627200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w2,w202,w4,w3,w5,w33,w214],[w2,w4,w20,w3,w5,w33,w214],[w2,w4,w3,w5,w135,w33,w214],[w140,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w427,w5,w33,w214],[w137,w2,w4,w217,w3,w5,w33,w214],[w137,w2,w4,w217,w3,w5,w33],[w218,w137,w2,w4,w3,w5,w33],[w137,w2,w4,w3,w5,w48,w214],[w137,w50,w2,w4,w3,w5,w214],[w137,w2,w4,w3,w421,w5,w33,w214],[w388,w2,w4,w3,w5,w33,w214],[w388,w4,w3,w5,w33,w214],[w2,w4,w3,w5,w44,w33,w214],[w2,w4,w3,w5,w482,w214],[w2,w4,w88,w3,w5,w33,w214],[w2,w4,w88,w3,w33,w214],[w2,w4,w3,w459,w5,w33],[w98,w2,w4,w3,w5,w33,w48,w214],[w49,w45,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1460 [9080385722636219460,1975984491934326299,21115785271340141,4920380798314349744,416376481544172764,12686605240878630014,14324474555483861436,3102465700779444934,13970214612317809579,192294355957625314,1946115810086898432,14107738638892405216,2164747851738966717,1962477000171577371,16076684211810688683,12735530749563614193,12875985749314223536,13668902820323897552,12817752173235518901,813756534453481649,13813038916467732932,795867395442983088,10091160185144548379,3314563313483690012,12803929183353506575,12889505224044098993,12734139810063628725,8120889188067007601,13054704783079443451,12978049578439085474,12805170918467432881,1992985459488413528,795970670998909407,12804271012329444778,1983096456240398512,17500983227122715403,6128004179203900753,2157658989961274635,4329967910252145503,12779859025421079217,13165167293349595928,13165629958278301108,8028749552153900732,485462629167142589,13167600332143244225,17776819194544649909,12793754670605721558,8146602736311121337,17923400390816240475,13746588442302136721,2163085941862553333,276821651120940917,8791078347237997839,2748558582247469927,13149672525755731200,274726613874539877,7482153396561302846,3617025995521382358,8634354207415135226,3313485010041515504,284535729842682383,2329169414724943182,15009655323573265085,17501101016854461799,12029923483730320173,15363270724197474237,5786286399993750100,9175192901193618765,5831156584567481128,17500967176701471980,167280956708597252,14261878311065747966,6393522019258805758,6596738628419750744,6396679360366359947,13441146050203813200,6602532941575691768,12819678139811998347,6142210968630352780,10055611872258686136,8011327424161973643,13066025248946187349,16203770915150569045,14248582040069546994,13046747555519313329,6623770113578942693,2037241925143933503,13596467338201582427,3412545249589377205,12317977320773844158,2512766638341222879,2593280791927962808,6583078610513689903,14635804825041952540,9164251240242895707,13704203592389177116,134945343532684021,8600766144854367732,8610190943323097917,3869567739279487153,4777515276301361011,3310283429766885440,15372148732957282463,12623013438915565527,16552230280794823515,14032020190373035520,946813836866604763,2502808083059843282,13599848338024507170,12744942997001413600,2747802355858391591,10487501311745129986,13970301242853488225,3166838863969370811,14928854484903243999,18286550435093152354,18387631918903451437,1170362429538164582,12835734692099373024,2428198918197813469,21337131425313371,13092034348825052336,17345825864692117692,14653335548261174032,13189789914915208459,6560350456750738224,17477107527318751200,10073161475668763165,10044976377234230412,2960517601458655712,8867008370701492267,337770135817363746,13938080921486904064,3923158903023459507,14644597748678663990,4331459860300497887,13145386182171029990,4468346389545098764,171783241400709852,14826908819631375102,17757068674190931555,6639926953801445437,16154416184154662338,9240821039266952822,9786277771671569375,13261705753415507739,6772490630800664305,6736409704025667745,1953305433640777852,828864676071809297,1951128126445062280,10023717618595863324,11002894822462906171,12683178544163258847,10044831161475885971,8139345603103940588,6133405640979200844,4329002745220315963,4272822359716236091,16409309117413580765,10767978700557597520]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w321,w45,w2,w4,w3,w5,w33,w214],[w98,w2,w4,w3,w5,w423,w33,w214],[w321,w98,w2,w4,w3,w5,w33,w214],[w390,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w5,w483,w33,w214],[w484,w2,w4,w3,w5,w33,w214],[w2,w4,w217,w3,w47,w5,w33,w214],[w2,w4,w217,w3,w5,w33,w48,w214],[w49,w2,w4,w217,w3,w5,w33,w214],[w390,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w5,w483,w33],[w484,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w47,w5,w33],[w2,w4,w217,w3,w5,w33,w48],[w49,w2,w4,w217,w3,w5,w33],[w2,w4,w217,w3,w5,w33],[w218,w2,w4,w3,w47,w5,w33],[w218,w2,w4,w3,w5,w33,w48],[w218,w49,w2,w4,w3,w5,w33],[w395,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1737 [7205839816788765711,7392215379071251968,3414014250899092278,14656625630743194725,8517211226749993951,7306368161751144039,6771552586201394358,8118695344869930593,17029912797536765280,1614388953765235045,434310831207891474,7833568131251548518,6558331140284205854,28147777415415414,3703767274127825686,14290755048500109155,18209839679454013030,2262627130748125245,13143111636805875304,780859288320396140,13143245661286707207,17755031852802860641,16159725025764696096,18304825741649767127,279170666559954690,1978882844513164798,12732166201923017691,12875985768047030704,13095818672581861584,13957190114863684477,13020104854414078138,13195817069066892896,7377090487070952288,821658856345764019,6560437879171675659,7425134722752908043,27221758463839179,12733302327283331851,7502824038774237024,6944659908242852710,9063044049034458995,17402455419170207328,1261554456543356545,13915673588421040159,2160251918643043834,9108361407734197267,7379006916868382311,12738912889015334343,4157837973684875465,7764273887451225755,13890994307984196612,1591588948867969392,17993773163234810715,12738907566871952173,18157139106004054217,13534224747108735948,18145266866816154489,15688769924851538892,6750647316465042907,10356693259891307326,9644734596688708575,6195821737242492028,8049750535089141565,4399821121693867912,1130440056636511199,16120737654898458875,15807031261966450163,4213112666190510877,3688962801409406419,17831228689525890319,58818914995758800,8817480292105856479,1495608343201526231,15716896266022674252,2106520499960804285,6187125333184760891,13861511011711531837,13623172394836118587,15983787298626945279,8096455508676451757,7359152709924041440,2375198145243390198,12491927667923345472,16172616875444579676,6775232940590784559,17731761697912525791,7334071710059909725,6691182863250777958,1108845317012702939,7385258859079885672,14825210928372800630,13667306004424302842,16606843818840559532,447552045834460274,17788019904704115174,3667761049666773597,2189981285959976502,6770711753020956771,14420345770114180611,17709776504300732917,6665879163353455745,16117481597408016415,1377532818527797553,8603695419738939308,14969060153191982940,13285508312237342652,7753820851733735417,11214858060812181403,15689630275312942035,13285508664423217595,483235559775485430,2264111508365948093,13654000280306177717,18215894859104680918,5417263850367860049,13600989352371671147,14730075274879613910,15929180158252088591,16230397144338611707,9812214455398633420,9825721407473954746,15826303161949367802,16116859478160323039,9293805167121703729,11957875396251810618,1432015491653668280,15851279106194409551,12008843173686934491,13316350232802324407,17644873876994285053,16069474557637819011,11566127709276729635,18145075732471214815,18077798498327056701,12470415681429429200,3733759252377959695,4272486675886701114,15059209746950063024,6664500467224165878,6772585923151122682,15058473914630917331,12527390439230677983,11795981795065068253,2160560368193947583,4278769238049745475,13439549685697858606,14762163837698128803,15257582971247241949,11799099929981378043,1027098958810303547,8535222747538851555,4465076997823297142,11212606329849712514,11182656831642049292,12738907401444592795,14533337796896731337,11172475255721425328,908373392807365646,2191859503716830363,1082750723800385039,13746876395602114230,17347591667114270966,12758534333458518589,2156358269875745782,2585044268871639311,9432720215004597962,13242874145477065821,15363965791636600768,6736408426405246917,8939185099811848927,14255436935953407243,9474542227771741655,14435704218070355742,18243502712413291854,6265879188449725195,17028210400726650565,14241013136068963336,13967329376862126270,5531051456747353294,13966703564980302291,2111094541090152916,3683184217079203148,4995369336345580364,361342149758832699,17030853261143695340,14235629160390991197,13966177844340245428,13118737479586070996,17730455498202484979,4319055332572335661,5836319788485006828,2720934157234593806,4170366456588255836,18312725830569418782,16389828230151926333,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w2,w4,w3,w5,w485,w33,w214],[w2,w4,w465,w3,w5,w33,w214],[w466,w2,w4,w3,w47,w5,w33,w214],[w466,w2,w4,w3,w5,w33,w48,w214],[w49,w466,w2,w4,w3,w5,w33,w214],[w89,w2,w4,w3,w5,w33,w214],[w203,w2,w4,w3,w5,w33,w214],[w138,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w47,w5,w48,w214],[w2,w4,w3,w47,w48,w214],[w2,w61,w4,w3,w5,w33,w48,w214],[w2,w61,w4,w3,w5,w33,w214],[w2,w4,w234,w3,w5,w33,w48,w214],[w2,w4,w234,w3,w5,w33,w214],[w91,w2,w4,w3,w5,w33,w48,w214],[w2,w130,w4,w3,w5,w33,w214],[w2,w4,w142,w3,w5,w33,w214],[w2,w4,w3,w47,w5,w33,w214],[w2,w4,w3,w5,w33,w48,w214],[w2,w4,w3,w5,w326,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 1799 [1000066165237676000,17501254998512693938,5453299363963007712,3458817482813648896,17346939639502846688,10041649531622997728,1098332061951822859,13453011487289115630,3076709695342258986,21110634714935979,16154464828948087984,13677353734764182546,12816693386537545962,13252615632250420735,4465801375928863161,7712044977707969506,13165078801152002907,17993773231951779509,7726404116639609405,11172422452073137840,11183452848467426572,14451967444649983483,2202018185061322711,18426490086171901052,6769992540382303037,18426483380284588164,6739780044989150013,18425044146721248046,13242971595636491069,18094614458914436063,17560608093874158395,15118588041175061309,267456062213141297,10356506539887670192,5493049556506718679,16406670475712055055,12951426411829445825,1089091819502517267,13024660475224503229,13599098323397235907,14633544612564481049,14902801759829233867,868384223507624624,908490232585493291,11172475251686322371,14752026223377959375,14533341095580977584,3593667091298830768,6582880783300963831,1851191419480005521,4465804307543972699,10023705513932098737,908349829834814431,4925701093513206540,12996056220705708843,13021798531860556550,13021798532002460853,4853530703703684277,15296114069768727367,14327557586442106294,13165220069875570390,5527805388957464245,13165265651096794219,13971774304383420085,13094996255325210038,4466641402695044277,5527243529966082947,409945816661019595,6558842408297810779,9186414204868320203,14321316101748076743,6560842792026818224,2191896274247928588,7735895306362645451,13599945845017383647,13165629956689409462,17348090150364659196,16126206483966431805,13892686439272266035,12820364613133317552,12762052486186065694,16936661455013093041,16936643862840679179,10805634002619927531,13913226398160872159,12806371544988233907,4332375639730532528,800245711412878171,18424701823491490075,10096983567755891005,13315104184906854718,1948909700188410096,14982233506640240139,3314287242474696186,8304071184031366354,18068211817354304491,14684897624786657173,17969110843748383071,7723096982233541579,12915747351852731339,16069193098845952795,3737884602891419155,13748573488724109506,12805917060424122046,9751101701223037681,6392871813391793656,8961456190807312517,5971759078525776863,6060534845837932280,5616466897797905284,4465349268246334367,16265370039406554353,4919846974339004593,4930746993405776939,13173511397586520196,578763433635329729,12991627925932782660,3694205462116600644,13277887704156554292,9548836569167987777,4937150550619210924,1975984620789531720,8942860973403565228,8443676325617564699,9347225690809056760,1948905189597699925,15339132647049301003,14397920634183453522,1948680999674970039,12805291428806522079,2585060698182130513,1996007198198578882,17418831663548042014,12804510287329462376,17487969869314145778,16297948401415413692,13555583687684988443,17633919399265812977,14424451161539236925,3312550923454087608,3232442009826490394,13533251867471777307,13976750185758900456,13320512401506025971,17874377420679643361,16078200250587615549,4465515009830519587,17415717844990806851,14450006248095751105,2200083043489140695,16641284455948585045,13271349407570769288,18426614616349501937,585945337635050557,10040872242402867208,4773252346280412424,13957143651177667464,4918412854877729201,4918425316349105195,7861997550579227676,4904011441567919131,4907591759976054812,15872009221450255132,4738943616434844788,4738985019072168988,2036124132189723676,2036784010335886404,7830664005118860235,17420419716977831020,3221267746461573073,18442485898679598367,16125968310454922193,12696456392308018178,14686798917263938033,18239561985827077407,14152102184594236477,2025522579602785457,2025244172242493663,17420665387766979804,12881072147510598896,914261772070928865,14345440290467208412,17524161321337352437,1016437116977522269,16130799624022449180,4467305969956549395,17359345899147042002,1148696913555430160,9725999250584222911,11181043756747758348,11172475254044560539,7728491881227393804,7735894521647749963,1851191419435595449,13164310593352526652,2584955596531537589,11182028966924959943,1971340352745049243,868239314957967243,14446700547061619611,15978727259011153879,15383449324378699727,13240817287210837967,13261705738826409922,15328077521591436632,12731885530988922821,1984035003220069249,2584887000533325471,2272940516840032200,832194012378795097,8970142177137753212,8427861439073994581,14361961816895475548,8426717928176252149,5718574225816384759,12806761862949567175,13983584989837992177,4463544113339244794,13675099308123604896,13960234551167798460,24819562696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w486,w2,w4,w3,w5,w33,w214],[w429,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w5,w33,w334,w214],[w430,w2,w4,w3,w5,w33,w214],[w2,w487,w4,w3,w5,w33,w214],[w2,w4,w408,w3,w5,w33,w214],[w2,w4,w3,w5,w431,w33,w214],[w2,w4,w3,w432,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 535) (nx := stop_x_7) (decHints stop_P 856 [5005600164477580357,1100094043683292420,5428899499102393170,7878254170959467701,6301115619146495319,14358975845562730357,18185470799232550238,5570155948344823125,8607694227355823941,3836200584692551365,3807007839947654405,5569256670597797715,11478916005298770655,6157721779240039636,12436403164094568183,16101872348606155119,6191583485155568354,14372346875239759558,15372412070272091486,17417603078851773780,2007228278774702381,13242126736840919932,8947381481365815517,12401542260264512542,12830568061079325451,8970172864398669121,1953167008458469815,5788625113765926380,13212853755343543067,8122084391795384005,6015961736644623484,4018192135970342284,6634563949419677045,13746475646334008133,14535224198864504079,2111191198178727220,5482219249273746627,6635425960486317553,14043566468604739916,12464745587250307322,8414068948204175788,6827757605490766785,17012098330951188165,14360885526044408661,12989608744342308213,7862752228534414658,4908501174255840539,5423252338645402628,12990477060069176388,16436799734435760964,2181816204715640692,2232784559468683767,13453029350274038903,18350880930646780594,2374712342206524416,17415906576663227467,3362817808131927072,12338370712976717660,13411591923028848739,12370082694718447096,1016512702047763123,12347932761746595318,1991138291963833180,1954187700733697195,13390629816506325917,15977030610588907985,13389431158059618736,13391969961026695602,12403189118491734193,4675212161281274383,13094995134042032907,13098450208616292597,830137814597284017,14653406740044951728,13218266189717878215,8192242029555724469,3511037182281976587,818654236102407003,795831425519694003,16112485951919059215,12736436691711084050,14533337766831962546,2376426024103627184,12773814610609442732,13094991812544408596,12952804479347663093,14633802336054237957,11172318367489678171,14466419832263243675,12747917085188405688,868239920555890869,665922047643]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11))))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11))))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 228 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w7,w2,w4,w3,w5,w33,w214],[w10,w2,w4,w3,w5,w33,w214],[w10,w4,w3,w5,w33,w214],[w0,w2,w4,w3,w5,w33,w214],[w21,w4,w3,w5,w33,w214],[w19,w2,w4,w3,w5,w33,w214],[w2,w17,w4,w3,w5,w33,w214],[w29,w2,w4,w3,w5,w33,w214],[w2,w18,w4,w3,w5,w33,w214],[w149,w2,w4,w3,w5,w33,w214],[w2,w319,w4,w3,w5,w33,w214],[w2,w4,w20,w3,w5,w33,w214],[w2,w4,w3,w5,w22,w33,w214],[w137,w2,w4,w3,w5,w33,w214],[w98,w2,w4,w3,w5,w33,w214],[w2,w4,w217,w3,w5,w33,w214],[w2,w4,w217,w3,w5,w33],[w218,w2,w4,w3,w5,w33],[w466,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w47,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 228) (nx := stop_x_8) (decHints stop_P 1470 [4746851130819693355,17353510399550375231,3312435868299550612,4017107711070367122,13020437245381463918,16338319675077554402,16479431203547655666,3665657004108219633,16569588892860342018,3665919081422909923,12916068587427028534,17357640007006270647,12245864819624263636,3376519749720471743,12745957012347435455,16338636334413636279,1021124342611882688,3110633717854251964,16370012605768206256,16391841468311068539,17522925625909758449,18275359014855382768,645672003566264297,16084589450613455739,3312189579803673697,10318618630083820676,4818705610913643266,17849031392725170109,23326162796884788,18258119622522782431,5704924378392638218,16106330164991863796,2157980872676161362,1020910062730739799,14988026770387685376,17511934499656625422,16401563259711138664,17541372053922471425,16095349802041270100,16072871110565344625,16361382898493751394,1598197489556536305,6853968868304952816,13106431688104184049,4344596725231694034,1982696298655980363,13898874134808167360,16076704140760925939,17501759318362307170,134894868473195495,17834781320030630590,1962548051171041037,17703473173813476379,17564515407331811085,3635213340861511709,13876117234970933679,233912178616901107,16086297000776040491,16114996784750917505,12440060382169791330,2182843642374781503,17293953608286505712,414331899889084205,16194463781574673155,14587968244524497659,9221114511035987962,17294579218509597391,8526732949839772,3310146537597742320,230212339485376727,16478758223494889475,16080438778965999105,12854026690990386274,13691475845531454212,12409719327399017935,4590281466514812006,16479432208603861684,14866175593104259569,7124487846225724403,17946637781952316413,4952762545207840579,1030031486362716335,16109926335825033460,16109646092356680322,6690147801499908257,9100574136811291359,3310307212787834684,17940864172289486873,14029239763219747056,14610214919694003699,13127972344264888570,4953624565166975810,10517181860279093935,18209937715824287691,4828691972896815901,324123872653068995,18209794211196134128,17307160713356086114,13749329457446924130,12816977016907495140,18068647442411162105,10055353847565709337,10064608395885784267,12912712055595786287,12919664267995767986,6663974908577471604,3593868501799002108,18184544849556692091,12559372731197108703,17310198627271226547,16383023399564225069,3178962726966533617,14605181972624351967,3312295130348356595,12321945322999458954,17739101425720607679,10012560710010265515,5407313383859811504,15649428962339439072,12816965894350475999,16121248327810588424,2158279756333579426,2250686205903626156,13097526214826601977,16068944879701699386,17297379350608212177,4403940087204683037,16085749284942959071,17929357042428802769,2161361544911993961,1981034981629864893,937505242341188018,17495112855193322160,12682219623972786973,16069122749932469764,6993839305488272802,15122806081297777078,3459626332820610574,17116998448976883715,10082868157584945183,16077320656526183087,8948075900962731714,14955132878314872715,15404756041314729136,2233808461144214836,8205279176658196208,2272912621736773118,140966321209866416,18204076414408913376,2157429958911253021,17350965089788023035,18316666479495314461,16275812278884859421,18210510572553489161,14750648724692647453,12694287382668956894,794805662511106,2162820595270856779,3310673556625674975,13567002938629981,1004932178851848028,17506369105632817919,585994639069307521,11325976665103744126,7385654877027788348,3653319983816569311,5405945743397446111,13883504756768316918,3471771474564525066,17752199010441348915,6664996355482042141,17311025472263237110,9087684034945924141,17230197950528904752,6644431107015238367,6644431246765441763,11164528136831313651,17001993688753049075,1121165478255855043,3675393612903812287,17709718735007118787,5556867870003842605,10240605955138792944,16086908406759173616,10353270879829244130,1886428491765816884,17364737529778613744,11393527181598579757,16085440610816765424,3473035260644441314,3688453250035483343,12695066810105327616,18315559146372329472,1000646717532402435,3310958279672325022,6787754628897861568,18275496989048813727,8015305599083322215,3142369245324818868,11226237867960015676,1008190242361683758,3313722148531420335,15869783260697148417,17994608132866493387,14631274631256649485,4380818521169400543,2318775120791587804,14681785319861230491,4364543428853365023,16126084918646381404,18208918469241336338,14752026236253358993,213498301]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w2,w4,w3,w5,w33,w48,w214],[w49,w2,w4,w3,w5,w33,w214],[w2,w4,w3,w421,w5,w33,w214],[w321,w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 228) (nx := stop_x_8) (decHints stop_P 383 [3170147100834913103,10511150330527576061,16108246686344789968,2017031051418784882,6713737902258126093,18352158558281096701,16138352060238258166,3312063235619337874,17795606549394824017,16138356613424734027,14041971968041678545,10081020462073060862,1359960841111330699,16072486908855397878,16095123361557841938,3310729428472362754,2241545736889229167,6708974732061045177,6740741378984086299,6636957656674004107,10100214495223737740,10518384386244578091,17500867157242984735,10516059100722362573,17921704808712958687,10516421663280783249,279043484034501683,17802693103091447281,6877266352541028277,2160803196704781250,15496758160130510612,17356824546973151473,14752864176449759485,2161148239117286131,2158295080859671852,2158297082325879693,17230198168575773597,12925114265858474719,15258451488046551548,3330607468912619985,11399370639179396991,13098094035736858540,2376428044190348740,3607291084193009580,8287713325618677534,18099390487978898368,4310753869705568735,8359770921110922076,17564984354443058268,14043169485252148240,6664996681042619701,14366550937088510812,6662798431574492613,2512828669251215196,1144921405983039029,2376425125959498432,16366354518155333548,17428873159127201218,3959191337872203256,6646390253671277404,775275235]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 24 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w4,w3,w5,w33,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 24) (nx := stop_x_9) (decHints stop_P 64 [13492595310504096575,3131160597541667826,3112760104816945933,14264219980565639859,13645707983692463947,17388250778187793652,10368959316877680424,17987121770248778995,3740226913423605716,12778390155967]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9006350914360769536
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 11]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 12) (p1 := 29) (p2 := 61) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127162__k13

theorem PEqualNP.Outside.V_meta_127162__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006350914360769536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006350914360769536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127162__k13.upper, PEqualNP.Outside.V_meta_127162__k13.lower⟩
