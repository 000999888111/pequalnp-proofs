import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127910__k14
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
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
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
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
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
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt2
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
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = cutRest true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold cutRest
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalQ k rest a b z ka kb c = cutEval true k rest a b z ka kb c := by
  unfold cutEvalQ cutEval; rw [cutRestQ_eq]
  cases cutRest true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = get16 cs i := by
  unfold get16Q get16; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts kwms perms nx rest a b z ka kb i = hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold hintOK; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16 cuts i) : Bool) = (match get16 cuts i with | some c => cutEval true k rest a b z ka kb c | none => false)
    cases get16 cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def bindQ (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m allM)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs = chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs := by
  unfold chkBrQ chkBr
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m allM
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some (p :: hs') else _) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p = true then _ else _)
        cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then _ else none) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h = true then _ else none)
            cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) fun hs2 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) fun hs3 =>
  chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false (Nat.lor kRest kz) hs3
theorem chkOpQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs = chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs := by
  unfold chkOpQ chkOpKill
  simp only [chkBrQ_eq]
  cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) _ = _
    dsimp only
    cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) _ = _
      dsimp only
      cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs
theorem zQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b z kaM kbM kRest kz prefWs bsWs hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) fun hs1 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) fun hs2 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) fun hs3 =>
  zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
theorem pairQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) :
    pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs := by
  unfold pairQ pairKill
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [bindQ]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih prefWs bsW sfs prefK hs => List.rec (some hs) (fun _ bsWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
        fun hs' => ih (x.1 :: prefWs) bsWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs prefWs bsW sfs prefK hs = goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro prefWs bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w bsWs =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
          (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, bindQ (pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs)
            (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') =
            (match pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
              | none => none
              | some hs' => goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih prefWs asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs prefWs asWs sf' prefK hs)
        fun hs' => ih (x.1 :: prefWs) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ allM k rlen n0 n1 nl cuts kwms perms nx s as_ prefWs asW sfs prefK hs = goAK true allM k rlen n0 n1 nl cuts kwms perms nx s prefWs as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro prefWs asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM xs prefWs asWs sf' prefK hs)
          (fun hs' => goAQ allM k rlen n0 n1 nl cuts kwms perms nx s xs (a :: prefWs) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s (s.map (mkWI true blkM pow2N repM allM PM QM)) [] s (suffOr (s.map (mkWI true blkM pow2N repM allM PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs = stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs = levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold levelLoop; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs') (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold levelLoop
    cases stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem stepQ {R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN true T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := stepQ (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 1591483802437686806
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
theorem s1_s_1 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
theorem s1_s_2 : SliceProp true s1_R s1_T (15,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(85,3,[1,2],false),(51,3,[0,2],false),(15,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_2
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16]
def s1_QM : List Nat := [1,8,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 15 3 4 16 273 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xe0e0e0e0e0e0e0e,0x3232323232323232,0x5454545454545454]]
def s1_P_2 : List (List Nat) := [[1,2]]
def s1_d_2 : List (List Nat) := decS s1_W 1 [21555]
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := stepQ (nl := 0) (nx := []) (decH s1_P_2 2 [16]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_P_3 : List (List Nat) := [[3,2,1,0]]
def s1_d_3 : List (List Nat) := decS s1_W 7 [0x4610245132441304,0x9410284540241027,4128]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := stepQ (nl := 1) (nx := s1_x_2) (decH s1_P_3 9 [5102567952]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := by decide +kernel
def s1_P_4 : List (List Nat) := [[2,0,1,5,3,4,7,6,8]]
def s1_d_4 : List (List Nat) := decS s1_W 3 [0x510244102413024]
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := stepQ (nl := 7) (nx := s1_x_3) (decH s1_P_4 27 [0x8306214732051401,572849636139089]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 3 = s1_d_4.length := by decide +kernel
def s1_P_5 : List (List Nat) := [[0,2,1,3,4,5]]
def s1_d_5 : List (List Nat) := decS s1_W 1 [4131]
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := stepQ (nl := 3) (nx := s1_x_4) (decH s1_P_5 9 [8944615728]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)
def s2_T : Nat := 161006143437275708
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,6,[1,2,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,6,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,9],[0,7,8,11,12,13])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,512]
def s2_QM : List Nat := [1,128,256,2048,4096,8192]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 5 6 64 17043521 1073741823 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s2_P_6 : List (List Nat) := [[0]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [205060]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := stepQ (nl := 0) (nx := []) (decH s2_P_6 1 [0]) s2_cfg (LevelN_nil true s2_T 5) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)
def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32,128]
def s3_QM : List Nat := [2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := stepQ (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)
def s4_T : Nat := 1932073721247308496
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (34952,3,[2,3],false) := mkSlice (w := 3) s4_B s0_B s0_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (13056,3,[0,2],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(61680,3,[3,0,1],true),(34952,3,[2,3],false),(13056,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,64,128,512,2048,4096]
def s4_QM : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xa000a000a000a000,0x5f005f005f005f00,0xf500f500f500f500,0x50f050f050f050f0,0xaaa0aaa0aaa0aaa,0xa0aaa0aaa0aaa0aa,0xa0a0a0a0a0a0a0a],[0xf000f000f000f00]]
def s4_P_4 : List (List Nat) := [[0,1]]
def s4_d_4 : List (List Nat) := decS s4_W 10 [0x4520311952031095,0x2903152071452035,0x8506315520313952,0x3159520314952061,32]
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := stepQ (nl := 0) (nx := []) (decH s4_P_4 3 [16]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 10 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[1,0,2,3,5,6,9,10,4]]
def s4_d_5 : List (List Nat) := decS s4_W 7 [0x1552031695203145,0x3152018420714203,138268987910]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := stepQ (nl := 10) (nx := s4_x_4) (decH s4_P_5 67 [0x202125412180312,0xf230102121700f,0x1010125061010418,0x2706b00f1320710,9042521380359954]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[0,1,3,4,5,6,7,8,9]]
def s4_d_6 : List (List Nat) := decS s4_W 1 [131860]
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := stepQ (nl := 7) (nx := s4_x_5) (decH s4_P_6 15 [0x871601051014320]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)
def s5_T : Nat := 88947449870942524
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,8],[7,9,10,12,13])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,256]
def s5_QM : List Nat := [128,512,1024,4096,8192]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 4 5 32 33825 1048575 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_6 : List (List Nat) := [[0]]
def s5_d_6 : List (List Nat) := decS s5_W 1 [205060]
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := stepQ (nl := 0) (nx := []) (decH s5_P_6 1 [0]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)
def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 2 5 32 33 1023 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := stepQ (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 3238137542137097456
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (34952,3,[2,3],false) := mkSlice (w := 3) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(34952,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [65568]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,7,10,11,13],[3,8,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,128,1024,2048,8192]
def s7_QM : List Nat := [8,256,512,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 63 5 6 64 17043521 1073741823 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P_5 : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [205060]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := stepQ (nl := 0) (nx := []) (decH s7_P_5 6 [1052704]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)
def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (15,3,[0,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(15,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := decS s8_W 1 [8451]
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := stepQ (nl := 0) (nx := []) (decH s8_P_3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)
def s9_T : Nat := 7668058320836127338
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (204,3,[0,2],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(204,3,[0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,64]
def s9_QM : List Nat := [4,16,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_3 : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := stepQ (nl := 0) (nx := []) (decH s9_P_3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)
def s10_T : Nat := 502721979333871354
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
theorem s10_s_2 : SliceProp true s10_R s10_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(3855,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,9,10],[2,8,11,12,13])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64,512,1024]
def s10_QM : List Nat := [4,256,2048,4096,8192]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 31 5 5 32 1082401 33554431 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_5 : List (List Nat) := [[1,0,2]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [205060]
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := stepQ (nl := 0) (nx := []) (decH s10_P_5 5 [65794]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)
def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (85,3,[1,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(85,3,[1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[1,6])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 3 5 2 4 341 1023 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := stepQ (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 1934888513964743386
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (255,4,[1,0,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (13056,3,[0,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(255,4,[1,0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [4538994452856864]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,6,7,11,12],[0,2,5,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,64,128,2048,4096]
def s12_QM : List Nat := [1,4,32,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 5 7 128 270549121 34359738367 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x3030303030303030]]
def s12_P_4 : List (List Nat) := [[0,2]]
def s12_d_4 : List (List Nat) := decS s12_W 3 [0x1064213055213045,2]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := stepQ (nl := 0) (nx := []) (decH s12_P_4 3 [16]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[0,4,3,5,6,1]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [135940]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := stepQ (nl := 3) (nx := s12_x_4) (decH s12_P_5 8 [88093200]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)
def s13_T : Nat := 1880844493789993498
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (51,3,[0,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(51,3,[0,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16]
def s13_QM : List Nat := [1,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 2 5 32 33 1023 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := stepQ (nl := 0) (nx := []) (decH s13_P_3 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)
def s14_T : Nat := 89134710445091724
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (1431655765,7,[4,1,3,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
theorem s14_s_1 : SliceProp true s14_R s14_T (858993459,7,[2,0,3,4],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
theorem s14_s_2 : SliceProp true s14_R s14_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s14_B s5_B s5_L (by decide +kernel)
theorem s14_s_3 : SliceProp true s14_R s14_T (16711935,6,[0,4,1,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
theorem s14_s_4 : SliceProp true s14_R s14_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
theorem s14_s_5 : SliceProp true s14_R s14_T (252645135,6,[1,0,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
theorem s14_s_6 : SliceProp true s14_R s14_T (1431633920,6,[1,2,3],false) := mkSlice (w := 16) s14_B s1_B s1_L (by decide +kernel)
theorem s14_s_7 : SliceProp true s14_R s14_T (21845,4,[1,3,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
theorem s14_s_8 : SliceProp true s14_R s14_T (858980352,4,[2,0,3],false) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
theorem s14_s_9 : SliceProp true s14_R s14_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
theorem s14_s_10 : SliceProp true s14_R s14_T (5570645,4,[4,1,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
theorem s14_s_11 : SliceProp true s14_R s14_T (855651072,3,[4,2,0],true) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
theorem s14_s_12 : SliceProp true s14_R s14_T (251662080,3,[4,1,0],true) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
theorem s14_s_13 : SliceProp true s14_R s14_T (84213760,3,[1,3],false) := mkSlice (w := 16) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_14 : SliceProp true s14_R s14_T (11141120,3,[1,2],false) := mkSlice (w := 17) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_15 : SliceProp true s14_R s14_T (10485920,3,[1,4],false) := mkSlice (w := 5) s14_B s0_B s0_L (by decide +kernel)
theorem s14_s_16 : SliceProp true s14_R s14_T (538976288,3,[3,4],false) := mkSlice (w := 5) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(1431655765,7,[4,1,3,2],false),(858993459,7,[2,0,3,4],false),(4294901760,7,[0,1,2,3],false),(16711935,6,[0,4,1,2],false),(2863311530,6,[1,2,3,4],false),(252645135,6,[1,0,3,4],false),(1431633920,6,[1,2,3],false),(21845,4,[1,3,2],false),(858980352,4,[2,0,3],false),(3855,4,[0,1,3],false),(5570645,4,[4,1,2],false),(855651072,3,[4,2,0],true),(251662080,3,[4,1,0],true),(84213760,3,[1,3],false),(11141120,3,[1,2],false),(10485920,3,[1,4],false),(538976288,3,[3,4],false)]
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 39 [0xc00900e00f0001,0x111600d020116006,0x1011600400300502,76569991638089744,0x231102021100a030,0x3201103211012603,76597619553546512,81366472335642657,0x1012604233112202,0x1101360200110201,9027072706089248,0x3003005234113003,0x3210312100513421,0x5042110220032021,8497]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,7,8,9,11,13,15,18,19,20,21,24],[0,1,4,5,6,10,12,16,17,22,23,25,26,27,28,29,31])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,128,256,512,2048,8192,32768,262144,524288,1048576,2097152,16777216]
def s14_QM : List Nat := [1,2,16,32,64,1024,4096,65536,131072,4194304,8388608,33554432,67108864,134217728,268435456,536870912,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 39 39 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfff00000fff00000,0x5544554455445544,0xfcfcfcfcfcfcfcfc,0xffcc0000ffcc0000,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xfcfcccccfcfccccc,0x5550555055505550,0xf0c0f0c0f0c0f0c0],[0xf0f00000f0f00000,0xfafafafafafafafa,0xf000f000f000f00,0xfffcfffcfffcfffc,0xff000000ff0000,0x5050505050505050,0xfff0ff00fff0ff00,0x3300330033003300,0x3333000033330000,0xf000f000f000f0,0xffcf0000ffcf0000,0xfc00cc00fc00cc00,0xfffcffccfffcffcc,0xfc00cc00fc00cc,0xfffc0000fffc0000,0x30003000300030],[0x33000000330000,0xf0f00000f0f0000,0xaaffaaaaaaffaaaa,0xf3f00000f3f0000,0x300330003003300,0xfafa0000fafa0000,0xdcdcdcdcdcdcdcdc,0xff50ff50ff50ff50,0xaabb0000aabb0000,0x3330333033303330,0xfafaaaaafafaaaaa,0xaaa0aaa0aaa0aaa0,0xfff00000fff0,0xfffcccccfffccccc,0xeeeeeeeeeeeeeeee,0xffaaffaaffaaffaa],[0xfcfc0000fcfc0000,0x3030303030303030,0xfcccfcccfcccfccc,0xff000000ff000000,0x3fc33cc03fc33cc,0x5574557455745574,0xf5f45544f5f45544,0xcffcc000cffcc,0xf3c0f3c0f3c0f3c,0xfac8fac8fac8fac8,0xffdcffdcffdcffdc,0xaf8caf8caf8caf8c,0xfffcff00fffcff00,0xffff5544ffff5544,0x5554555455545554,0xaabaaabaaabaaaba],[0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xaabbaaaaaabbaaaa,0xf3f03300f3f03300,0x3330330033303300,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee,0x3232323232323232,0xfa00fa00fa00fa,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0,0xaaff0000aaff0000,0xfc00fc00fc00fc,0x303000003030000],[0xff30ff30ff30ff30,0xcfcf0000cfcf0000,0xffeeffeeffeeffee,0xf3f0f3f0f3f0f3f0,0xccff0000ccff0000,0xf3f3f0f0f3f3f0f0,0xff33ff00ff33ff00,0xfff00000fff0000,0xf0000000f0000,0xccfcccfcccfcccfc,0xff0f0000ff0f0000,0xcfcccfcccfcccfcc,0xf0ff0000f0ff0000,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xffccccccffcccccc],[0xfff0f0f0fff0f0f0,0xccffccccccffcccc,0xf0fff0f0f0fff0f0,0x5500550055005500,0xf000f000f000f000]]
def s14_P_4 : List (List Nat) := []
def s14_d_4 : List (List Nat) := decS s14_W 1 [52448181]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := stepQ (nl := 0) (nx := []) (decH s14_P_4 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[1,31,4,39,2,0]]
def s14_d_5 : List (List Nat) := decS s14_W 12 [0x6519094636509295,0x31208aa63120cb53,0x631db20531a12086,0x963104fb571204eb,0x35492a24631a1043,0x4ba4a633a2a2046,50]
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := stepQ (nl := 1) (nx := s14_x_4) (decH s14_P_5 13 [902716495888897]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 12 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[1,4,0,2,3,6,14,7,21,29,27]]
def s14_d_6 : List (List Nat) := decS s14_W 71 [0x1ca20463510c2047,0x3512da4671890455,0x35ea204631c12046,0x67104c9531202c46,0x6365094535109229,0x1910924735109694,0x3c120465a1204535,0x2029996365202963,0x293963a912029635,0x20865120fa463120,0x90865120fa864c51,0x2087312086a63126,0x7a63191208635191,0x5963127908631208,0x47351240b635120,0x9046751204637512,0x9973651920473656,0x351204aa73519204,0x69048a73a9169046,0x12047351205c6351,0x4635a5120473a919,0x47351206c65a5120,0x3104396a631a5120,0x9043963191204397,0x492463511b206317,0x120463d952046351,0x8c047312047c633a,0x9c6351209a63512,0x4e9631ac20463512,0xb5312059f963d920,0x5953712059671202,0x2046120593b57120,0x20464b71204634b1,0x2a2047712045d971,0xa733a14920473149,0x312044a631492044,0x204bc63149204ba7,49]
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := stepQ (nl := 12) (nx := s14_x_5) (decH s14_P_6 411 [0x2800f23023052075,0x3202132083120210,0x7101720f00943051,0xf0a00f720f0091,0xf0101f10f1820f0d,0x6023820f09710e10,0x910f16720f219014,9273289942835602,0x25018f00f0920f28,0x3502023501210130,0x3121020235323032,0xf31920f0101a20f,0x310101420f3150b2,0xf10312c20f131351,73191260908693776,0x2800f10434010f14,0x1210d20f14012410,0x20f4820f1916a00f,0x7a20ff00f0c10f0,0x5320250714e20f12,0x481431304083473,0x50481424102f00f1,0x303f20fb20f73202,0x1c10ff20f12e20f1,0x9132710102101010,0x91309104030f1410,0x1868018119121601,0x7c10f1025015180,0x6320253202910f1,0x2800f2323023601,0x1042101084230202,0xf14030f242706060,0x1130f2a10f270130,0x650230f104010f20,0x5230f0161120f021,5102773379075936]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 71 = s14_d_6.length := by decide +kernel
def s14_P_7 : List (List Nat) := [[1,0,2,3,4,6,7,8,10,11,9,16,12,14,18,19],[15,13,17,103,5,20,23,22,30,26]]
def s14_d_7_0 : List (List Nat) := decS s14_W 68 [0x31204cc635125b46,0x31204ec631204dc6,0x6189046351892047,0x204fc63189040a63,0x12da0461ca204531,0x1204c973ea120463,0xb1204736104c9635,0x10d63120400d6356,0x4631220d04631204,0x612040d453130d20,0x6361090463510924,0x3a9120463109040a,0x97b20473120450d6,0x460d6317b2046310,0x463109204b973120,0x31280d046370d120,0x35120296361048b6,0x120487390d512047,0x7312085351208635,0xa736520463651204,0x7352049963512040,0xa951204735126904,0x2043973512046a73,0x7904731204396351,0xb973512048a73512,0x6351912047351204,0x3512047a73191204,0x1a0d2046312047a6,0x204e96312b0d0463,0x20463127904e9736,0x973d0d1204631c0d,0x1204f9997361204f,0x319b245319b20463,0x61202b631204e0d6,0x3120595361205963,0x61204b97312040b6,3]
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := stepQ (nl := 71) (nx := s14_x_6) (decH s14_P_7 876 [0x302012105080250,0xf20810f0101320f,82478860105420929,0xf26406720f20101,0x920f207012021582,0x1b90902606012620,0xa20f12030820f132,0x92191390b20f139,0xf12021b20fc20f0,0xb20f408c20f089a2,0x1214101502d20f40,0x5915915e20f20170,0x2015915912591254,0x215810150910130,0x231321b909701709,0x8130f030ff20f081,0xf014d10f4230f010,0x5069030190801030,0x69050330f301090,0x203101390690203,0x430f39939093393,0x203c93901390139,0x2130431030403032,0xd951304311916161,0x30f4559f20f910f5,0x30f46730f46630f5,0xf4591d905910f58,0x1930f2501010581,0xf250101210150501,0x10d90d901b30fa30,0x240d30f40c30f410,0x9040f4f30fe30f21,0x50740202140f0d90,0x8340f189101240f0,0x4234089404011941,0xf530f15540f440f,0xf189189640f1003,0x106904014b10f474,0x2310344906402469,0x2840f10630f1f913,0xc30f404646050504,0x940f9130f4f90848,0x40f640f4940f2418,0x30f403643b40f43a,0xf4340f49c40f1507,0xf4d40f306901a40,0xf045f40fe40f451,0x460150f241405405,0x50f43449d30f4046,0x4203410101036432,0x250f401010830f40,0x10f014c10f4350f1,0x5550f45450f0130c,0x99650f49915140f4,0x50f4348750f42990,0x2450f4341950f438,0x1546a50f06401534,0x5b50f252903b40f0,0x449202525294c924,0x230ff30fe30f5342,0x40f740fe952e92e9,0x54350fd40f304048,0x35353e9794542429,0x40f4542942c50f54,0x9325090353449450,0x9202301013c9792,0xa050101023c97952,0x990590a20a0d50f0,0x903102e50f00a210,0x9520f22979279232,0x3130437293029342,0x173137f50f171291,0x10f9321232131293,0x3819323819260606,0x3838192606023238,0x1090232326323232,0xf160f0150060f70,0x10240f121360f226,0x101202620f0f50f2,0x490490340f121313,0x3449270762049720,7]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decS s14_W 23 [0x6671204636712047,0x43b6712045371204,0x4631204f0d66120,0x46361204631201d,0x631221d046311d12,0x6311b2053131d204,0x63d9120463149204,0x1241d0461ab27904,0xd12046351d120463,0xab96371d12046361,0xd04631209a531209,0x3191d204631281]
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := stepQ (nl := 71) (nx := s14_x_6) (decH s14_P_7 200 [0x60f172020160f17,0x60f30440f170260f,0xf920f1373737314,0x560f10540f1790e2,0xf17a90730660f303,0x901a970150090360,0x7010907020306901,0x83121810130360a9,0xf12323232520921,0x99193920919b9055,0x60f0860f1939650f,0x60fb60fa60f850f9,0xe50f750f4919739c,0x932d60f491850f41,0xa93079a9660f701,0x9035606060616161,0x937015850303050e,0x50f109232323235a,0x20232c932b90b90b,33]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (s14_d_7_0 ++ s14_d_7_1)
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append s14_l_7_0 s14_l_7_1)
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 91 = s14_d_7.length := by decide +kernel
def s14_P_8 : List (List Nat) := [[10,9,1,5,13,11,3,6,0,2,7]]
def s14_d_8 : List (List Nat) := decS s14_W 18 [0x318920463125b046,0x36b1204631204c96,0x109204631204a1d6,0x3512046312048b63,0x31204f9631204e96,0x3612046312b1d046,0x31204996312040a6,0x312048a631279046,0x31204b9631ab2046]
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := stepQ (nl := 91) (nx := s14_x_7) (decH s14_P_8 481 [0x820f512720f4353,0x20f54835323920f5,0x20fc20f232b20f8a,0xf5f20f3e20f5023d,0xf853530130f14030,0x30f853330f132230,0x30f5123530f54824,0x31830f04730f536,0x78323083535930f3,0xf414c00f2527252,0x2121c30fb30f2a3,0xff30f0e30fd30f2,0xfc00f140f2c00f04,0x340f14187151240,0x198198198440f171,0x720f46196540f141,0xf70430f230fb20f7,0xf5840f75740f3640,0x40a30f47a40f940,0xe40fd40fc40fb40f,0x50fd30f050f1f40f,0xf7450f350f250f1,0x50f750f650f70455,0x407050a50f950f8,0x924c50f0701b50f,0x9209e50fd50f0404,0x61140ff50f61630,0x10fa50f6060f010f,0x3260f160f6343400,0xf00917250219219,0x1609601404460f36,0x20f809601560f070,0x27252660f32330fc,0xf8800f860f760f5,0xf2c40fb40f540fb3,0x960f84d30f248d50,0x21012012160f800f,0xb60fa60f800f2121,0xf60fe60fd60fc60f,0x170f171527070f23,0x9219370f17270f14,0x2c30f11921d20f21,0x60161962310fd40f,0xf04470f07050619,0x40f08098570f0727,0x92091010260f098e,0xf14770f13670f130,0x70f13e50f450f110,0x842970f313131608,0x70f20274140fa70f,0x232550f8310070fb,0xf0304c70f0626316,0xf3030970f301d70,0xf6080f0946f70fe7,0x70f180f616409a50,0x96410f240f630310,0x60f6309410f650f0,3170458]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 18 = s14_d_8.length := by decide +kernel
def s14_P_9 : List (List Nat) := [[5,13,39,40,41,42,43,44,45]]
def s14_d_9 : List (List Nat) := decS s14_W 1 [3219525]
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := stepQ (nl := 18) (nx := s14_x_8) (decH s14_P_9 23 [0xfe20f87165430120,0x230f130f030f0f20,0x630f530f430f330f,2198827791]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)
def s15_T : Nat := 16782920098433788136
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64]
def s15_QM : List Nat := [2,4,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 7 3 3 8 73 511 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [8451]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := stepQ (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)
def s16_T : Nat := 3327647950551526958
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32]
def s16_QM : List Nat := [1,16,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 2 4 16 17 255 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s16_P_2 : List (List Nat) := []
def s16_d_2 : List (List Nat) := decS s16_W 1 [8451]
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := stepQ (nl := 0) (nx := []) (decH s16_P_2 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)
def s17_T : Nat := 175080107024450158
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
theorem s17_s_1 : SliceProp true s17_R s17_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
theorem s17_s_2 : SliceProp true s17_R s17_T (240,3,[0,1],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(240,3,[0,1],false)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268435488]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,13,14])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,512]
def s17_QM : List Nat := [1,16,128,256,1024,2048,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 255 6 8 256 1103823438081 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0x2222222222222222,0xcc00cc00cc00cc,0xffccffccffccffcc,0x4c4c4c4c4c4c4c4c,0xaa00aa00aa00aa,0x8888888888888888,0xec00ec00ec00ec,0xecececececececec,0xf0c0f0c0f0c0f0c0,0x5f4c5f4c5f4c5f4c,0xaa22aa22aa22aa22],[0xa2a0a2a0a2a0a2a,0xff88ff88ff88ff88,0x88008800880088,0xff22ff22ff22ff22,9570295239278626,0xffa0ffa0ffa0ffa0,0xcceecceecceeccee,0xcc44cc44cc44cc44,0x2a2a2a2a2a2a2a2a,0x8a8a8a8a8a8a8a8a,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0,0x3030303030303030]]
def s17_P_2 : List (List Nat) := []
def s17_d_2 : List (List Nat) := decS s17_W 2 [23978070675]
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := stepQ (nl := 0) (nx := []) (decH s17_P_2 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := by decide +kernel
def s17_P_3 : List (List Nat) := [[4,3]]
def s17_d_3 : List (List Nat) := decS s17_W 12 [0x485403945403854,0x3560940456470454,0x2594124294312294,0x9449126401694401,295]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := stepQ (nl := 2) (nx := s17_x_2) (decH s17_P_3 3 [1]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 12 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[0,2,1,6,7,8,13,3,4]]
def s17_d_4 : List (List Nat) := decS s17_W 29 [0x9589031250311955,0x1965703219503129,0x312b95a903125032,0x5095014540314550,0x5032565703255031,0x1245031285033912,0xc901245012485039,0x9125012465701245,0x126095031e92503d,0x503120a50312f953,0x912573126503121a,0x312695049124704]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := stepQ (nl := 12) (nx := s17_x_3) (decH s17_P_4 51 [0x43500f827010201,0xf02871900f015435,0x23b00f1500f02a00,0x660101052104c00f,0xc00f60e00f1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 29 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[0,2,1,3,28,5,9,6,7]]
def s17_d_5 : List (List Nat) := decS s17_W 10 [0x2450312550312195,0x950122a401244031,0x24a50313a2503120,0x31265703125031]
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := stepQ (nl := 29) (nx := s17_x_4) (decH s17_P_5 102 [0x387325400f010123,0xfa00f236800f0101,0xe00fd00fc00fb00,0xa00f20010ff00f1,0x10f210f110f10101,0x510f410f0b00f203,0xf2710f6610f50202,0x910f21810f020c00,0x1010a10f21010101,0xb10f410fd00f7010,0xf254e10fd10f4062,0xf510fe00f840f10,1153]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 10 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[1,0,3,4,5,6,7,8,9]]
def s17_d_6 : List (List Nat) := decS s17_W 1 [12580]
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := stepQ (nl := 10) (nx := s17_x_5) (decH s17_P_6 16 [0xf1870106154302,51556057338]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)
def s18_T : Nat := 538751326117037946
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (52428,6,[0,2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(52428,6,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,8,9,10],[0,7,11,12])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,256,512,1024]
def s18_QM : List Nat := [1,128,2048,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 8 4 16 286331153 4294967295 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_6 : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := stepQ (nl := 0) (nx := []) (decH s18_P_6 1 [0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)
def s19_T : Nat := 7957419012188434030
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (240,3,[0,1],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(240,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64]
def s19_QM : List Nat := [1,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 3 5 2 4 341 1023 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s19_P_3 : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decS s19_W 1 [8451]
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := stepQ (nl := 0) (nx := []) (decH s19_P_3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 3237011625050123500
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,7,10,11,13],[1,4,9,12,14,15])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,128,1024,2048,8192]
def s20_QM : List Nat := [2,16,512,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_4 : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := decS s20_W 1 [205060]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := stepQ (nl := 0) (nx := []) (decH s20_P_4 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)
def s21_T : Nat := 13017994337599436
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,0,8),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (1431655765,7,[1,3,2,4],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
theorem s21_s_1 : SliceProp true s21_R s21_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
theorem s21_s_2 : SliceProp true s21_R s21_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
theorem s21_s_3 : SliceProp true s21_R s21_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
theorem s21_s_4 : SliceProp true s21_R s21_T (2290649224,4,[2,3,4],true) := mkSlice (w := 3) s21_B s15_B s15_L (by decide +kernel)
theorem s21_s_5 : SliceProp true s21_R s21_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
theorem s21_s_6 : SliceProp true s21_R s21_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
theorem s21_s_7 : SliceProp true s21_R s21_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(1431655765,7,[1,3,2,4],false),(2863311530,7,[1,2,3,4],false),(4042322160,7,[0,1,3,4],false),(16711935,5,[0,1,4,2],false),(2290649224,4,[2,3,4],true),(43690,4,[1,3,2],false),(50529027,4,[0,3,4],false),(16711680,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 83 [0x30070050040060,0x2112020015031013,0x1202111202001003,0x311100322120323,4523391373742864,0x1003211104203112,0x312100101100310,0x1021312000030010,0x3031003011002021,0x3120543321100310,4507035903205425,0x1005433112003001,0x302110311120102,0x220032211030210,0x2004201012002001,76578790417961472,9011666860773408,0x2004113032003102,0x431200200411200,0x2210320032110021,0x3012004113002004,0x3100422303200420,0x42210021001010,0x2003132002003122,0x1100210410321220,0x221043110021042,0x3004331012001002,0x1320220541310200,0x30010032221041,0x2001023005334112,0x2200432200200311,0x42131022031110,0x2001024004003112,0x311200300653311,0x2054032110031054,0x4033113004322112,0x502420311300522,9012706493538609,0x3212102121204122,0x1220403311200400,267058]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,8,10,11,12,13,17,18,19,21],[0,1,5,14,15,16,20,22,23,24,25,26,27,29,31])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,256,1024,2048,4096,8192,131072,262144,524288,2097152]
def s21_QM : List Nat := [1,2,32,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,536870912,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 83 83 32767 12 15 32768 (ofL [35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0xf0f0f0f0f0f0f0f0,0xffffff00ffffff00,0xffccffccffccffcc,0xcc00cc00cc00cc,0xff000000ff0000,0xffffc0c0ffffc0c0,0xffc0ffc0ffc0ffc0,0x3f3f00003f3f0000,0x3f3f3f003f3f3f00,0x3f003f003f003f00,0x3333330033333300],[0xff000000ff00,0xf0c0f0c0f0c0f0c0,0xf0f0f000f0f0f000,0xff00c000ff00c0,0xc0c0ccc0c0c0ccc,0xffc0c0c0ffc0c0c0,0xff000000ff000000,0xcccc0000cccc,0xffffccccffffcccc,0xffffffc0ffffffc0,0xffc00000ffc0,0xffff3f00ffff3f00,0xff3fff00ff3fff00,0xc0c0c000c0c0c000,0xc0c0ffc0c0c0ffc0,0xc0ffc0c0c0ffc0c0],[0xc0c0c0f0c0c0c0f0,0xffffcc00ffffcc00,0xffcc0000ffcc,0xffff00ccffff00cc,0xc0f0c0f0c0f0c0f0,0xffff3300ffff3300,0xffccff00ffccff00,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc,0xff00ffccff00ffcc,0xc0c0f0f0c0c0f0f0,0xff33ff00ff33ff00,0xffccccccffcccccc,0xcccccc00cccccc,0xf0f0f000f0f0f0,0xcccccc00cccccc00],[0xcc00cc00cc00cc00,0x3300330033003300,0xcccc0000cccc0000,0x3333000033330000]]
def s21_P_4 : List (List Nat) := [[0,71]]
def s21_d_4 : List (List Nat) := decS s21_W 6 [0x6303959561929305,0x8517204951740a95,317113429467209]
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := stepQ (nl := 0) (nx := []) (decH s21_P_4 2 [16]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 6 = s21_d_4.length := by decide +kernel
def s21_P_5 : List (List Nat) := [[0,1,26,31,5,8,6,14,83]]
def s21_d_5 : List (List Nat) := decS s21_W 32 [0x1293406191292306,0x1234061293407966,0x123406123401a60a,0x405961230395962a,0x2340619172406613,0xa96192340096619,0x39613a234061234,0x2406623403961724,0x2408617240096617,0x9234061240098661,0x1234a061c923051c,0x1230496123404966,0x1235a40612304956,0x612893061236a406,0x1237a06128930096,0x230b961299306966,97]
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := stepQ (nl := 6) (nx := s21_x_4) (decH s21_P_5 105 [0x2140f01525086480,0x50f4017450f450f0,0xf17315550f15085,0x40f174650f017045,0xf641520f750f012,0xf64e30f6f30f51e3,0x840f64f30f046e30,0x320232303213940f,0x15015750f650f232,0xf1620fa40f01620f,0xfa20ff00f301b40,0xf0d40fc40f850f93,2128]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 32 = s21_d_5.length := by decide +kernel
def s21_P_6 : List (List Nat) := [[0,1,3,5,6,2,7,8,4,15,14,47,56,9,39,55],[42]]
def s21_d_6 : List (List Nat) := decS s21_W 35 [0x1234059612923406,0x1234039619123406,0x3406124085172405,0x40796612340612d9,0x2530612340096123,0x8930517250e968a1,0x5300976172530712,0x25306125309a6172,0x53087f9125086aa1,0xba05125300987612,0x25306ca125306123,0x530fa612ea3051da,0x231b0510b2530612,0x13b250512b253061,0x712305b512504b5,0x612530697612536b,83759719397298950]
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := stepQ (nl := 32) (nx := s21_x_5) (decH s21_P_6 454 [0x20fa30fd20fa30f0,0x90490350f30a30fd,0xf650f4550f450f04,0xf30130373630f750,0x30630fe40f304850,0x30f03a50f03950f0,0x30fe20fb30fe20fb,0xc50f0b50f4350f0b,0x740e50f650f3d50f,0x340f403f50f40414,0x160f060f04950f04,0x3049011911911914,0x3060fb50f01610f1,0xc30f0101360f260f,0xf460f30c30f520f,0xf13b20f4b20f456,0x60f660f3d10f43b2,0x9434303013130307,0x9592959295929592,0xfc50fa50f450f62,0xf960f650f860f016,0x1460f260fb60fa60,0xc60f36913434310,0x40f69040f630313,0x50fb00f040f69369,0x64010d60f4147435,0xfa00f4394394394,0x72043560f360f4d5,0x2120262020121272,0xf301620f1050121,0x260f119095f60fe6,0x1202584906e60f10,0xf2360f395010119,0x2060172125a00ff6,0x12127272021d30f1,0xf125209520202020,0xf40f010460f1440,0x560f01520f523952,0x7212120801030f18,0xf5130f502620121,0x230f15540f050513,0x2120212126017201,0x501330f102027271,0x51856060515c20f1,0xf505805058058518,0xf0216860f050f640,0x150f0070f6509930,0x920979250f170f21,0xf20270f860f7920,571267552912919]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 35 = s21_d_6.length := by decide +kernel
def s21_P_7 : List (List Nat) := [[1,2,0,4,16,3,7,40,8]]
def s21_d_7 : List (List Nat) := decS s21_W 13 [0x612537b06123405,0x8b6125308617253,0x530612539b061253,0xab612530e96f912,0x530612d953061253,0x3009612530796612,293]
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := stepQ (nl := 35) (nx := s21_x_6) (decH s21_P_7 274 [0x50f350f267878787,0xf2750f0650f550f4,0xa50f950f02020850,0xe10f920fc50fb50f,0xd50f32920fe10f32,0x210f40210f052321,0xe50f032750f900f0,0xf32900ff50f0900f,0xf260f010160f060,0xf21360f202020f71,0x850f2710f020f710,0x660f560f3460f23,0xf0760f20610f0804,0x610f030430f01860,0xf21410f12410f415,0xf0810f0121203960,0x120f01460f040810,0x2b60f035606a60f0,0x203c60f2320f220f,0x50f2220f320f220f,0xb10f040910f521e,0x10f013e60f0d60f2,0xf41110f1b10f109,0xf101950fd10f1311,0xf3d10f1070f32f60,0xf4c00f413131170,0xf5a50f64c00f4c0,0x52270f151560f06,0x570f470f60370f25,0x303310f420f31313,0x3310f420f63b00f2,0xb50fb00f420f310f,0x41d00f13b00f1513,0x1d00f161a00f2101,0xf5c50fa00f1d00f,5376615909822230]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 13 = s21_d_7.length := by decide +kernel
def s21_P_8 : List (List Nat) := [[53,21,28,83,84,85,86,87,88]]
def s21_d_8 : List (List Nat) := decS s21_W 1 [1200901]
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := stepQ (nl := 13) (nx := s21_x_7) (decH s21_P_8 19 [0x950f876543201010,0xd50fc50fb50fa50f,4111459599]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)
def s22_T : Nat := 1932320149290941168
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,5,21)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,9,11,14,20,22,23,27,28],[1,10,21,30,31])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,512,2048,16384,1048576,4194304,8388608,134217728,268435456]
def s22_QM : List Nat := [2,1024,2097152,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 9 5 32 1134979744801 35184372088831 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s22_P_7 : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := decS s22_W 1 [4399365]
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := stepQ (nl := 0) (nx := []) (decH s22_P_7 1 [0]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)
def s23_T : Nat := 12154297287713799420
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,4,20)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,6,10,12,15,18,21,27],[0,14,17,20,25,26])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,64,1024,4096,32768,262144,2097152,134217728]
def s23_QM : List Nat := [1,16384,131072,1048576,33554432,67108864]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 9 6 64 285942833483841 18014398509481983 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s23_P_7 : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := decS s23_W 1 [4399365]
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := stepQ (nl := 0) (nx := []) (decH s23_P_7 1 [0]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)
def s24_T : Nat := 4485090715960753726
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (85,3,[1,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(85,3,[1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32]
def s24_QM : List Nat := [1,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 3 5 2 4 341 1023 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s24_P_3 : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := decS s24_W 1 [8451]
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := stepQ (nl := 0) (nx := []) (decH s24_P_3 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)
def s25_T : Nat := 574780672900204538
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
theorem s25_s_1 : SliceProp true s25_R s25_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
theorem s25_s_2 : SliceProp true s25_R s25_T (17476,3,[2,3],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(13107,4,[0,2,3],false),(3855,4,[0,3,1],false),(17476,3,[2,3],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [65568]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,6,8,9,10],[0,2,11,13,14])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,64,256,512,1024]
def s25_QM : List Nat := [1,4,2048,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 31 6 5 32 34636833 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_5 : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := stepQ (nl := 0) (nx := []) (decH s25_P_5 6 [1056784]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)
def s26_T : Nat := 465566715463730806
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : SliceProp true s26_R s26_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
theorem s26_s_1 : SliceProp true s26_R s26_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s26_B s16_B s16_L (by decide +kernel)
theorem s26_s_2 : SliceProp true s26_R s26_T (15,3,[0,1],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(15,3,[0,1],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268435488]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,4,5,6,9,10],[0,7,11,12,13,14])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,16,32,64,512,1024]
def s26_QM : List Nat := [1,128,2048,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 63 7 6 64 69810262081 4398046511103 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s26_P_4 : List (List Nat) := [[1]]
def s26_d_4 : List (List Nat) := decS s26_W 1 [3293445]
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := stepQ (nl := 0) (nx := []) (decH s26_P_4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 1 = s26_d_4.length := by decide +kernel
def s26_P_5 : List (List Nat) := [[1,3,2,0]]
def s26_d_5 : List (List Nat) := decS s26_W 1 [205060]
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := stepQ (nl := 1) (nx := s26_x_4) (decH s26_P_5 4 [12816]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)
def s27_T : Nat := 465835563236653818
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,20,28),(4,2,18)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (3435973836,6,[2,3,0,4],false) := mkSlice (w := 2) s27_B s25_B s25_L (by decide +kernel)
theorem s27_s_1 : SliceProp true s27_R s27_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
theorem s27_s_2 : SliceProp true s27_R s27_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s27_B s10_B s10_L (by decide +kernel)
theorem s27_s_3 : SliceProp true s27_R s27_T (1431655765,5,[1,2,4,3],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
theorem s27_s_4 : SliceProp true s27_R s27_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(3435973836,6,[2,3,0,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,1,2,4],false),(1431655765,5,[1,2,4,3],false),(983055,4,[0,1,4],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 14 [54980144857152,0x2021020110020111,0x1300202011202013,0x1100200100100310,206982688800]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,12,17,18,20,21,22,25,26],[2,16,19,23,27,28,29,30])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,4096,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s27_QM : List Nat := [4,65536,524288,8388608,134217728,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 14 14 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xf000f000f000f000,0xfafafafafafafafa,0xff00ff00ff00ff00]]
def s27_P_5 : List (List Nat) := [[0,6,9,11,12]]
def s27_d_5 : List (List Nat) := decS s27_W 1 [2441477]
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := stepQ (nl := 0) (nx := []) (decH s27_P_5 9 [5369761842]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := by decide +kernel
def s27_P_6 : List (List Nat) := [[0,4,2,5,9,14,7,10]]
def s27_d_6 : List (List Nat) := decS s27_W 2 [620194659905798]
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := stepQ (nl := 1) (nx := s27_x_5) (decH s27_P_6 22 [0x716015041310403,2105381]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 2 = s27_d_6.length := by decide +kernel
def s27_P_7 : List (List Nat) := [[0,1,3,14,13,7,8,15]]
def s27_d_7 : List (List Nat) := decS s27_W 1 [2502917]
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := stepQ (nl := 2) (nx := s27_x_6) (decH s27_P_7 13 [411294931895042]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)
def s28_T : Nat := 12144234299596012736
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : SliceProp true s28_R s28_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
theorem s28_s_1 : SliceProp true s28_R s28_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
theorem s28_s_2 : SliceProp true s28_R s28_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(21845,4,[1,2,3],false),(13369548,3,[0,2,4],false),(202116108,3,[0,3,4],false)]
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
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[6,7,10,11,12,19,29],[3,4,8,17,18,21,25,28])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,1024,2048,4096,524288,536870912]
def s28_QM : List Nat := [8,16,256,131072,262144,2097152,33554432,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 255 7 8 256 282578800148737 72057594037927935 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xfff0fff0fff0fff0]]
def s28_P_5 : List (List Nat) := [[1]]
def s28_d_5 : List (List Nat) := decS s28_W 1 [72556806]
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := stepQ (nl := 0) (nx := []) (decH s28_P_5 1 [0]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := by decide +kernel
def s28_P_6 : List (List Nat) := [[0,2,1,3]]
def s28_d_6 : List (List Nat) := decS s28_W 1 [4399365]
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := stepQ (nl := 1) (nx := s28_x_5) (decH s28_P_6 8 [36766224]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)
def s29_T : Nat := 1935134942008376058
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,22,30),(4,5,21)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_s_0 : SliceProp true s29_R s29_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s12_B s12_L (by decide +kernel)
def s29_Z : List SliceD := [(4294901760,6,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,9,14,20,22,23,27,28],[8,10,16,21,26,30,31])
set_option maxRecDepth 100000 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,512,16384,1048576,4194304,8388608,134217728,268435456]
def s29_QM : List Nat := [256,1024,65536,2097152,67108864,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 8 7 128 567382630219905 72057594037927935 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P_6 : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := decS s29_W 1 [4399365]
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := stepQ (nl := 0) (nx := []) (decH s29_P_6 1 [0]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)
def s30_T : Nat := 12158778622231750844
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_s_0 : SliceProp true s30_R s30_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,4,7,11,13],[6,9,10,12])
set_option maxRecDepth 100000 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,16,128,2048,8192]
def s30_QM : List Nat := [64,512,1024,4096]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 15 5 4 16 69905 1048575 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P_4 : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := decS s30_W 1 [205060]
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := stepQ (nl := 0) (nx := []) (decH s30_P_4 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)
def s31_T : Nat := 1943895850660535034
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_s_0 : SliceProp true s31_R s31_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,5,6,9,12],[2,13,14])
set_option maxRecDepth 100000 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,32,64,512,4096]
def s31_QM : List Nat := [4,8192,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 7 5 3 8 4681 32767 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s31_P_4 : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := decS s31_W 1 [205060]
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := stepQ (nl := 0) (nx := []) (decH s31_P_4 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)
def s32_T : Nat := 16927037485566454504
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_s_0 : SliceProp true s32_R s32_T (255,4,[0,1,2],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
def s32_Z : List SliceD := [(255,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,9,13,14],[1,2,10,12])
set_option maxRecDepth 100000 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,512,8192,16384]
def s32_QM : List Nat := [2,4,1024,4096]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 15 5 4 16 69905 1048575 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P_4 : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := decS s32_W 1 [205060]
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := stepQ (nl := 0) (nx := []) (decH s32_P_4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)
def s33_T : Nat := 12948046500200494
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5],[0,7,9,11])
set_option maxRecDepth 100000 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32]
def s33_QM : List Nat := [1,128,512,2048]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 15 4 4 16 4369 65535 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s33_P_3 : List (List Nat) := []
def s33_d_3 : List (List Nat) := decS s33_W 1 [205060]
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := stepQ (nl := 0) (nx := []) (decH s33_P_3 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)
def stop_T : Nat := 230562969837682636
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18),(5,13,45)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,3,2,1,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,3,5,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[0,3,1,2,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,4,3,2,5],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[5,2,1,4,0],true) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,7,[1,0,3,5,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (1431655765,7,[3,1,2,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914689804861440,7,[3,2,1,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,7,[0,1,4,3],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (3472328296227680304,7,[4,0,3,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (12297641735351828480,6,[3,2,1,5],false) := mkSlice (w := 17) stop_B s25_B s25_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,4,3,5],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,6,[1,0,3,5],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (12297829379609722880,6,[1,4,3,2],false) := mkSlice (w := 33) stop_B s26_B s26_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (67555025218437360,6,[0,5,1,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (4222189076152335,6,[0,5,1,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (4042322160,5,[0,1,3,4],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,5,[1,0,3,2],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (18374966855136706560,5,[2,1,4,0],true) := mkSlice (w := 40) stop_B s32_B s32_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,0,3,2],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,3,2,1],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (5787213825698693120,6,[1,3,4],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (361700864106168320,4,[3,1,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],true) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (21845,4,[1,3,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (1157442765409226768,4,[5,3,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_27 : SliceProp true stop_R stop_T (263882790727680,3,[5,1,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_28 : SliceProp true stop_R stop_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_29 : SliceProp true stop_R stop_T (3458817291183992832,3,[5,4,0],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_30 : SliceProp true stop_R stop_T (22518341734236160,3,[1,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_31 : SliceProp true stop_R stop_T (2814792716779520,3,[1,4],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_32 : SliceProp true stop_R stop_T (2814749767761920,3,[1,5],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_33 : SliceProp true stop_R stop_T (2314850209007403008,3,[3,5],false) := mkSlice (w := 21) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[0,1,4,3,5],false),(6148914691236517205,9,[5,3,2,1,4],false),(3689348814741910323,8,[4,0,3,5,2],false),(4294967295,8,[0,3,1,2,4],false),(12297829382473034410,8,[1,4,3,2,5],false),(18374966859414961920,7,[5,2,1,4,0],true),(281470681808895,7,[1,0,3,5,2],false),(1431655765,7,[3,1,2,4],false),(6148914689804861440,7,[3,2,1,4],false),(17361641477096079360,7,[0,1,4,3],false),(3472328296227680304,7,[4,0,3,5],false),(12297641735351828480,6,[3,2,1,5],false),(11574427654092267680,6,[1,4,3,5],false),(264913582878960,6,[1,0,3,5],false),(12297829379609722880,6,[1,4,3,2],false),(67555025218437360,6,[0,5,1,4],false),(4222189076152335,6,[0,5,1,4],false),(4042322160,5,[0,1,3,4],false),(281470681743360,5,[1,0,3,2],false),(18374966855136706560,5,[2,1,4,0],true),(3689348813882916864,5,[4,0,3,2],false),(6148820867675914240,4,[5,3,2,1],false),(5787213825698693120,6,[1,3,4],false),(361700864106168320,4,[3,1,4],false),(1426085120,4,[1,2,4],true),(21845,4,[1,3,2],false),(1157442765409226768,4,[5,3,4],false),(263882790727680,3,[5,1,0],true),(252641280,3,[0,3,1],false),(3458817291183992832,3,[5,4,0],true),(22518341734236160,3,[1,4],false),(2814792716779520,3,[1,4],false),(2814749767761920,3,[1,5],false),(2314850209007403008,3,[3,5],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 298 [0x10b10810f1012002,0xb00d00d10a009100,0x2001700700310500,0x900211011610e1,0x1019108004110018,0x3211802001a00c12,0x11701021702021a0,0x403231a032014031,0x3211503201a00f00,0x22703221a0201140,0x131a032318020010,0x1213202012400a12,0x300120320141320,0x8030217041120027,0x1a00e03221803201,72082895708619280,0x8031217031121021,0x4202203111103031,0x1210110321190300,0x1020318031120026,0x713121905312102,0x270100321280011,0x7020316001041220,0x1003232804312002,0x503311200410110,0x2110065121043031,0x4102105203112103,0x1100540321200531,0x1211054331121031,0x3202802034202603,0xc0210312210100,0x2331120042031320,0x2003221004331105,0x311412210201311,0x31310051332120,0x2004301103213112,0x511322200511320,0x1120320021043321,0x3131103113232003,0x323100433213200,0x3320065020131130,0x3232004111102114,0x1200540211200511,0x1120020016054321,0x2005223112005213,0x1100213100420310,0x331130043310021,0x2004312112006425,0x431213200432213,0x1043021052031120,0x3132005403112002,0x311200413110321,0x42010032010042,0x4232006314203133,0x210503321200311,0x5142031330051143,0x2006504312113006,0x320413200430213,0x30310051142020,0x4031002031002011,0x200311270423100,0x1143321053141221,0x4301005213132003,0x1431210541210210,0x1220050031120031,0x1105314202004203,0x310300301100432,0x43121020065142,0x2122006534312103,0x653431212300431,0x1330120052310120,0x3032005233012005,0x1200521303200511,0x51120320051320,0x5114302005214132,0x1433200521430200,0x2020052143320051,0x1005114232005014,0x3311300413100101,0x2050031130054050,0x2006524203113005,0x1300310110531213,0x2331130064020131,0x2005224132106524,0x322413200413323,0x1330041130227000,0x5314132006513204,0x2110613531420300,0x3320054020120041,0x3112104333105014,0x1413210532210210,0x60142031130053,0x5124302103214132,0x1210310531423200,0x4150331130054131,0x3006522033113006,0x1322200600311323,0x61332131130031,0x5114203005423032,0x530513420320632,0x3131054153121031,0x4203000513112104,0x1420313300633511,0x1031154221031061,0x4203006514312103,0x511420300631511,0x3131021043221063,0x5104212306312104,0x2210210210431210,0x52354331130054,0x4112106114203113,0x651413323300520,0x3130064051132030,0x5134313006205134,72681035133945379,0x32121320051120,0x4133133005003212,0x620311433310622,0x1043231030020022,0x2105334112106312,0x1210311410522430,0x3121043141073364,0x2104333123106416,0x2313210532200220,0x61343121130052,0x2103106425113203,0x1520311300653431,0xe063354121031021,0x2104333122101031,0x543321200411312,0x42032054232220,0x3004332122906223,0x3210310321211311,0x4121043331065143,0x3005005104203206,0x1101200620311423,0x1221032021322031,0x3102113112005413,0x1300490631413301,0x3221051063121021,0x4313108337114005,0x3311433310620311,0x1223052230022064,0x6305114204002102,0x13233001011e0631,0x112003031d064031,0x4204003021005423,0x210220633632511,0x1060332131130020,0x2104106204113123,0x3302200733651400,0x1120054131021021,0x2005023232203013,0x3431213300300213,0x1143320021316061,0x3222003214332003,0x200431322200433,3298803589187]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,8,9,10,12,13,15,19,23,24,25,27,29,31,35,38,39,40,41,42,43,44,48,49,52,53,56,57],[0,1,5,14,16,17,18,20,21,22,26,28,30,32,33,36,37,45,46,47,50,51,54,55,58,59,60,61,62,63])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,512,1024,4096,8192,32768,524288,8388608,16777216,33554432,134217728,536870912,2147483648,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,2,32,16384,65536,131072,262144,1048576,2097152,4194304,67108864,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 298 298 1073741823 31 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf000f000f000f000,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0x3333000033330000,0x3300330033003300,0xfcccfcccfcccfccc,0xffffccccffffcccc,0xfffff000fffff000,0xf0c0f0c0f0c0f0c0,0x3333333300000000,0xcccc0000cccc0000],[0xfcccf000fcccf000,0xff000000ff00,0xffccccccffcccccc,0xffffff00ffffff00,0xffffcccccccccccc,0xffff000000000000,0xffcc0000ffcc0000,0xfffff00000000000,0xffffffffcccccccc,0x5544554455445544,0xff000000ff000000,0x3333300033333000,0xfff00000fff0000,0xccc0ccc0ccc0ccc,0xff000000ff0000,0x5555500055555000],[0xffccff00ffccff00,0xffffaaaaffffaaaa,0xffcc0000ffcc,4294901760,0xffffff0000000000,0xffffffffff00ff00,0xf0f0f000f0f0f000,0xaa88aa88aa88aa88,0x5555550055555500,0xffff00000000,0xff00ff00000000,0xcccc0000cccc,4294963200,4294967040,0x3333330033333300,0xffffffffffff0000],[0xcc00cc00cc00cc,0xffccffcc00000000,0x5444544454445444,0xccccffccccccffcc,0xf000f0f0f000f0f0,0xeeeeeeeeeeeeeeee,0xf0000000f000,0x3333333333003300,0xff00ff0000000000,4278255360,0xff00cc00ff00cc00,0xcc00cc00cc00cc00,0xffffaaaa00000000,4294945450,0xffffffffaaaaaaaa,0x5555555500000000],[0xfcccccccfccccccc,0xfccc0000fccc0000,0x3300ff003300ff00,0xffff3300ffff3300,4291624908,0x5444500054445000,0xddddccccddddcccc,0x3000300030003000,0xffffff00ff00ff00,0x5555000055550000,0xccccc000ccccc000,0xccccccccffffcccc,0xa888a888a888a888,0xcccccccc00000000,0xaaffaaffaaaaaaaa,0xffff0000cccc0000],[0xffaaffaaffaaffaa,0x3030f0f03030f0f0,0xfff0fff00000000,0xfffffffff000f000,0x3333222233332222,0xfcccfccc00000000,0x5500550055005500,0xcccc0000ffff0000,0xffffffff55005500,0xaaffaaff00000000,56075948667648,0xf030f030f030f030,0xccff0000ccff0000,0xffffaaaaaaaaaaaa,0xf000f000f0f0f0f0,0xf333f000f333f000],[0xfccc0000fccc,0xffff0000ff000000,0xf0000000f0000000,0xfaaafaaafaaafaaa,0x3333330033003300,0xccffccccccffcccc,3435973836,0xffffffff54445000,0xaaaaa000aaaaa000,4241292492,0xffccffccff00ff00,0xfffffccccccccccc,0xffffcccc00000000,0xffffffff33003300,0xff00cc00ff00cc,0xffccffcccccccccc],[0xf0c0f000f0c0f000,0xafffafffaaaaaaaa,0xff00cc00cc00cc00,0xf000f00000000000,4026593280,0xffff0000cccc,0x3333333333330000,0xccccffffcccccccc,0xccffccffcccccccc,0xfccffccffcc,0xffccaa88ffccaa88,0xfffff000ccccc000,0xffffccccffcccccc,0xffff330033003300,0xffffffccffccffcc,0xcc00ff00cc00ff00],[0xffcc00ccffcc00cc,0xffffffff55445544,0xaabbaabb00000000,0x5000500050005000,0x3333333330003000,0x333000003330000,0xffff0000ffff00,0xcccccc00cccccc00,0xfcccf00000000000,0xee00ee00ee00ee00,0xffcc0fccffcc0fcc,0xffccffccffcc,0xffffccccfccccccc,0xf333f333f000f000,0xfffff000f000f000,0xf000f030f000f030],[0x33330000333300,56075093029632,0xeeee0000eeee,0xffff3333ffff0000,0xccffccff00000000,0xaaaaaa00aaaaaa00,0xfffffcccfffffccc,0x4444444444444444,0xffffffff50005000,0xafffafff00000000,0xffff0000ff00,0xccccf000ccccf000,0xffffc000ffffc000,0xffffffff44444444,0xbbbbbbbb00000000,0xaa88ffccaa88ffcc],[0xffffcc00ffffcc00,0xfff0ccc0fff0ccc,4294954188,0xfff0fff0ccc0ccc,0xfcccfccccccccccc,0xffff0000f0000000,0xff003300ff003300,0xccccccccffccffcc,0xeeeeeeeeaaaaaaaa,0xffcccccc00000000,0xff00ff00ffccffcc,0xf0f0f0f0f000f000,0xabbbafff00000000,0xfccca888fccca888,0xfccffcc0fccffcc,0xffff5000ffff5000],[0xffffffff0000,0xffff0000f000,0xdcccdcccdcccdccc,0xf000c000c000c000,0xfffffcccfcccfccc,0xfff0ccc0ccc0ccc,0xff33cc33cc33cc,0xeeee0000eeee0000,0xfffff0c0fffff0c0,0xf3f00000f3f0000,0xccccccccfcccfccc,0xcfffcfffcccccccc,0x333033300000000,0xff00cc00cc00cc,0x5544550055445500,4291611852],[0x33333300000000,0xffff00ff00000000,0xff33ff00ff33ff00,0xff00ff00cc00cc,0xff33ff33ff00ff00,0xff00ff00ffffff00,0xfcccf00054445000,0x3333100033331000,0xefccefccefccefcc,0x3330fff00000000,0xffcc1100ffcc1100,0xafccafccafccafcc,0xfccccccc00000000,0x333333300000000,0xf000f030f030f030,0xa888a000a888a000],[4241289216,0xfccc0cccfccc0ccc,0xffffffff54445444,52777363451904,0xeee0eee0eee0eee,0xfff0aaa0fff0aaa,0xf555f000f555f000,0x33cc33cc33cc33cc,0xffff3000ffff3000,0xccccfcccccccfccc,0xcfffcccccfffcccc,0xfffff000ffff0000,0xffff0000fffff000,0xfff0fff0fff0000,0xf000f000fffff000,0xff330000ff330000],[0xffff000033000000,0x3333cccc3333cccc,0xff00ffff00ff00,0xffffccccff00cc00,0xffffcccc0000cccc,0xffffffccff00ff00,0x33330000ffff0000,0xfcccfcccf000f000,0xffff000033330000,0x3333ff330000ff00,0xc000c000c000c000,0xff44ff44ff44ff44,0x33333300003300,0xffffffffffcccccc,0xee00ee00ee00ee,0xf0a0f0a0f0a0f0a0],[0xccffcc00ccffcc00,0xff00ff00cc00cc00,0xcc00cc00ff00ff00,0xffffffff0000ff00,0xff00ff00ff00,0x33003300ff00ff00,0xff00ff0033003300,0xff000000ffff0000,0xffffff00000000,0xffffccccdccccccc,0xffff000054440000,0xffffccccf000c000,56079384641484,0xffff0000ffff000,0x3333300000000000,858992640],[0xffccffcc0fcc0fcc,0xfcccccccffffcccc,0xffff3300ff003300,0xffff3300ffcc3300,0xfcccfcccfccc,0xfffffccc00000000,0xffff0000fccc0000,0x3333003333000000,0x333333ffcccccc,0xf010f010f010f010,0xccccffeeccccffee,0x3333110033331100,0xff33aa22ff33aa22,0xffddffccffddffcc,0xfdddfcccfdddfccc,0x55dd00cc55dd00cc],[0xffffcc00cc00cc00,0xffff00ffcccc00cc,0x3222322232223222,0xfaaa0000faaa0000,0xfaaa0000faaa,0xafff0000afff0000,0xcfff0000cfff0000,0xfff0000ffff0000,0xffff00000fff0000,0xffff0fffffff0000,0xf0000000ffff0000,0xffeeaaaaffeeaaaa,0xf000fffff000f000,0x5555504055555040,0xeeffeeffaaaaaaaa,0xffffff00cccccc00],[0xffffff000000ff00,0xffffffff55445500,0xaabbaaff00000000,0x3333ff003333ff00,0xccccff00ccccff00,0x3333ffff3300ff00,0x3333ffff33330000,0xccccffffcccc0000,0xff33cc00ff00cc00,0xccccffffcccc,0xffcc0000cccc0000,0x3300330033333300,0xffff3333ff003300,0xbbbbaaaa00000000,3149638314,0xf000f000f030f030],[0xf030f030f000f000,0xccccffffcc00ff00,0xffcc0000cccc,0xffccccccff000000,0xccccffcc0000ff00,0xf000f000fcccfccc,0xff333333ff000000,0xabbbabbb00000000,0xfffffffffcccfccc,0xfcccfcccfccc0000,0xfccc0000fcccfccc,0xf3330000f3330000,0x3333330033330000,0x3333000033000000,56294136361728,0xccccffffccccffcc],[0x3333000033333300,0x3333003333330000,0xffccccccffffcccc,0xccccffccffccffcc,0x3333333300003300,0xaaffaaaa00000000,2868882090,0x33000000330000,0xbb00bb00bb00bb00,0xffff4444ffff4444,0xbbbb0000bbbb0000,0x3322332233223322,0xffaa0000ffaa0000,0xffaa0000ffaa,0xddccddccddccddcc,0xffff5500ffff5500],[0xaaff0000aaff0000,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0x33ff000033ff0000,0xfaeafaeafaeafaea,0xff00ff000000ff00,0xffff00ccffff00cc,0xbbaabbaabbaabbaa,0x3000f0003000f000,0xff00cc00ffffcccc,0xff00ffccff00ffcc,0xbbbbaaaabbbbaaaa,0xf030f000f030f000,0xffffffff33330000,0xccccffff00000000,0xffffccccffff0000],[0xffff0000ffffcccc,0x3fff00003fff0000,0xffffff00ffff0000,0xff0000ffff0000,0xffff0000ffffff00,0xffff000000ff0000,0xffff00ffffff0000,0xffaaaaaaffaaaaaa,0xffffffffff000000,0xcccccc00cccccc,0xcccc00cccccc00cc,0xaaffaaaaaaffaaaa,0xcc00cccccc00cccc,0xffffffff00ff0000,0xff00ffff00000000,0xff00ff00ff000000],[0xff000000ff00ff00,0xccc3fcc3fcc3fcc,0xfff3ccc3ccc3ccc,0xfff3fcc3fcc3fcc,0x5577500055775000,0x5577504055775040,0xffcc5000ffcc5000,0x33f03300000000,0xffff3300f3003300,0xab00af00ab00af00,0x5555555554445000,0xabbbafffaaaaaaaa,0xdddddccc55555000,0x3fff3f003f003f00,0x5777544457775444,0xffff544454445444],[0x333fccc0333fccc,0x3330333fcccfccc,0xcfffcf00cf00cf00,56075143361280,0x5555544454445444,0xf333f222f333f222,0x333022203330222,0xf333a222f333a222,0xf0d0f0c0f0d0f0c0,0xddd0ccc0ddd0ccc,0xa888fccca888fccc,0x5ddd0ccc5ddd0ccc,0xffffcc00ff00cc00,0x33cc000033cc0000,0xcc330000cc330000,0xffff554455445544],[0xfcc0fccffccffcc,0xfffff0c000000000,4294963392,0xffff0000f0c00000,0xafbfafbfaaaaaaaa,0xfffff0c0f0c0f0c0,0x33ff3300000000,0xffcc3300ffff3300,0xccffcc00cc00cc00,0xfaeafaaafaeafaaa,0x5040500050405000,0xeeffaaffaaaaaaaa,0x3300cc003300cc,0xdccc5000dccc5000,0xfeeefaaafeeefaaa,0xfffffffffcccf000],[0x3333f0003333f000,0xfcccf000cccc0000,0x3333ffff3000f000,0xcccc0000fcccf000,0xfcccf000fcfcf0f0,0xff33ff00cc00cc,0xff00cc00ff33cc00,0xffffffccff00ffcc,0xfccc3000fccc3000,0xffff3333f0003000,0xf333f00000000000,4080267264,0x7333500073335000,0xf333f00033330000,0xccccffffc000f000,0x33330000f333f000],[0xf333f000fffff000,0xfcccccccf0000000,0x33333000fffff000,0xccccfccc0000f000,0xddddddcc55555500,0xfffff000fcccf000,0xfffff000f333f000,0xfffff00033333000,0xfcccf000fffff000,0xf3333333f0000000,0xccccc000fffff000,0x3333f3330000f000,0xccccfeeeccccfeee,0xffffc00000000000,0xffffc000c000c000,0xab00ab00ab00ab00],[0x5555544455555444,4294966476,0xabbbaaaaabbbaaaa,0x5555555554445444,0xffff0000fccc,0xabbbabbbaaaaaaaa,0x333033303330000,0xfcccfcccfffffccc,0xfcccfccc0000fccc,0xfcccfffffcccfccc,0xffff0ccc0ccc0ccc,0xf333f333f3330000,0xccc0cccffff0ccc,0xcccffff0ccc0ccc,0xffff300030003000,0xfffff0000000f000],[0xfccc0000cccc0000,0x333000033330000,0x3333300033330000,0xccccffffccccfccc,0x3333000003330000,0x3333000033333000,0x3333033333330000,0x3333300030003000,0xf333f333f333f000,0xccc0ccc0fff0ccc,0xccc0fff0ccc0ccc,0xffffffff55444444,0xaabbbbbb00000000,0xffeeeeeeaaaaaaaa,0x5555555555444444,0xcccc0000cccc00],[0x3333330000003300,56075952009984,0xffffffccccccffcc,0x5444544454545454,0x5555500055555050,0x3333300033333030,0x5555554455445544,0xf0f0f0c0f0c0f0c0,0xf0c0f0c0f0f0f0c0,0xeeeeee00eeeeee,0xee00eeeeee00eeee,0xf040f040f040f040,0xf444f444f444f444,0xff444444ff444444,0x44ff444444ff4444,0x3322ffaa3322ffaa],[0xcc88ffaacc88ffaa,0xddcc5500ddcc5500,0x7733550077335500,0x33ff22aa33ff22aa,0xccff88aaccff88aa,0xffcceeccffcceecc,0xccffcceeccffccee,0xf000f050f000f050,0x2200330022003300,0x3311330033113300,0xf050f000f050f000,0xeeccffcceeccffcc,0xdd55cc00dd55cc00,0x7755330077553300,0x33ff330033ff3300,0x33ff33ff33003300],[0xccffccffcc00cc00,0x33ff33ff33ff0000,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0xfffffffff0c0f0c0,0xf3f0f3f00000000,0xccffcc00ccffcc,0xcc00ccffccffcc,0xffccffcc00cc00cc,0xf0f0f0c0f0f0f0c0,0xf0c0f0f0f0c0f0f0,0xffccffccffcc0000,0xffccffcc0000ffcc,0xffcc0000ffccffcc,0xffff00cc00cc00cc,0xff33ff33ff330000],[0xcc00ccffff00cc,0xccffff00cc00cc,0x3000f0f03000f0f0,0xccffccffccff0000,0x33003300ffff3300,0x3300ffff33003300,0xaa88aa00aa88aa00,0xffccff0000000000,4291624704,0xbbaaffaabbaaffaa,0xffffffff3300ff00,0xccff00ff00000000,0xffccff00cccc0000,0xcccc0000ffccff00,0xccff00ffcccc0000,0xffcccc00ffcccc],[0xff00ccccff00cccc,0xff00ccffffcccc,0xffffcccc00ff00cc,0xff00ff00ffffffcc,0xf000f0c0f000f0c0,0xf000fcccf000fccc,0xff00ffcc0000cccc,0xccccff00ffcc,0xffccff0000cccc,0xc000f000c000f000,0xff33ff0033330000,0x33330000ff33ff00,0x33ff00ff33330000,0xf0c0f0c0f000f000,0x33333300ffffff00,0xccffcccc00ff0000],[0xffffff00cccccc,0xff00ffffcc00cccc,0xf000f000f0c0f0c0,0xff000000ffcccccc,0xffffff0033333300,0xff00ccccffcc,0xff0000ccffcccc,0xcccccc00ffffff00,0x33ff333300ff0000,0xfeeefeeefeeefeee,0xffff0cccffff0ccc,0xccccccc0ccccccc,0xffeeeeeeffeeeeee,0x5544444455444444,0xffffff0000ff00,0xffff00ffff000000],[0xffffff00ff0000,0xff00ffffff000000,0x3333330000000000,858993408,0xfcfcfcccfcfcfccc,0xc0c0ccc0c0c0ccc,0xfffffffff0f0f000,0xf0f0fff00000000,0xff0000ffffff00,0xffffff0000ff0000,0xff00ffffff00,0xffffffffccccffcc,0x3333003300000000,0xccffcccc00000000,3439316172,0xccffccccffffcccc],[0xffffccccccffcccc,0xccff0000cccc0000,0xccff0000cccc,0xfcccfcccfcfcfcfc,0xccc0ccc0c0c0c0c,0xfffff000fffff0f0,0xfff00000f0f0000,0xf0f0f000f000f000,0xffccffccffcccccc,0xccffccffccffcccc,0xf000f000f000f0f0,0xffccffccffffffcc,0x3300330000003300,0xf000f000f0f0f000,0xffccffccccccffcc,0x3300333333003300],[0xf000f0f0f000f000,0xffccccccffccffcc,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xffffffccffffffcc,0x3300000033000000,0xff00ff00ff0000,0xff00ffffff00ff00]]
def stop_P_3 : List (List Nat) := [[268]]
def stop_d_3 : List (List Nat) := decS stop_W 1 [50815556804]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := stepQ (nl := 0) (nx := []) (decH stop_P_3 1 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[298,60,268]]
def stop_d_4 : List (List Nat) := decS stop_W 2 [0x79cc51bd4d7d0cc5,236784596]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := stepQ (nl := 1) (nx := stop_x_3) (decH stop_P_4 4 [513]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 2 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[60,40,22,298,0,299]]
def stop_d_5 : List (List Nat) := decS stop_W 16 [0x6a03d627d953e7d6,0x6e91506a03d62150,0xa03d6e91510d303d,0xe91532a03d621532,0xf7dcc52532a9abc6,0xe1d1479036d62179,0x8d6e1d14f3d0cc6,0x4d7d0cc6e1d140cc,0x1d1bd4790cc6e1d1,0x392e62b915382e6e,586055315497280]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := stepQ (nl := 2) (nx := stop_x_4) (decH stop_P_5 12 [58287540147201]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 16 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[0,4,8,1,22,3,2,60,15,43,82,306]]
def stop_d_6 : List (List Nat) := decS stop_W 217 [0xcb38727d9604d387,0x621718d503727d95,0x9001d36f0d147903,0x3727503b0d3a7147,0xd5033a7239713d50,0x4c63c14790362713,0x941946d037147903,0x33a7239446d03623,0x239419dc36275dc0,0x7c5ea62177c50ea7,0x2e62150ea56d6217,0x62175ea2a621750b,0x490c2e62114d50ea,0xa62177c500a7214,0x621750a2a62177c5,0xd1750372114d500a,0xd72295039abc722b,0x5033bd7229150324,0x6211c60324d72291,0x389abc7239738ec,0x5037f9217532a725,0x2177c53597223d17,0x3592a7217506a597,0x621d95028d372175,0xd7d9503721753e7d,0x4d7217d2e5037266,0x39177c3621503ec2,0x48d72177c38d5372,0x178b7c5372177c53,0x4bd6218b50356d72,0x217510df1d621703,0x10d6a62175f1d2a6,0x6a721756a2a62175,0xe917506a62e91750,0x8b506a717506a3b6,0x362e917510d37217,0x510d33b6e917510d,0x32a62e917532a717,0x6217532a3b7e9175,0x532a5bd717532a3b,0xa6217532a6bd7217,0x27532a9a627d9532,0x32abc72178b532a7,0x72395039abc72175,0x5033b7239150303d,0x39e9150303d7e917,0x3e2e7218b14d5037,0x33a9abc72114d50,0x5036234d17503725,0x2178bd50371c97bd,0x14490371750376d6,0x9729bd15036234d,0x961d3096233d1503,0x362391938096211,0x11944d30962abd15,0x972391193590972,0x1953097218c5030d,0x62150309bbd72b91,0xc309623911930d09,0x119c0d3097239198,0x96243d119536239,0x3d1534a6254d1193,0x30972f2e1503624,0x9158d03097234d15,0xd06a6217a506a62b,0x29147968d6217a72,0x5d36f4d14790362,0x214f3d50cc714790,0x14790362147906a6,0x386d61479033b6e9,0x621479082d624790,0x9036d36e1d147903,0xc72179003ecc6147,0x790cc6e1d214790c,0x1479036dcc7e1d14,0xcc71479036dcc62,0x4f3d0cc621479f3d,0xd6214790cc78d721,0x479013e62140cc08,0xfa621479023e621,0xb6ba147903621479,0x4790315d61479034,0x4193721479050d62,0x3d2945037f923929,0x722960d464d03722,0x930d622948c5030d,0x9419302d72392941,0x72291503b1d72392,0x450387211c603b1d,0x62e94525d037223d,0x4506a87e94525d03,0x83b7e94506a862e9,0x2112d7c536e94503,0x533e062112d506a6,0x37223d1419037214,0x35d503623de91450,0x30d62150343e62fc,0x488d030d623948c0,0x96d072145053e621,0x5f7d09b798d14195,0x721195f7d9b62119,0x1450623914c0d09b,0xb62b914509b7263e,0xe948c50362fc1509,0x6a72141910df1d6,0x9141906a62e91419,0xd362e9141910d37e,0x419033b7e9141910,0x6214c0d88d037e91,0xd48c50362450373e,0x371d7ba48c5036cb,0x2fc50371d62b9450,0xc0d50361450383e6,0x2b91419a6d37dbd4,0xb1d62b91195311d7,0x91534a11d7211953,0xe0362153b1d4a62b,0x222d14506a721593,0x14506a72fc1506a6,0x7fce91506a622de9,0x4510d372b914506a,0xde914510d37222d1,0x2a7222d14532a722,0x14532a722de91453,0xb722d145033b72b9,0x4d1503721503b1dd,0x34d1503a3e7253d3,0x374d72199535b62,0xb72150374d621995,0x15ab3eb6215ab03e,0x84d721503ebebd72,0x14a6d037233d1503,0x253d15a6d0372b6d,0x311d72b91450b3e7,0x3c6da8d72b6d150,0x7253d1503a8d7214,0xd84d721503c6d11d,0x94603fbd721503b1,0x3d6d714603fbd619,0x92d603d6d72b9160,0x311d721603d6d621,0x3d6d11d72b9158d0,8544]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := stepQ (nl := 16) (nx := stop_x_5) (decH stop_P_6 386 [0x404053409370820f,0x1328101364304343,0x1531313101010818,0xf01f0f01012001f,0x10130a21fa21f31f,0x23b21f2312310180,0x1f1231420f2c21f1,0x120f21f13e21f2d2,0x1f5031f031f6031f,0x1101f5e21f420fb2,0x21fd21fc21f5101f,81082477300482559,0x1012010210916261,72638205173715225,0x3409371014025192,0x907320201312010,0x31f3070820f34093,0xf431f331f297301,0x1f531f29370731a4,0x3404290429631f43,0xf4331f74a40f140,0x4431f7417034171d,0xf3202013123432,0x903018012f0f0217,0x1402056310201310,0xf3010f0181812812,0x10610160820f0010,0x301030201012020,81082462805033217,0x191010930f426201,0xd01f2731f18e0f2,79112129630831106,0x1f25831f19160191,0x811f3831f0651093,5935660634911]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 217 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[0,4,1,2,3,8,22,23,15,9,16,43,12,34,5,7],[42,45,41,24,6,37,57,50,39,82,33,74,60,40,66,36],[20,206,70,67,194,17,117,30,211,369,379,232,440,445,464,299],[26,201,64,324,328,329,332,340,377,380,381,382,384,385,404,405],[406,427,433,434,58,495]]
def stop_d_7_0 : List (List Nat) := decS stop_W 134 [0x5cb387217604d387,0x3827d946cb388217,0xe6d037217d9604d0,0x721718d460382175,0x50394d72118d4603,0x38217503b8d7217,0x40cd0387217d95cb,0xb8d724503894d721,0x5d14bb0362141903,0x7903714bb055d364,0x21451cd0372170d4,0x1750362145032cd7,0x937f0d17a6036f0d,0xd1450387f0d14506,0x1d36175001d36f0,0x14506901d3717a60,0x3d0d7145001d387,0x2174503b0d821479,0x3b0d8217503b0d7,0x144903b0d7217449,0x750372113d450372,0x728a75033a72398a,0x7d95038217503c8d,0x3621713d503728a1,0x37175034c63c1750,0x14490362113d4490,0x1d0361449034c63c,0x71421d034c63c142,0x3b0d097213cd4503,0x4c63c15030962150,0x3c140380d6150309,0x7a5037140380d4c6,0x28a17a72d03728a1,0xa6034c63c17a6036,0x9c4c63c16039c617,0x3728a14790371603,0x506934c73c145069,0x384c73c145038714,0xe7214c3e50371450,0x9503b0d8214503d3,0x72394503b0d72141,0x41903724503b0d3a,0x141946d50382398a,0x9503721446d50372,0x714195034c73c141,0x3c8d4a7214e3e503,0xc73c145034a72140,0x19946037145034a4,0xb03619946034c73c,0x3814bb034c63c14b,0x175dc03721745dc0,0xc037217449dc0382,0x215dc0309721449d,0xc037214cd45dc038,0x4195dc038214f3ed,0x34a7214195dc3721,0x45cd5dc0382145dc,0x4e72145cd503721,0x23945dc037214503,0x365d7245dc033a7,0x7214490365d72175,0xd8d503721450365d,0xa7239750300d7217,0x5036cd72750300d3,0xe721419d8d037214,0x190300d721450314,0x3721450324e72394,0x479036c75c214790,0x37275d81d4603721,0x3e8d44e7234e1460,0x214654e3e8d72146,0x750ea727cd145037,0x822914490ea72291,0x60ea7229171c60ea,0x229d9460ea72171c,0x60ea8229460ea9a7,0x76063dea72291994,0xea8721750ea8721,0x72460ea89a721449,0x91d0ea721750eaec,0xb72391750ea72175,0x750ea3a721750ead,0xd72f6d14490ea721,0xea897214490ea07,0x683d1750362173d6,0x5093d3683d144903,23]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 818 [0x4a21f2024a0e9202,0x6b02ba0ba0ba0420,0x212a21f06bb9a21f,0x204a2c21f04a2310,0xa430c21f40242434,0x16b05314a204a04,0x50104a02023104a,0x3a16912010307b1,0x2594240408022906,0x2d21f02ca4245924,0x9027904207927904,0x21f0262424025947,0x906f90262062042e,0xa02a2e21f60d21f2,0x2342401020604022,0xce0f0f21f20ba2ba,0x2308b6404040302,0xf40404031f05902,0x315131f02f21f37d,0x1099419941439415,0xb0f0404131f031f2,0x2190991940242025,0x3230323030439020,0x193234030230402,0x439404024040b93,0x392b942439404024,0x601060926060b932,0x42231f02331f231f,0x20392331f026260,0x2056541312020626,0xff21f30230202060,0x531f431f202302d0,0x860f01431f20610,0x6531f0860f023046,0xf2305b0f02389304,0x19201902019305b0,0x2304202020230230,0xb902020392023020,0xa20405a03b930303,0x1f2432045912012f,0x3230230202e01f63,0x2020125a3020205a,0xa012731f1010cd0f,0x323130508d0f0205,0x994631f02731f02,0x3040430410499141,0x1240123159930499,0x1041201631f30404,0x31f2313041041050,0x6062023120201017,0x260603a12601062,0x7b051043107a37a,0x1e901fa040d90431,0x1f04194549181852,0x24911f03401e90e0,0x424524910b92498,0xa101240b94024d0f,0xe91e91ba4191491b,0x2e91ce0f43104101,0x81851e981f01f421,0x5931f831f185e915,0xf58b018a31f18e91,0x419141c31f5e9b31,0x7d0f1818d31f1818,0xf59b157d0f041915,0x9924219b59b40e31,0x242021904994994,0x202da0432309b04,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 161 [0x7500a61449093d36,0x783d144900a683d1,0x3d0a683d1d94600a,0x1449093d0a617509,0xa0961d946093d0a7,0x722917500a721500,0x94600a72171c600a,0xa821994600a7229d,0x500a8722918b4600,0xa872144900a87217,0x8b4600a882d94600,0xa7217500aec721,0x3917500a7217591d,0xa3a7217500adb72,0x199d94600a821750,0xe0d0a7214500a872,0xa7264e1460621460,0xac1750372b914600,0x1d0372acd9460372,0x9721753809721753,0x2917538721d95030,0x75037229d9450372,0x722975033a723929,0x917503821750385d,0x291750390d8a0d22,0x503722917d950382,0x22975039a72297d9,0x9503722917995038,0x8229178b50382179,0x97503822917503bc,0x22917503aa82291c,0x95d822932d175038,0xd944903722917503,0x8229144903bc8229,0xc6038232d171c603,0x1c971c60382178b1,0xabc82291764d0372,0x460324d822946039,0x229146033bd82291,0xb0372178b6063d38,0x8217fb503882175a,0x50389a721750380c,0x8ec721761d503724,0xa723975038721753,0x75a2d03882750383,0x3872175038b2d821,0x82750389a727d950,0x5038bc82178b5038,0x9a72d94490387217,0x8b44903882449038,0x9a821449038bc821,0x389abc828b46038,0xa8f9239175038246,0x503a5d7f92175033,0x2d72160d75037217,0x60d449037217503c,0x389728cd17603721,0xd46039a7260d760,0xd372a4d17503726,0x14490e0d3721750e,0x359821744d50372,0x917503598217591d,0x3a821750359db823,0x174506a721750359,0x9450372174532a72,0x372175039cd7239d,0x7503bcd7217acd50,0x8d37217596d03721,0x7215028d36217502,0x50ccd37266d17503,0x5d36f4d175036217,0x17d9503a3d817500,0xcd0372f8d1750372,0x82391703ec72175d,0x503ec8217d9503ec,0x21c97503ec82178b,0x177c5362177c5037,0x356d621750356d72,0x82391791d0372150,0xf1d72178b591d03,0x23917506a7239175,0x17510d37217506a6,0x32a72175032a7239,0xa7217532a6239175,0x97d9503723917033,0x503823975039a723,0x917503bc8239178b,0x37239e917503823,0x8e917503639e9175,0x5033b7239175033b,0xd037175033b63917,0x21714d5037217509,0x33adb72114d5036,0x372178b503db8217,0xd95033a7217519d0,0x33a8275033a9a727,0x75033abc82178b50,0x74e6217b5d503721,0x7229d17503721503,0x2d03aa7217503ecd,0x37217503b3d7175a,0x750386d721c5d750,0x5036217517d03721,137149]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 1231 [0x2ac0f0499499403,0x2404042323040242,0x2024040202da0420,0x4902f9049030f904,0x9030452020280340,0x2310120212312343,0x530f934021012141,0x2041ff31f0102050,0x2409901013020f90,0x12393041141f2f95,0x101031501213241f,0x424242420231012,0x420524242a00f404,0x4905234356906905,0x4015921050501040,0xa91431020420103,0xa901216914340a9,0x20201f0254009009,0x1050569069050269,0xfa0341f105031505,0xa91490510131304,0x49a9069240501a91,0x4a91a904ab49020,0xa959259159490404,0x94019439041a0434,0x41f491fa03434ab2,0x41f49d9fa01d9295,0x345049010294036,0xa83490de0f834294,0x9027b0490741f497,0x90b94ab7a43404,0xf4030b9741f541f1,0x132101243641f011,0xa520121050420123,0xbb10208a20134108,0x5010569169bb5012,0x49121a12126a0120,0x12121a91a96b4141,0xcb13421412cb1012,0x34020212a9141410,0xa41f693cb4121342,0x3131531031b41f34,0x2390141d93193915,0x31341d9339020390,0x1294020412131312,0x4542912941294294,0x42904269db042941,72502776515122207,0x30205e910104a94,0x2041501010210503,0x2108128121025825,0x44a4325901921999,0x1010e9419944a1e9,0x4a594a40f41f4594,0x8b034594a594a99,0x1f0051f269208b99,0x312103404251f15,0x4395923925999191,0xff41f1251f040259,0x34058a2050439151,0xb205021031695010,0x905269152690569b,0xf505280405021a41,0xf831f04040808351,0x259db3a910159f31,0x80804341a959259,0xa9593041f01931f8,0x651f3551f101eb59,0x32125920313751f1,0x3851f1592a31f124,0x1f1eb02125925921,0x51f21901a751f095,0x51fa51f599014198,0x1fc51f540119041b,0x61f3f51fe51f1d5,0x2d41f320599e9992,0x51f210313161f130,0x61f261f18a5c51fa,0xf25234252461f293,0xb51f21695e41fa41,0x61f661f561f1d51f,0x61f26921052861f7,0x1c31f1f0f0a61f9,0x1021f0f01f0f141f,0x1fd61fc61fb61f10,0xb61f5010159210e6,0x4f61fc61f5412141,0x4390d61f1a161f40,0x4f61fe61f2934019,0x61f261fe51f4346a,0x51f2400b13071f15,0xb271f1661f361f5f,0x2931940242054190,0xf2190140b00b761f,0x9191861f461f5061,0x4013259012120503,0x259241f10d31f180,0x8010213371f1431,0x1f031471f3159a93,0x371f10101012195,94647357323609349,0x401410571f505159,0x104591904571f16a,0x4f30f4596a459410,73184602067320864,0x29015191f30f4043,0x71f2019153151953,0x1203912392141516,0x9591910159303919,0x771f39591a193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 134 [0xd75037239d175037,0x61c97503b2d721fc,0x7527d0372175082d,0xd03720dd17503721,0x2dd7d9503821751d,0x9a721799d9503821,0x15039abc721d9503,0x175037241d175062,0x4d6254d1750372b9,0x6b1c975037215032,0x349d7217503d2d7,0x37217520d0372175,0x5030baa721759d50,0x50372175e2d03717,0x1744904dd72173dd,0x4903721744932a72,0x4490307d72f6dd94,0x3821d949038972d9,0x904dd62199d94490,0x3621449032a72144,0x490394e684e14490,0x372144903b3d714,0x4490b4e621a4e449,0x9037241d14490621,0xc4e14490372b9144,0xd0372144903d2d72,0x449e2d0372144920,0x8218b73d60389821,0x9a72173d603d4e89,0x1792d60382b94603,0xd0617460376d72b9,0x69d45037241d1421,0x7b7214506a7b7239,0xd2ac15037214532a,0x972ac79d4603742,0x15035b0972ac5038,0x3872ac1503590982,0xca2ac150372ac450,0x460372ac81d46037,0x2531d03809729bd1,0x9821531d0359098,0x35909742d215038,0x721503eb09742d15,0x6030982179d50309,0x2155dd0096233d14,0x8098215b4d038098,0x5038091b8ca21503,0x3d72161d50309721,0x195380972150309c,0x93a7239503809721,0xd215038098250380,0x972150380990d8a0,0x16030972160d5030,0x372abd14603726dd,0xe0d309821e4e460,0x72150e0d30972145,0x3590972144d50309,0x3915035909821195,0x972150359093a82,0x150fa09621da0359,0x3094b6ba15030962,0x962181d503097150,0x3d145037215050d0,0x972b91450309824,0x509b09721195030d,0x9721509b0962119,0x8c50309823911903,0x98218c5030972119,0x30982119c0d5030,0x19530d09621c9195,0x3096211959b09621,0x1198c53097239119,0x9721195309c3d72,0x30937d72119c0d53,0x21c9195309721195,0x6a09621c953094a7,0x96215032a0972150,0x1503093b6e915030,0x309721503b3d097,0x215082d09621c5d5,0x15036243d1503097,0x97241d150096243d,0xd15030972b915030,0x9721503d2d097254,0x2d0309721520d030,0x621da0c4d096215e,0x60fa09721da0fa09,0x97ba160fa0962ba1,0xda030962ba1da030,2977]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 892 [0x1020391303902039,0x541010771f401910,0x2043014313402420,0x101404143871f241,0x4104143912412490,0x61f439cbab4146a3,0x2420104141571ff,0x4c9410102414c914,0x4121414154d9301,0x1f351f1001f42404,0xfb2104141001f54,0x3531502302192401,0x4045913131193919,0x15319931939243d9,0x4040391fb439139,0x1910410542424591,0x541518a105302995,0x3040491431241014,0x71f2373030405340,73205699767930906,0x373030750d930341,0x21974b9042140427,0x991a11f021202fb0,0x303030508a18a532,0x40390452052350c9,0x5050202904505053,0x50201b53501b530,0x3230a50532504025,0x32900a3519532935,0x15300a0c20c90a01,0xf0f23430400c540f,0x3f0f0324240a5043,0x405805053421c025,0x52c12b3101c10143,0x4230a0205692c520,0x3f71f0a313f0f032,0x4043f71f532343d9,0x504040170757a70,0x535291c90529c915,0x13c32932900a433c,0x432b34c69386910,0x23230504344c3429,0x10430c90c9043043,0x304300a0c201b0a0,0xe984040430405405,0x281f8581010e908,0x930230f9080f9085,0xc320692c2050530f,0x1f10691069069054,0xa91505069101028,0x1a341900a430a0a9,0x381f1804051432b3,0x8400a481f5405169,0xf908081581f8e980,0x1f069681f581f030,0x1f10691069101378,0x2b31c1801012b368,0x31013781f1a38315,0x881f1313133c1831,72392985919193104,0xa0309901080a81f1,0x930c90c904053408,0x1f0a0132900a3501,0x5304300ac81f20b8,0xa81f881f5c905c90,0xc909500950c940a0,0x94094304c9300a40,0x3505040ad9381fc,0x90981f50180f4d93,0x92930a339030203c,0x23042020c904043d,2216744322080]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 145 [0xa030971da03094b6,0x27dd160309721c9d,0x3098ba1603094b7,0x30947d82b9192d6,0x216f4e030972b916,0x380d62140fa80d6,0xd6140380d4b6ba14,0xa1d5037214050d80,0x7217a503a3d7217a,0xa503db723917a503,0xd368dd17a6036217,0x17a6057d617a609d,0x717a609dd57d68dd,0x15e7217a05e72d03,0xa72d037217a72d03,0x17a72d03db723917,0x6039c62160fa9c62,0xd9c616039c4b6ba1,0x21625e09c6216050,0x89d62146389d35e7,0x3722914793621453,0x545e03721479a1d0,0x37f4d14506937214,0x903a3d714506905d,0x7214795068d72147,0x14790372147950cc,0x372147903db7239,0x2147903721479a2d,0xd72147903b2d7a0d,0xf3d5038214790390,0x147950378d821479,0x7903721479068d62,0x2147903cc721455e,0x9f3d037214790cc6,0x765e214790372147,0x308d7214790378d,0x72a9147903721479,0xfb79037214790389,0xc7ca21479037214,0x1479031b72147903,0x30b76b214790372,0x721450696a721479,0x450693721450375e,0x3714506933b7e91,0x1485e5037214525d,0x386d721450395e72,0x21450a5e37245069,0x69fa7214506982d7,0x7214503add721450,0x6934b7ba1450693,0xdd72145bdd037145,0x5069315d7214503c,0xdd7214506950d724,0x145edd037214503d,0xe036146069399d72,0x821464d0387214b5,0x45038f9229141953,0x2945033a8f923929,0x8f92d4d145038f92,0x3a5d8f921450385d,0x960d450372291450,0x8f92932d14503822,0x3c5e8229b914503,0x60d41c6038229146,0xf932d141c6038229,0x4d0382b9141c6038,0x460352d8f9229146,0x914d5e603822960d,0x372291fdd4603822,0x450e0d3721fdd460,0x22941c60e0d38229,0xd8229460e0d352d8,0x1903722914195030,0x14190385d7239294,0x372294198c50382,0x1419530d722948c5,0x5372392941936229,0x195302d82294198c,0x140390d85d722914,0x7d03822bd1450372,0x914503eb82291452,0xd0382a9d14503722,0xc2915037229145f2,0x50372145030ed72f,0xc9d29150372b9d14,0x60372c9d11c60372,0x2d1ed460382fc11c,0x22914603b1d82296,0x6038229146032ed8,0xd5d50372e5eb9d14,0x72fc1d5d603721c9,0x30d2b721419f5e53,0x19532b02d8214195,0x2b7206e145037214,0xed1450372c5d4503,0x2b7281d45032b723,0x4504ed3872fc1503,0xd50381450385ed71,0x239450388f921461,249]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 1080 [0x3204032b11f40423,0x5040d81f4042042,0x4a240450303b903,0x81f2401424040439,0x202101009239041e,0x424242424ca42ca4,0x3903a24045024240,0x1f81f24014240404,0x2020210100923904,0xb97a102b90102303,0x9009091f02792601,0x2a1500901791600,0xf906922a02422906,0x392191f02604320,0x2042291f02629279,0x2291f60191f2904a,0xe9152a02a422a02a,0x10419141e913a161,0x391f1f9101021504,0x906c61205c22a013,0xa0601210100927c2,0x5153a13a63a02961,0x290791f790914129,0x13a792903a101a06,0x5631616952a891f6,0x6a11a6a0391f4031,0x3a13a3191a6a11a4,0x161091fe92af92a1,0x612f90163a1613a,0x1f290e90f9622906,0x2a0102a2a91f6099,0xfb91f0f92a2622a0,0x9f91fe91fd91fc91,0xa1f1a1f0a1f1f90f,0xa1f601010103a1f2,0x3a1a291a61a1a1f0,0x4a1f3a2a3a1611a6,0x3a791f7909129515,0x1f3a791a0296a629,0xf61291296a79292a,0x61563a1f1652a5a1,0x60109506a1f22a01,72383745039039007,0x1a6a61a06010121,0x291ea1695153a161,0xa1066a09a1f79091,0x2aaa1f6790792903,0x620261561013135,0x900926107912601,0x927320e81f15c02,0x50f01260416c0234,0x3209202039107c53,0x1050604601a61a01,0xa029791f12791297,0x1f02796a02906a06,0x20416a1f02604189,0x7a1f10123409243,0x418a1f0279126041,0x5350f0132092020,0xf12795350f101ea1,0x6041aa1f022949a1,0x95b9394109022902,0xfeab9140fb910101,0x7918c02310b9140,0x9690ca1f698c101,0x1305103134343450,0x93093509d915a135,0x904909030d95a2,0xf04b98344f0f301,0x4340da1f7b3494e6,0x47a4e60f3da1f23,0x492020497add0f04,0x2de0f4272972977a,0x80ea1fe91850107,0x8c2020201f020501,0x1056906906905927,0x1010ea1f71058f0f,0x7909f0f01a901690,0xa1f1cd0f060090a9,0x90201ffa1f08010f,0x169100b1f1706905,0x1f0179109f0f1010,0x5058f0f01010790b,0x50470701095341f0,0x950490349090530,0x90305ea4904901,0x9074900909c491,0x49105047009d9029,0x90ac49074904909c,74108229471211636,0x37a40090ac9c4909,0x31b70d9800940274,0x691690507080507,0x50301ee0f085ee0f,0xa045050505050750,0x6509071b54050505,0xb1f2370202062620,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 171 [0xed0387245038c2d7,0x872147ed03872146,0x1d5035982a4d4503,0x7239450359882146,0xd03ec72141961d03,0x461d16e503821461,0x721461d50326e821,0xd45038721450336e,0x387f4d1450387266,0x214509b87145005d,0x3871d72394190387,0xc72f8d4503872450,0x14506a872394038e,0x383b7e914503872,0x3724525d0387145,0x450f1d872394525d,0x3882394506a87239,0xe9450387239e9450,0x3b7239450383b839,0x1446e50373945038,0x387214b5d503882,0x214556e037229d45,0x366e7214503b3d88,0x214517d038821450,0x82d87239d450387,0x7214527d03882145,0xa145038721450fa8,0x4503881450384b7b,0x821458ed0372162d,0xe5d0388214503eb8,0x882145050d872145,0x389ed82145f2d03,0x14603899d7262d46,0x91d037214bbf5d06,0x39112d50372112d5,0x33a72112d503db72,0x1476e50372112d50,0xd0372394503d9d72,0x4e9d03db723914e9,0xd3721486e503721,0x45040d6a72147c54,0xe03721450396e721,0x21aed450372145a6,0x6b6e062145bed037,0x7f92391419038214,0x371d82141903a5d,0x419c0d5038f92145,0x38f92145032a8f91,0x145038f939e91450,0x223d14503723923d,0xd3a7f9214519d038,0xc6e14503721403a5,0xd7f919906d460382,0x46ab0372994603c2,0x7239116d5037260d,0x1450372116d5033a,0x7239f9d450372d6e,0x14503723914ced03,0x37214f6e50372e6e,0x4d03ec72141944d0,0x21419509b5982144,0x903598214509b597,0x4190359db8239141,0x714195035902d821,0xc50359821407e503,0x372147c535972147,0x4506a5972145017e,0x7e7214503592a821,0x509d035982145032,0x59821ded45037214,0x45030ad721994503,0x7d82145ab0359821,0x37e0371994603596,0x37214503e7d72145,0x7e45037235dc9450,0x7257e145037235d4,0x9030d72fc1501ad3,0x419030ddb7239141,0xd72148c5030d721,0x30d71d72d4d14503,0x145030dc3d721450,0xed3798d141950372,0x9596d09b8141950e,0x212ad19509b72141,0x9b721195067e9b7,0x50eed9b798d14195,0x7239141909b71419,0xc509b72141909bdb,0x8214509bc3d72148,0x9b721419c0d509b,0x4509b37d7214c0d5,0x6a721c94509b721,0x21419532a7214195,0x19503723948c5037,0xd714195033b7e914,0x1906a723914190f1,0x39141910d3723914,0xc037239141932a72,0x4190371d72394198,0x2391419c0d038239,0x3823914190302d8,0x1419037239e91419,0x2391419033b839e9,0x8d037391419033b7,0x19c0d03db8214198,0xd72141953b3d7214,0x48c5037214195082,0x24198c5030b82d4d,0x5030b72a948c5037,0x8214195077e7248c,0x50372d4d1450302d,0x1950387e7cbd1419,0xd824503c3d71d714,0x371d721450371d02,0x14195097e72c9450,0x7e7fed14c0d50372,557946122]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 1067 [0x2607a0ea7902302,0x201325101c502904,0x1f202301f234024,0x2620602790192024,0x2105692c50102310,0x6012310bb5205020,0x9120921020740f62,0x1210215b1f4b1f00,0x6b1f4b1f7b1f6b1f,0xb017b1f25b1f13b0,0x601020602513b3b3,0x202790103171202,0x2310103126023201,0x9179121020791260,0xa103126010401034,0x93010b939410101e,0x1f29a172a99b1f3a,0x6127a912193241ab,0x45120715029a1565,0x62463a9323171412,0x23a932379b1f3683,0x272320ab1f53bb1f,0x43a9373412075024,0x698c342424314126,0x34313531905cb1f,0xa41f434519134013,0x1f34b031793804b3,0x403b1fca1fb41fcb,0x35304b3bc3793240,0x9315385313530350,0x3534123813048010,0x3131238123801235,0x717159a7019a3025,0x35291413c5891890,0x32101389f9343105,0x191432974c2903f9,0x342a9db363293193,0x7401299a363db636,0x23432d41f3732290,0x363423432973e41f,0x3408028424313434,0xd98051f020af0f2,0x90d98073eb1f70d9,0xd90d9073eb1f70d,0xfb1f509eb1f05347,0x581f52d0f12d0f53,0x181e90c1f15fa1f1,0x8501f61818181c1f,0xf1e9ea1f281f1081,0x1f58d0f6168140c1,0x40101930408f0f2c,0x1010104308041010,0x2301902308015610,0xda20da023893019,0x501902010203c1f8,0xc1f019019530f910,0x1f3020209915c1f4,0x30ac0f023019083c,0xda0238930ac0f32,0xc1f1f91202010da2,0xf910103202010126,0x2c1f010189310f91,86079611067205937,0x30b0f31d0f310b0f,0x81013f9896c1f389,0xc1f20107c1f13531,0x205e9101039c1f18,0x505018a105309913,0x1050890ac1f61010,0x5019890ac1f10410,0xa1bc1f2020103910,0x1fcc1f5c12020102,0xc1f0502bc1f010dc,0xc1f16012502fc1fe,0x16121681f5591590,0x81f6c1f205059102,0x1f290b1f30260277,0x1f015b016ec1f0cc,0x95b06c1fc1f202dc,0x807c12020105b5b2,0x1d1f12159101c1f1,0x893131050231d1f,0x1f62d1f151304105,72221515792277821,0x1f010907904d1f6,0x230991054130906,0x1041050893893196,0x391050198903d1f,0x339102105752d1f1,0x106d1f15d1f01071,0x1f18935309910504,0x19039105808d1f7d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 157 [0x3b7e72dbd4195037,0x50337d02d7241950,0xfa72141950c7e714,0x1419535b72141950,0x34b7ba141950372,0x72141953eb714195,0x419507214195050d,0x2b914195038241d1,0x4190372b91419537,0x72b6d145037254d1,0x1195037214503bbd,0x821419503d2d82fc,0xd5037214190fd503,0x8214503d7e72140f,0x20d3721419520d03,0x141959d037214195,0xe5037214e7e50372,0x14195e2d038214f7,0xd503821408e50372,0x141fd5037214191f,0xa4a723942fd50372,0x214532a4a7214506,0x34a3b7e9145034a7,0x721453b3d4a71450,0xfa4a72145082d4a,0xa7214535b4a72145,0x5034a4b7ba145034,0xd4a721453eb4a714,0x18e1450372145050,0x34a7241d14504a72,0x2fc15034a72b9145,0x49d4a721428e5037,0x721450338e721403,0x348e7214520d34a,0xc8258e1450372145,0x1403ec72b914503e,0x372fc1503ec7254d,0xc38d5038239147c0,0x2147c50348d82147,0xc38d537239147c36,0x62147c5348d72147,75982675013285053,0x721450f1d2a72145,0x6a2a72145010d6a,0xa62e914506a72145,0x14506a3b6e914506,75778486496986791,0x9145010d372e9145,0x32a8145010d33b7e,0x9145032a72e91450,0xa3b72145032a3b8e,0x45032a5bd8145032,0xa82145032a6bd821,0x32aaa821c945032,0x7239c5d450372145,0x14503823981d4503,0x72fc3915037239b9,0x9145038268e14503,0x8e9145033b7222d3,0x503722d39e914503,0x914503db8fc39e91,0x50382fc1503db72b,0x50388e8214b5d78e,0x21450398e7214b5d,0xa8e037234d145037,0x14517d03b8e82145,0x3d8e7214503c8e72,0x72148bd503721450,0x6d450382a9199503,0x199450377d821990,0x3d3d6211a5035b72,0xa7215035b0c72150,0x215ab037215ab035,0x389821503eb897ca,0x145033fd72b91450,0xfd8214503eb4fd82,0xd145037214503eb5,0xfd721456fd037233,0x145038fd72145037,0x6d038219fd450372,0xdb91450382b9145a,0x82b914503a8d82b6,0x3c6d72b914503c6d,0xb91492d503821450,0x11d8253db9150372,0x150311d72b914503,0x1d6214503e8e72b9,0x6215afd03621503b,0x4f8e50371450376d,0x19e721450309e721,0x9e19946037214503,0xfa719946039e372,0x21994635b7219946,0x74d72199460374d8,0xba19946037214603,0x603eb819946034b7,0x82199463eb721994,0x33ad7219946033ad,0x219946050d721460,0x460382149e994607,0x6d460374ad19906d,0x219946059e74ad10,0xd7199460377d67d8,0x3d69e71460377d67,0x603d3d74d724603d,36]
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 1125 [0x18d1f31339135319,0x37d1f89339105019,0x541304105089315,0x1050890141053041,0x1050198904d1f104,0x5089313141313504,0x4389041010130410,0x9410381f1d98c1f,0xf1891015a4015d1f,0x10ad1f14141099d1,0x914169150981f589,0x9101319d0f589018,0x81f1891314104018,0xd1f515899c1f1894,0x18909146d1f1091b,0x2192019201901393,0x1901318060190190,0x3813131371931313,0x7341313753813135,0x9010108907920204,0x7906b0f06b0f0108,0xa105309912127904,0x39130105aa04108,0x3041053041303505,0x5aa041010204105,0x1310534505041301,0x10141d9aa0530413,0xf1aa071012304123,0x15aa091415aa0cd1,0x73123020602dd1f5,0x2104502790231329,0x1f50505075050401,0x63209eb0205053ed,0xa936551f80090092,0xeb03434651f34340,0x3636830090636009,0xf636363551f69b1f,0x20632951f0363651,0x1fbc1f54320452a0,0x5c52b51f523402a5,0x702c51f57320e81f,0xe51fcc1f0d51f523,0x1f70737fd1f26b1f,0x27b1ff51fdc1f00e,0x61f32e1f071e1f,0x1013e1f2010490f1,0xc1f4343206730e1f,0x46c50524e1f261fe,0xf2361ffc1f544b20,0x20397c52290505e1,0x561f2343420461f5,0x2661f52324056e1f,0x3761f23723057e1f,0x56e1f30861f5072,0xf234a61f274961f2,0x17230528e1f1af0,0x13e1f43153803753,0x5a430301098e1fd9,0x1010bc4150e1f09a,0xe1ffd1f400917120,0x9e1f9a030316e1f4,0x9e1f23b0b5b07372,0x1f5e1f1e1f40bc07,0xf59a034b9e1f017e,85850969853399777,0x1a0ae1f101013091,0x15a2601010101040,0x5096509c81f671f,0x91ce1f0be1f40101,73641389250992720,0x737871f323127901,0x803ccee1f0de1f20,0x2cc020343434049,0x4040732cc039de1f,0x1f0f1f1303101040,0xf1f0f1f2f1f3131f,0x3903903101013141,0x15a495043150a349,0x910105095090c49,0x740f125a503f1f49,0xf147309349323040,0x4f1f109d90d0f9d1,0x14f1f76f1f45f1f0,0x15a405d1f0947f1f,0x419f1f8f1f01ad0f,0x45aaaf1f8f1f1009,0x94c91404c95aa131,0x45d0f9f1f15f1f4c,0x40940404c9451491,0x1f340acd1fad1fc9,0x5450c9030af1f7f,0x50950954c95c11f7,0x1fbd1f5c9bf1f50a,0x9ae1f50ac90a9cdd,0x204594594101594c,0x3123531312fb0767,0x20303ca30ca8024,0xf540f20492de1f02,0xc024344920492ee1,0xa31303b90b90b92c,0xcf1f3b983030373c,0xf30df1f3b93b98b9,0x32023df1fb934cf1,607388932]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 33 [0x3ad821603d3d74d7,0x91460fa7214603eb,0x79e72b914635b72b,0x14620d35b7214603,0xd0372b914da0372,0x91460389e8214da2,0xeb82146ab3bfd72b,0x46ab3eb72146ab03,0xd372b9146ab3721,0x603ebebd82146ab2,0x6299eb9146038214,0xb03dfd614bb0cfd3,0x8233d141c603814b,0xa9e6233d1460384d,0x451d0b9e621451d0,0xd821451d03c9e721,0x60382b9192d60311,0x2d6037253db9192d,0xb91460d9e7253d19,0x11d82b914e9e0372,0x7d11d72b9160347d,0xb91458d037216034,0x37214603b1d84d82,143069683920]
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := stepQ (nl := 217) (nx := stop_x_6) (decH stop_P_7 137 [0x1242424230243402,0x4242390397392392,0x300f1f3234323232,0x12f1f31212121f1f,0x13494e60f0303217,0xf0303033f1f540f5,0x40ef1f4111f40140,0x2fff1f4211f4111f,0x3410104142424100,0x2f0102fef1f4030,0x41d81f4140002f42,0x1403010102f41010,2695023948716]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 935 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[0,1,3,2,4,9,5,7,6,12,8,11,23,20,16,22],[15,17,14,34,41,24,42,26,30,18,25,37,19,10,43,27],[45,13,53,33,69,39,29,62,28,50,44,35,36,40,32,38],[57,66,94,65,85,77,84,98,76,71,110,73,64,49,67,122],[148,111,112,205,179,82,48,144,233,145,63,187,80,52,74,46],[70,195,143,462,464,222,475,492,647,657,47,820,58,219,91,60],[194,223,562,602,730,765,83,221,92,299,199,132,90,104,149,406],[150,117,439,443,459,461,463,478,479,493,494,215,123,608,613,620],[178,652,662,663,665,815,824,226,1131,1223]]
def stop_d_8_0 : List (List Nat) := decS stop_W 53 [0x4d03721746cb388,0x821746e6d0382176,0x5cb038217460394d,0x382175cb0372174,0x449cb037217449cb,0x38217d946cb03921,0xb03efd821d946cb0,0x21603095ad72146c,0x4d0388215cb03097,0x21460385ad821460,0xcb038824603894d7,0x372140cd0362145,0x1450394d72145e6d,0xcb37214195cb0382,0x2145cb34a7214195,0x6cb038214503b8d7,0x72146030ae721994,0xbbcb03721461ae03,0xe036212ad5036214,0x372150ffd362142a,0x45010e37200e1450,0xa603745d14503621,0x5d146035a745d141,0x55d37145055d364,0x146055d35a7141a6,0x53e4d72143ae5037,0x7214ae4603721419,0xb03e4d72146035ae,0x72170d503097214b,0x40380d721450320e,0x2170d6039c72170d,0x5069382146036ae7,0x146ad069372170d4,0x50388214607ae372,2191572]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 617 [0xd000d021010591,0x21f102d000da21f0,0x1a21f4b04b2b4bc,93171656790313825,0x1e21f0320204b124,0xff21f02010121438,0x31f0104b04b23031,0x63070239a0283811,0xb99a20201309ab92,0x2d707701f79ab99a,0x1fb99a231fb96020,0x31f3012592131fe2,0x26302023fb023203,0x8303023fb20730fb,0x2804b04d21fc21f0,0x4b805018081331f0,0x18a20208a208108,0x7304b064b0202082,0x1079103030793db0,0xa21f0184b1321050,0x431f41015084901,0xf0531f4b1013404,0x21099102199108bf,0x1f050102d010eb13,0x4b6296da0d906953,0x2050326232431f0,0x41d035069315e21f,0xf131f041d0203070,0x73ea0ea03931531,0x631f0630701f0707,0xea063ea307130ea,0xd037070730701f07,0x1030231f631f3080,0x4b3030cb31793cb,0xb0f02304b04b04b3,0x29307da9a3030237,0x6767db03267da232,0x70350703207032a,0x90a0307da3ada3a7,0xe98a04a8930c90c,0x990090e9730f731f,0x2831f0e920c9307,0xea06079307070da,0xe94c0f30c930707,0x1f731f30e90e9032,0x91790702307b0f83,0x7951079db7907907,0x6130107067917929,0x79112d171617905b,0x710240931f40791,0x15a06904b1231791,0x71213161292161bb,0x9179179179690401,0x1f01013479105107,7936053457]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 49 [0x1950382146ad0387,0x70d45034a82170d4,0x40e72130e4503721,0x9970d46038214503,0xe03721461cd03721,0x2146032cd7214550,0x70e37260e145037,0xb7f0d17460372145,0x4606937f0d146037,0x36f0d1460387f0d1,0xd146035a7f0d1450,0x37b71746001d37f0,0x606901d37146001d,0x1d36146001d38714,0x146001d35a714500,0x3d0d8217503d0d7,0x21468ae03721d946,0x3d0d8217a603d0d7,0x146039ae72145069,0xaae7214503d0d882,0x3c14602c37214603,0x3b0d814602c34c7,0x728a174503821746,0x1744903828a17503,0x3928a144903728a,0x3d4603828a17d946,0x372113d460372171,0x1746034c73c17460,0x4603728a1421d037,0x28a145037b8213cd,0x37b4c73c146037b7,0x28a4631d0371460]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 685 [0x90401eb131212101,0x4594791979190796,0x792430305940792,0x4b0791791931791,0x31f7957950792979,0xb60791790297907a,0x1012130307907905,0xaca2179a31f12179,0x262052726216262d,0xf121fe0f13121201,0x1f270202da012b31,0xb5902020202020b3,0x26259c31f6210262,0x26210121265b2089,0x18961d31f2161591,0x121018a14a89e31f,0xc31f6da89f31f16b,0xa60a60af31f0e31f,0x2089202065b02020,0x5b041f6102622b8a,0x610121265b208262,0xf161141f2161bb18,0x9341f18121018241,0x6341f0241f041f69,0x6262b902065b0202,0xab9041fc31f26262,0x502012612162b929,0xa121012020889282,0x31f212121212ca24,0x21212122d1141fd,0xf690e31f5a0ca021,0x441f016c0ca6c241,0x2121212121231021,0xd901321021021210,0x1eb01341f690f31f,0x1013013013013010,0xd13212b0121010,0xf641f541f10100d1,85738282637457217,0x202b960101541f07,0xab99ab90932941f0,0xfb9710132d09ab99,0xb41fa41f01231641,0xb920d41f3c41fb96,0xb9f41f2b9232e41f,0xf070230fb2051f59,0x2151f020101b9741,0x1f32841f37030093,0x821d41f084351f25,0xb21242b282420920,0x1f242de41f242d02,0x8a820821242d2115,0x2b941f42d82b0218,0x5b0f2102122b8a28,0x25b0f251f20f41f2,0x90100912b5920821,0x59351f090051f095,0xf301308208090109,0x810651f18551f451,0x651f1021b9232d01,0x1f1bb10932010132,0x1d30f21210121245,0x910109551f110d,2056]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 50 [0xb0d0982146bae037,0x28a1503097214603,0x3094c73c14603097,0x828a140380d71460,0x7a603728a17a4603,0x3828a16039c728a1,0x460693728a145069,0x38814606934c73c1,0x3c146038728a1450,0x503b0d71460384c7,0xa828a14195038214,0x8a4503728a145034,0x8d728a45033a7239,0x63c145036214503c,0xa19946038145034c,0x34c73c141a603728,0x28a14bb037141a60,0x35a4c73c146035a7,0x3721cae460371460,0x14eae0362146dae0,0x309821746dc0382,0x4cd46dc0382146dc,0x372146dc03fae821,0x80e6030972145dc0,0xe0362146030be721,0x721462be0372141b,0x63be03721760390e,0xd7217460365d8214,0x450300d821460365,0xd821750300d7217,0x90300d7217449030,9365654756335940]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 708 [0x1380108010830208,0xf37030b9751f0130,0x302951f851f30751,0x1f0105930851f301,0x20b51fa51f801395,0x208180101c51f01,0x1f818d51f1818092,0x1f061f3130f51fe5,0xc51f01261f016916,0x61f361f690169eb1,0x1e51f2a51f1bb184,0x15918361f18061f0,0x161f01f51f09b51f,0xf6901696c10461f1,0x1f1812101661f561,0x10da661f18101856,0x269210861f69761f,0x1ebda21326971eb0,0xf01641f541f0961f,0xfa61f01693101751,0x2d0130ea69303b61,0x2dc61f01961f0703,0x861f34e61fd61f03,0x90101071ff61f37a,0x101303171f10710b,0x371f3271f0601010,0x1fa41fc61f30471f,0x1f3099207c0631a6,0x71f3861f07b61fb4,0xff61f099030c41f2,0x61f851f0f41f2371,0x3a99030bb99561f3,0x51f09471f071f0,0x8059661f461f951f,0x1f571f8080818130,0x71f308301571f067,0x71f771f808083016,0x80202771f0bb0208,0xcb2bcb871f059080,0x3808615b68381816,0x238086da03030208,0x3102b01210152d86,0x1fb71fa71f971f12,0x13501021010838c7,0x11a4d0f1d71f3013,0xf4d0f1e71f231010,0x2102b14d0f381f71,0x1f081f1da3103501,0x1a71f971f0281f18,0x1f090d31515d71f0,0xe71f0581f1481f38,0xf0590d3215050212,0x102035303781f681,0x56296da313020630,0x3162bec032623250,0x624320d54054620d,0x162b51d621616034,0x230103254545b623,0x122b30d42026402b,0x4bc0f981f881f402,0x25402020102b30d2,0x130d2b30d2b30d23,0x320a81fbc0f23102,0xf420602607971f02,0x2410109ab99a3a81,0x6b81fb97a71fb930,0xb99a2592881f42b9,0x1f012310409ab99a,0xb71f023243d81fc8,0xfb3981f42060207,0x30307c71f301b902,332610607976481]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 50 [0xd7b821421d0300d7,0x46034be721450300,0x372150300d09721,0x1950300d8214d8d5,0x721450300d4a8214,0xd3a7239450300d,0x375c217503724503,0x1421d0375c214490,0xd75c215030975c2,0x217a60375c214038,0x69385c216039c75c,0xc214503885c21450,0x34a85c2141950385,0x2199460385c21450,0x36c75c214bb0375c,0x721449036c721750,0x36c09721421d036c,0x7214036c80d72150,0x36c9c7217a6036c,0x88214506936c8216,0x195036c82145036c,0xc82145036c4a8214,0xbb036c7219946036,0x38275d145037214,0x46031b8ca275d146,0x6214503a0e7275d1,0x94502c3821463e8d,0xbe7214602cfa721c,0xa14602c372146035,0xad03714602c34b7b,0x82146036be721467,0xc50d72181d4602c3,0x21467be037214602]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 540 [0x199102e81f131301,0x23130131b92360f0,0x307d71f0b9313010,0xf07481ff81f0da30,0x7181f081f303b81,0x91f40481f406f81f,0xb9191f404040ea30,0xb94199107291f130,0x1f3041307281f130,0x3c81f191f07c068,0x9d81f781f3060992,0x921015902b92b92b,0x303c025925920125,0x902301303c302021,85712440220324615,0x108212161d161d49,0x391f016901210313,0x2106901210269021,0x690169012102690,0x9017a07059013079,0x210179307a07a05,0x101013079021025a,0x3c0808010807930,0x2625927259202083,0x2012101590259259,0x20130131303c059,0x8218301313079079,0x170591013108212,0xc0169021491f0169,0x790590169016900,0x9105901359079059,0x1301302101079305,0x3c30387907901010,0xb0490320708303c0,0x62d3030591f3035,0x30a930a90f9e11f3,0x72020703507079f9,0x2630232891f0791f,0x50991f202a027903,0x930120329207b230,0x140d010103201012,0x20e90e9029013010,0x1c02349305349303,0x492935591f05062d,0x53f93f931293013,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 56 [0x46037241d14602c7,0x72146038be727cd1,0x60abe37214609be3,0x8822917460ea8214,0x21750ea6217460ea,0x60ea897214490ea6,0x9a721d9460ea7217,0x3d174603721460ea,0x30a71746093d378,0xa821449030a72175,0x74600a721d946030,0x71746093d0a783d1,0x74600a8214600a09,0xa62174600a882291,0x72144900a6217500,0x94600a7217600a89,0xa87218b4600a721d,0x214600a597214600,0x41a600a7214500a6,0xa7214fb600a721,0x2ac174603821c946,0x380982174631d038,0x9821750309721746,0x175309621d946030,0x4503822917463882,0x3822917503722917,0x1449037229174490,0x37229171c6038229,0x1760352d82171c60,0x822917d946039229,0x9460372297d94603,0x9229746039a8229d,0x4603822917994603,0x2291994603821799,0x3bc9229178b46039,579957856]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 1205 [0xfb90f1b40d301301,0xd31b2040d020991,0x7949230349313014,0xb40b00b52d018901,0xbb91fa90a91fa90,0xe91f8d91fc91fa91,0xcb0a1fa9f91f0a90,0x5921981a8a9790a9,0x481a1f4240b400d2,0xb100d2594ec4242,0xb3a1f2a1f40b40b4,0x99a46b484a1f4840,0x295a1f0b72d0b9a2,0x592a1fa91f0b29db,0xf8a1f7a1f6a1f0b2,0xdfb25922925929a1,0x3a1fb91f0b293c72,0x9ba1faa1f3c29259,0xcc0f0b10b7925922,0x151d151d79ca1f29,0x2984cc0f29209179,0xb8cb8291b0f82412,0x98291b0f29e91f80,0x81790ec10b030d82,0x92293c05905903c0,0xa1ff91f102130d20,0x2402294010292094,0x21021592b592592b,0x259ea1f20da1f259,72640522201631009,0x2d0b1f20fa1f282d,0x2b99ab99a2082128,0xb9fa1fda1f2b92b9,0x92b929ab92b92b92,0xb02020121012c02b,0x130200b1fea1f20f,0x218289202502013,0x22b25922b2101202,0x201b1f2ac0f21021,0x3b1f212ac0f2b1f,0xb1f282d0102128a2,0xb1f21282d5b1f204,0xb92d0ca30ca0206,0x9b1f018b1f01ca01,0xa9a2d0a9ab1f0a92,0x241320a9311fcb1f,0x1f41018413212401,0xc1f1fb1f41eb1fdb,0x2b92b92b94bf0f40,0x1f1b1f2b92b99ab9,0x2d291c1fca2cca4b,0xca209db1f8b1fca9,0x5c1f4c1f3c1f2c1f,0x3020202092292092,0xca0202c5b1f2b1f,0x32293029232eb1f,0x2012129101291291,0x216b1f3b1f202020,0xfab1f10a2d6c1f10,0x4010101029209fb1,0xb0f2402092129129,0xc1fcb1f801f00920,0x92092020b0f2090,0x407c1f131212101,0x4cca8c1f212ca214,0x2d290ca2c0da2ca2,0x930bb2327c1f0ca9,0x9030301a2d0322,0x1f214a9c1f24c203,0x24a2021012121ac,0x1b2d02101901f19,0x20707cc1f019016,0x190840320193392,0xd034e90e916e9019,0x21043805460e9c2,0x6b96a0d423402401,0x92020209c2db2d62,0x63092d29029db297,0xd2d296723a0d707,0xf01c903229232a29,0xd0c90c9020905cc1,0x2967623ba29029d2,0x840714032296720,0x4894805405401b0d,0x6010147070c0da90,0xd1f0a90a902060a9,0x320398b39a906061,0xf0a90a91f3d0f010,0x3d0fb9020b9028b1,0xd707a01f703d0f0,0xc063d1f2d1f0b0db,0x6d1f5d1f4d1f0608,0x1fa99d1f8d1f7d1f,0xd1fcd1fa960d0dad,0x9020e1ff2d0e2d7d,0x10b91fa90201e1f5,0x62e1f0a960107470,0x3203e1fa939a9060,0x1c91f03020707070,0xa9060c920101c90,0x790d91f790134e1f,0x915b6c90c939b1f0,0x1fa935e1fa90c96c,0x90a96017e1f0136e,0x902190a90a9101e,0x1902c9107d1f4080,0x1fa90e91fa982050,0xd1fa9c940c90c9ab,0xa9c91c92e1fa908,0x50128898a90a9519,0x202011d1fc95c980,0x71208908e958890,0xf0101f91fa9020c9,0xe1fa939a902019d1,0x10ad1f4c900a1f28,0x9802025052c90a96,0x64016a2da9080cba,0x38505232c915bd0d,0x38084985c9051508,0xaa39cd1faacb1f80,0x2839809024925e1f,0x311f1a2038592a93,0x1f89233e1fdd1f3b,849949326]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 57 [0x3aa92291c9746039,0xd174603922917460,0x917460395d922932,0xb0382176063d3722,0x721745038821746a,0x1744903882175038,0xb603892144903872,0x217460380c92174f,0x389a827d9460388,0x3892460389a72746,0x46038bc92178b460,0x9037f92175037217,0x9217603898f92144,0x39a82178ad6037f,0x160d746038f92146,0xad372174603c2d82,0xa4d1746038217609,0x3597217460e0d382,0x8214490359721750,0x3599a82176035989,0x2174a1d503821460,0x5033a82391745038,0x8972171a50372174,0x7217fb5037217503,0x1d9450372175030c,0x1d50372145039a72,0xc7217503a3d7217a,0x17591d037217503e,0x503db72391750372,0xd0372175033a7217,0xa0d21750372175a2,0x390d7217503b2d7,0x9a7217d950372175,0x72178b5037217503,0x1c975037217503bc,460122817394]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 1525 [0x1f0a910e2d452d08,0x8205059e1fa9526e,0x81b39a950a94989,0x1a8203052310f2d4,0x4e1f100e1f1b52d0,0x1a8208ae1fa98082,0x1f4901a239a94903,0x939803089093101e,0xe1f16101c91a1f14,0xd4310101ec4143b,0x424640204320d16e,0x471d023464240642,0xd077c1f404eb4691,0xe1f4513d03d474a0,0x21b91b9124d9469f,0x4619c0f1f464b0d7,0x4591247e0d124216,0x71d1471d02d72159,0x1d171ddb1f142a1f,0x1f4b0da0d1f1f717,0x1f5f1f4f1f3f1f2f,0x419f1f8f1f7f1f6f,0x3464240642402021,0xb1f403a1f4ce0f02,0x1fbf1faf1f47407e,0xc48c102102df1fcf,0x2134312470242109,0x7070ce0f0ce0f01,0x802410404040404,0x802aa210849aa03d,0x42424a94083b13d0,0x14848c9c21f24242,0xf6f1f4c94c9fb1f4,0x4154148948145af1,0x7f1f4014a1f41421,0x21ff1f4ef1f1bf1f,0xbe1f24040fe1f121,0x1f0c1f8420d23141,0x4ef1f849aacf1f8f,0x1fbf0f6b43232821,0x94ff1f893bdf1f9f,0xf002f37273759095,0x2f302f202f096102,0x109170502f327340,0xf310913213602f09,0x6aa0aa5909591702,0x181091091096095b,0x591802f091091092,0xf302f41b31b594c4,0x95702f4640959502,0x91598802f4509040,0xf010159890900900,0xb259089009101402,0x2f01018a2623b623,0x1f28a20802012190,0x492042496424498c,0x5b02fa02f4492492,0x2f26c02f272498a4,0xfd02f72727a02f90,0x59232012ff02fe02,0x1239727b02f20232,0x1212123212121492,0xb962121212121492,0x209a69a31019079,0x19112f0207c40202,0x60641212f197190,0x740312f4040209b,0x719009302433924,0x81d403202074ac2,0x540406064e94019,0x2962b9602024369,0x29623240467d0d63,0xb902320292096296,81229897873282598,0x2329546123163029,0x626203d0aa609623,0x9626259092092092,0x2626213d05a62620,0x402020502025920,0x921d1f5065d2d29,0x5294040312f50752,0x2907060252092529,0x2091fe1f02902090,0x719b99a69a020290,0xa232012310412fb9,0x42592612f512fb99,0xf812f67712fb9032,0x12f59b12fa12f912,0xab99ab99ad12f26c,0xe12f26123169ab99,0xf12f67626b960320,0x5a1f79072659022f,0xf1f707631c1f0190,0x22f190222f122f61,0x7907903422f1933,0x1f046a1f79620b96,0x6767622f522f632c,0xf722f6d02f3c9404,0x2f6c9626596ac822,0xc0f010343a22f492,0xfa41f3c1f047a1f9,0x20b909ab22f2c81,0xf09c0fd22fc22fb9,0xf10122f199b409c0,0x8c0e22f72f1f2d1,0x2f132f032ff22f17,0xc91d0922f6e02f00,0x432f332f404091da,0x632f4532f2470207,0x2f2832f732f04046,0x32fb32fa32f59093,0xf67d32f626b9620c,82851953867161138,0xf434c1f048a1f79,0x4042f61f02f31646,0xb90b9020343142f,0x1d0709c4242f0742,0x90246702420749b9,0x23d023d019205945,0x1fb41f5c1f049a1f,0xf04019023d023dd8,0x2f102fe93f1f43d1,0xf404042f691d0601,0x642f542f442f342,0x4f1f0aa67742f204,0x6a42f942f842f262,0x319590959b42f262,0x42f097594195d1f4,0x42f09259640910dc,0xf0967f42f59e42fd,0x90959252f152f052,0x96096095f1f05a65,0x52f29a452f2352f0,0x19752f652f259275,0x2624f924196d1f43,0x52f2e12f42c9331f,0x24d41f229b942b98,0xd0d952fc9222f4c9,0x8d1f7d1f4d2d2964,0x4746420926f1f4c9,0x942342f332f4c96,0x2a1d29209229a1d4,0xe0d1702b90b90209,0xa1d2960707060716,0x1f10402029012092,0xf432f012097f1f9d,0x2b52f29a1d404442,0x9322faa33daa240,0x98f1fcd1faa22a2,0x42f532fa22faa092,0x9209209209542f1,0x3259259272626259,0x99f1fdd1f5a35a59,0x259642f632f33b25,0x7b29ac52f259b52f,0x427d52f22a2422f4,0xe52f2790f247be2d,0x9f52f229352f2426,97114985508125989,0x96301162f097591,382860076591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 55 [0x75030b7217503aa7,0x382174b0e4903821,0x307d82f6d174490,0x2174903897217449,0x9039a721d9449037,0xc7218b4490372144,0xb0e490372144903b,0xd72f6d1449037214,0x1449037214490307,0x72144903cbe7bbe2,0x144903721c944903,0xb72144903aa76b2,0x14603dbe72144903,0x3d46037217da0362,0x721773d603898217,0x3d60372173d60389,0xaad2176038982177,0x3898287d17603898,0x78b603898217d960,0x89821760389bc821,0x60389aa821c97603,0x37214603ebe7217,0xd7d94603921fbe46,0x21799d946039212d,0x30b721d946039a8,0xa82140ce0362d946,0x39abc8218b46039,0x362c946039a72146,0x41d1746072141ce0,0x3bad72b917460382,0x821460324d721760,0x3d2d86b1c974603,0x8212ce4603721746,0xe60372174620d03,0xa8213ce46037217c,0x6e2d0381746030ba,8564]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 922 [0x96462f597362f59,0x5af2d43435909592,0xdb42f0940910d094,0x926762f27662f253,0x3d2012101280f025,0xfb2631b9190fb05,0x862f020aa1f40202,0x206418c962f19719,0x24339248c0a62f4,0x40349c09c2190093,0xb62f4549c190ba1f,0x290132967643390,0x232363d296123163,0xf740204020202020,0xaf1f42e1f0406d62,0x62f0740740292092,0x63d63d29404b62fa,0x209070602402092,0x33d320202091bf1f,0x209cf1f39aa00923,0x3092092020939209,0x1f3e1f5a32323232,0x303c073232323df,0xf18c08ce62f0fb03,0x2f30072f20393f62,0x3931903209c07017,0x372f272f37340430,0x43023232fb472f20,0xf20402fb572f2340,0x20772f240427672,0xf073020326229202,0x43237972f303872,0x12020207a72f2034,0x6121291610123129,0x9122916121292091,0x6296c96c93020210,0x1f41214213232291,0x143b72f4232161ca,0x2912121c72f34129,0x92291c929c96c921,0x1413434141212920,0x41242141351d2124,0x8541232163d41018,0xf2040411f4914894,0x8402012093624b72,0x3234932032316342,0x2140941328923232,0x341412145412151d,0x5949263b62049624,0x2f08459209026aa6,0xf4046c1f82082185,0xa9c91a95d62f952,0x1a1d4012040291a9,0x64a8282182892092,0x2398320d824a6231,0x9ef1f39010209209,0x1209209209023920,0xf4934920090e0f10,0x9ff1f8e1f2090e0,0xa24a24b52f20e0f2,0x56302020d72f2124,0xf25c0f2102156232,0x2125c0f572f20c52,0x4ac1f28a22b8a205,0x52f21e0f2421b21b,0x611e0f672f21e0fd,0xa252d72f1252e72f,0x2601b30421a28a26,0xa2525b6240462626,0x209273d202124a28,0x4011f9e1f4273d20,0x59273df52f273d2,0x259802054143d012,97132575463535345,0x1872f090162f0913,0x959859098590959,0x590949594349594c,0xf093362f09591b23,0x959fa0915159972,0x95b659404009659,0x4394359095909546,0xf72f209042095909,0x8a2153d015989204,0x662f212102121201,589961567350560]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 59 [0x21d037214ce46037,0x6b21421d03721c94,0x30b721421d03aa7,0x2d0e14503721421d,0x5037b82169d45037,0x39145037b8214a1d,0x60372145033a7b82,0x41d14607b725ce14,0x37ce7216ce460372,0x72146038ce721460,0x1460382150e0e309,0xc146b4d03842d2ac,0x982ac460380982a,0x603590992146035b,0x72ac15030972ac14,0xac1460382ac46038,0x372ac14603598f92,0x2ac1460382ac1450,0x4d82ac146031b8ca,0xd038098214603598,0x631d035909924631,0x3721531d03097214,0x4039ce62294631d0,0x8099214531d03721,0x35909842d214603,0x14603eb09842d146,0x309842d215030972,0x460309842d2a9160,0x21465dd00972179d,0x972146b4d038099,0xb4d03098215b4d03,0x722915030972a916,0x603097216030952d,0x721450380982197d,0x4603809921503809,0x2146038091b9ca21,0x603098f921503097,0x160309a7d7f92a91,0x972160d46030982,0xe0d309821b7d603,0x214503590982146]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 846 [0x28926b0f28921212,0x210121b25f0f082f,0x9323493030120320,0x3020702012012034,0x2f50bc5720205012,0x7905209529404018,0x931b9299102f11f4,0x82f109b49b012021,0x82f1203931bc1021,0x4093020382f17192,0x34540ac4ac405402,0x421b201903419069,0x82f151249020212,0x810d091212101212,0xd30f210910d3d30f,0x8921892109390949,0xf193130db0790b90,0x3036a20582f30482,0x2030190901f3036a,0x1901905191032030,0x12090202682f1910,0x8319019f0d019320,0xb2d01882f4902019,0xf31f0d07682f482f,0x982f101032a0882,0x1383131339119019,0x3149391239019013,0x82fb2d0392131391,0xa82f060393129079,0xf3035b0a82f19032,0x1f30383d1930b82,0x3193020301901199,0x1031323591312159,0x1901908890119040,0x19019314890d82f,0x2907c2d0e82f3137,0x70f0e82f319d82f0,0x860e950e9032a06c,0x205056838563080,0x6b40f0693195c2d,0xba01980190190356,0x3193193493f82f13,0xa3092f1934936a19,0x90ba329319319326,0x2f35932901d34934,0x37092f3f82f01948,0x190190190292f01d,0x5582f0506aba0403,0x292f0ba392f10493,0x492f3013023029ba,0xf0f0232019492020,0x2adb492f323592fc,0xa32a3592f0193293,0x192df0f203019302,0x302a07070707030,0x1e9120e90e9060e9,0x705029101612090,0xc2901069d905982f,0x7a0d07023270290c,0x29cc0f0d1a3d93d0,0x2fd82f682f0a0d70,0xf107910791592ff8,0x312acc70b3dcc892,0xf0f03f0f012a13cc,0x2fb92f070a92f703,0xcc0cce92fd92fc9,0x93d12ba02f919a9,0x9a901cf0f0312491,0xf92f32a737a3d31,0x10a2f09132131313,0x43f93f9329363f93,0x31b343ba31a2fba3,0x9293231329baf92f,0x290496a19319329f,0x6a49029793193296,0x4904902a2f491949,0x4901496aba1be0f2,0xfbe0f49216a04929,0x2092923214a2f3a2,0x2a292320a369393,618141125848834]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 53 [0x3590982150359097,0x60359098982a9160,0x95a72a9150309721,0xca21503097215030,0x50309821503091b7,0x21a1d50309721c94,0x9530962119503097,0x30972153094a6211,0x21503093a7239150,0x990d7a0d21503097,0x21c9503097215030,0x309aa76b21503097,0x9721503090b72150,0x1460309721460fa0,0x309714603094b7ba,0x9167ad0372167ad0,0x972a9160c4d0972a,0xda030972a9160fa0,0x9821da030962a91,0x309aa82a91c9603,0xa9ba16030982a916,0x94b8a9ba16030972,0x603094b72a916030,0x821c960309898a91,0xd0972181d460309,0x3d14603098214605,0x97243d14603724,0x914603098241d146,0xe0372fc16030972b,0x4603d2d0982146ac,0x3098214603bce721,0x7d603097214620d0,0x98214603cce721c,0x403f0e62146e2d03,0xd72a9140380d721,3391176760]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 716 [0xf882f3722a001d2a,0x5a2f2a32a092fe82,0x36a2f74a2f2a02a0,0x92902a8a2f7a2f37,0xf12149212191e910,0x23131313149179a2,0xf0d07aa2f0db0090,0xca2f30ba2f2a0231,0x203290c70f029070,0x3d019a82f3202320,0xa2f30da2f01d3739,0x9323029329329dbe,0x50fa2f2023a3d01,0x202920270b2f2793,0x79070b9020302029,0x7907970767630791,0x2f2b2f0790db1b2f,0x2f73a92f7070733b,0x6b2f5b2f4b2f66a,0x2a1932a7b2fb3d19,0x7909b2f796038b2f,0xcb2fbb2f673ab2f0,0x2ffb2f3eb2fdb2f0,0x1c2f63067676700c,0x4b2f2c2f0db09b03,0x313c2f07b92fbb2f,0xc2f304c2f2a07a2f,0x2f0ac032ab3d0705,0x19359308a2f319c9,0x7c2f6c2f373d92f0,0x2a32a32adb8c2f30,0x50f23e92f0193230,0x62a0ac2f9c2f2a06,0xf02adbbc2f2a02a2,0x2a01c2f7b0c2f8b2,0xf2acc07b2a27cc2f,0x902a030302a20dc2,0xfc2f303ec2f07305,0x303cc05a35932a37,0x2302a022a070d2f0,0x6a02030aa2f30130,0x10236aba2f06a010,0x101010e9029ca2f0,0xf3d2f2d2f1021d2f,0x2f12d2f1d2f024d2,0x629607d2f36d2f5d,0x2038d2f69a2f3131,0x132038d2f1df0f20,0xf010793109d2f092,0xf010b1d25d2f13d2,0x10213b1d6d2f14d2,0x2f102b1d13b1d203,0x790109d2fba11b7d,0xf05083dba0203031,0xf0ba392f12935b82,0xa2f3013023029da2,0x6a09c2f196a0190e,0xf580f6a2ba0196a0,0xba206a020ac2ffa2,0xa0bc2f3013026a30,0x216a2ba1516d0f26,0xc2f0b2f6d0f2ba1b,0x29cd2f202bd2f01c,0x95050180f201b303,0x9129ba0196add2f2,0x6a029180f62906a2,85850490804379664,0x230313230ec2f313,0x9351353093ba0493,0xfc2f31b490493ba4,0x363ba04931353231,0xa208906a01020790,0xd2f06a0102106a06,0xf0f0560356730760,0x2f30fd2f80ed2f10,0x89349373600e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 54 [0x380d72140380d1b7,0x140380d0b76b2140,0x472d036217a50362,0x6037217a60389721,0x217a6030c7217afb,0x357d7217a60dce6,0x6217a6057d6217a6,0xece6037217a72d03,0x7217a603fce7217a,0xa6030b76b217a603,0x39c7215039c6217,0x7ca216039c72a916,0xde39c7216039c1b,0xc721039cf0e62160,0xde039c71de216039,0xb76b216039c72162,0x146389d6216039c0,0x693822914569372,0x50693a3d8214a1d5,0x9036214795037214,0x8239145069382147,0xd0693821450693db,0xd2145069382145a2,0xd821450693b2d8a0,0x5069382145069390,0x214506938982a914,0x6938214fb506938,0x14506930c8ca2145,0x6938214506931b82,0x4506930b86b21450,0xadd72146069fa721,0x214da06937214603,0x6934b7ba14606937,0x372146bdd0371460,0xfb606938213de460,51732]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 787 [0x83f90f0f1e2f36f9,0xe2f2780501801383,0x5725c51f2293e2f2,0x922920925e2f4e2f,0x912912326730720,0x82aa252912912912,0x923b289093b61d82,0x8290b290b82922d8,0x2d217e2f6e2f2121,0xf2122d2121212122,0x229ca29ca9e2f8e2,0x29be2fae2f272091,0xe2fce2f5725d51f2,0x282aa2092292092d,0x3b289093b61d0928,0x21809109161d2892,0x3567307676525218,0xf8056ee2f112d010,0x73649300f2f30fe2,0x8386f912d1f2f389,0x573076761305b610,0xd2f2f38973649303,0x18081081386f9812,0x2f54a189183f2f10,0xf055f2f07088904f,0x7106f2f405054f2,0x940123102e2f4791,0xb0ca07f2f105a06,0x6c9f2f6908f2f5a0,0xe2f01af2f016c0ca,0x2f050d0769012313,0xf2f50daf2f050d6f,0xd0dacf2f024099b,0x2fc1d05707050d05,0x3f0003f4ff2f05ef,0x2303f5057203f410,0x7040404024403f34,0xf703f603f503f50d,0x5261f441f931f803,0x5f2f7491f391f50d,0xa03f903fef2fc1d5,0xe03fd03fc03fb03f,0x213f113f013ff03f,0x513f16c0413f313f,0x3f1fc104e2f4c1d0,0x713f69010139361,0x40405913f1813f5a,0x393105e2f4ef2f01,0x2f06907a13f69041,0x3b069aa690269ff,0x943003f19d1d6904,0x4b13f19d1d7d9340,0xf5a0c13fd9545a19,0xf05a0d9aa03b0d13,0x3b05ad90095a103,0x2434246ce13f69d9,0x34243203f19694f9,0xf13f16c06941969,81911688099844159,0x3f5a0123f6904519,0x3f014040323f122,0x69040412310294e,0x902690aa0969f03f,0x3f19d1d694069aa6,0xf19d1d7d93424301,0xfd9545a4f9194423,0xa0d1d03b025a0523,0xb05ad9025a113f05,0x34246c623f69d903,0x3f19694c90f4f924,0x169419693424321,0x1723f690091313f,0x3f016901823f6901,0x2f1bb15016902141,0x12131ee2f01292ed,0x131215618040f13f,0x161b40f18040023f,0x9040151213161292,83650651130957590,0x11d818123f18fe2f,0xf2f012920e2f1591,0x1218915223f14a10,0x9aa09aa8040323f,0x8923f40404059198,285]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 59 [0xd06937214603cdd7,0x246069315d721426,0x31b0c8214604de37,0x14606950d7146069,0x693721465de0372,0x214603ddd721451d,0x4503882146edd037,0xd82141c603882291,0x9145387214603852,0x39f922914503822,0x352d9f9229141c6,0x4603a7d8f9229146,0x822960d460372291,0x6038f92932d14603,0x1b7d46038229b914,0x38229460e0d37229,0x50359822914620d0,0x9141c60359922914,0x2d92141c60359822,0x995d822914603595,0x1419503829146035,0x4a72291419537229,0x3929450372291453,0x4503722945033a72,0x821450385d72d4d1,0x390d8a0d22914503,0x2291450382291450,0x38229145031b8ca,0x14503aa82291c945,0x822932d145038229,0x36de72291450395d,0x722914bb03721460,0x41c60382147de603,0x21c941c6038232d1,0x4d0362291464d037,0x229162d460382146,0x603eb82146038de7,0x2291426d03722914,0x6037229a9d146038,0x9146e5d0382a9d14,46033801328418]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 905 [0x497494d90f64911d,0x89423fd90f4911d8,0x929249649594911d,0x2189107089498964,0x923b11d523f14929,0x94040923f88923b8,0x2921e2f1bb140405,0x3f98623f181f2f01,0x68a23fabf9838736,0x1810f98f98682928,0x891218723f189210,0xd0101515708823f1,0x10d90697069d97b0,72427112020054044,0xb23f41540e90849,0xf8b0570414140104,0x3fd23f1397d97c23,0x33f8b0033fc3d3e2,0x3f8b57a98b023231,0xd8b992333f08b023,0xf4902c91208b9921,0xd3d3733f633f1533,0x3f1e9050a93933f1,0xa9f91a0402092a3,0x1a3b33fa90a95089,0x51b1a49a9f9a94f9,0x3f313633f233f549,0x811b1a11a4951aa3,0x911a102733f1333f,0xa90121d81511a14,0x9449fa49521d3da9,0x943431491010490a,0x490d33fc33f4908a,0xe33f5495491b49fa,0x18915fa043f1f33f,0x913139fa4939a90,0xf390390a9398b039,0x90d0a3990d8b2e33,0x9232339739169739,0xf33f0849020a3923,0xd493493e1d12301c,0x3213c9311c01c3e1,0x2043f03391049051,0xa49101a810921090,0xd143f01091313911,0xf7470a01f07070c0,0x43f06243f0139c23,0x40606543f0443f73,0x643f037a0398b395,0x6843f0a01f743f07,0x707070943f439060,0xc2d1f743f243f070,0x707039d23f1070f,0x99039e23f1953d1f,0x9c3d10f1d08c0da0,0x2050700a3099203,0x33f194d1f343f03,0x140195d1fa43f039,0x8bb43f390390398b,0x9139c43f1c0d0390,0x196d1f0303090d03,0xa90390a43f393040,0xfa90d43fa9140190,0xa908b03903020960,0xf43f1c0d0390e43f,0x30239a9670f39139,0x39a9040190a9030,0x50521d1e2d0c0d5,0x3910153f390053f5,0x5f2d0253f390395,0xb0e1f0c0d3903905,0x39333f69521d107,0x91090d08b0353f39,0x5a1e1f023903953,0x3020e908b0398bd9,0x3020398915050e90,0x79e1d08890c90c90,0xcd3dde0f4e1f0180,0x1a0201a0e1d733f1,0xf45790453fe1d020,0x62d1c01cd3d106e1,0xf03030553f1c31c0,0x9933f1b23f0e97e1,0x9629630202030203,0x8aa0326232b23f0e,0x8a0818fa05653f0,0x1a0090fa08fa593,0x91a894904950a901,0x3236f0fd43f8949a,0x91a0498904901a19,0x680f1a490891a04,0x49891a89490490a9,0xa0a90a90e43f680f,0x91a0490894901a01,565260673221784]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 58 [0xd037229146f2d038,0x1401e60382291451,0x3821401e6037229,0x46030ed72fc29146,0x372291c7d4603821,0x291460382b9d1460,0x2291ade460382c9d,0x4bde0362111e5036,0xd603821d5d503621,0x2145382b721c94d5,0x9532b7214cde5037,0xa0d2145032b82141,0x32b821450390d2b8,0x45031b2b8ca21450,0xaa821c945032b821,0x4bb032b72145032b,0x603721dde4603721,0x1426d032b723ed14,0xede7281d46032b72,0x214603fde7214603,0x32b821451d032b7,0xc7d46032b82fc146,0x5ed714604ed38721,0x145021e388146038,0x3872197d4503882,0x821431e03621431e,0x3d35982145063d38,0x1e21450388214606,0x388214551e03884,0x148ad60388f92145,0xc2d72146038a7d82,0x1b7d460388246038,0x387214609ad3882,0x21450359882a4d46,0xd503721461d50388,0x8214503c3d721461,0xd50388214500ee38,0x214503a3d88214a1,142834205576]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 942 [0x5190a9f98f9a9fa,0x3f9f43f018fa5019,0xfa0fa80f90fa1932,0xfa3fa0fa080021f5,0x4050a903fa038083,0x3f05053f0753fa91,0xfa062da9080a955,0x95494a04924905dc,0xa901a049fa153f54,0x93050405853f3910,0x54951b1a0a90339a,0xa023902953f0253f,0x753fa91401904a1,0x80a9453f01a9353f,0x9101a0fa0a91aa90,0xa9013904049853f3,0x207390a90339a930,0x7307209022920907,0x3a53f6763070326,0xa083dbaa53f01b79,0x2f503030b53fba3b,0x53f020307070504f,0x3f4390707d53f06c,0x39030393009190e5,0xf39039190190f53f,0x393021902030063,0x903901901941d019,0x163f190205a03021,0x3f190190f9190190,0x9039302190203026,0x19019e90f1941d01,0x3f39a53f02040190,0x363f507b041d5025,0x403905a0153f390,0x90503905a0393009,0x49dc090aa0e95088,0xdc02490163ff90f,0xdc0490490dc049dc,0x263f549dc549249,0x23630f03b203bdc,0xf90630f0f903f93,0xd1902b53f02190f9,0x363f19019630f83,0x3020302190580195,0x101801950490dc39,0x18181018463f1812,0x16901690215563f,0x54151563f463f69,0x51d91691d9451414,0x169040151515151,0x3502132623162963,0x1384918104140401,0x5121515135131318,0x1251515316910410,0x7d90c51d94041512,0x9213d9323d9663f3,0x697d970c9910c249,0x940404040d9763f1,0x90891010863fd95d,0x96b341404890aa08,0xf96b4f946b963f4f,0x63f16b1891894f94,0x4498044954498898,0x83b808281a63f449,0xa1248b63f1818049,0x369c63f376920340,0x4040769210a6932,0x7697697695b63f69,0x541414050169d63f,0x2102101d91695fc1,0x63f190301f0301f0,0x1f19f1d1710f63fe,0xc63f663f10892f0f,0x73f5052104040505,0x40404021173f3120,0x525bc509925da050,0xc196906901925350,0x40569d9195b3d199,0x513450bc16904040,0x9105105140405fc0,0xf10d906940101347,0x1f01321099105273,0x473fd905373f012,0x46901eb01573f69,0x34645406e63f4059,0x7673f404eb46907a,0x547773f47a92f470,5331238810612]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 57 [0x4503882145038ec8,0xdb82394503872391,0x2450383a72145038,0x503882145a2d0388,0x145038b2d8a0d214,0x388214503890d82,0x21450388982a9145,0x450388214fb50388,0xb821450380c8ca21,0x2145038821450381,0xfa8721450380b86b,0x87214da038721460,0x1460384b7ba14603,0x460388211ee46037,0xca14fb603882162d,0x3eb8821468ed037,0xe721426d03872146,0x6e5d03882146032e,0xe71460381b0c8214,0x46050d872146033e,0x3872146f2d038821,0x2145f5d0621451d0,0xd05a72141a6f5d07,0x62112d50362146f5,0x2d6038972144ee03,0xcad721503cad6211,0x61e1450372a91603,0xd5037214503d9d72,0x4591d040d38214e9,0xb8239145040d3821,0xd33a82145040d3d,0x41a5040d38214504,0x372145040d389821,0x6040dfa721aed460,0xd372146035ee7214,0x46bed037214da040,36586391615265]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 866 [0x5973f07050f1d10,0x93397f63f01069d9,0x45a73f071f1f0703,0x510b73f1eb13913f,0xfd90c73f69040450,0xf404054050101d73,0xf083f0141f73fe73,0xf190401f0401f183,0x7b92f2f1fa73f773,0x40405d63f763f170,0x483f383f283f4040,0x40fc051613f583f,0x505fc57575134504,0x1969069019504050,0x40569d9c92f3f1f,0x905683f690690404,0xf0694f1f01783f6,0x400c69045883f077,0x92f40c983f40c5d9,0xd904d9a83f41019d,0x80f01c83f050b83f,0x5f1fd900c5d83f07,0x6934243424d90d90,0x6941f83f4ebe83f,0x45069419e92f4694,0x45093f1eb13323f,0x3f1293fd90193f69,0x9010413450404002,0x3d01393f6905040,0x5d9342400c694069,0x1993d40c493f40c,0x104d94660f593f41,0x2d900c01693f0502,0x3424d90d9013dd90,0x93f4eb793f693424,0xd46940694870f418,0x1823f69069419a3,0x5016906901723f69,0x40093f131212101,0x9040151515151518,0x16b8193f18121016,0xaa809109293f1210,0xa393f8aa80868020,0x89084081993f810a,0x493f189821a93f40,0x235934989231a06b,0xb89494040106b493,0x6b221f593f498946,0x6b89089240895940,0x9107089498904040,0x3b6b020892189218,0x903b498906b49020,0x93f403b693f89498,0x121013183104040a,0xf98a838f98793f18,0x19804f98f9848323,0x408ab408f9893f81,0x708f98040408082,0x830c999030799781,0x990e92b93f0e90e9,0x93fe93fd93fc93f7,0xd2919967992999f,0x9679967660d12916,0xf57990708a061019,0x1a3f5799012500a3,0x93a3f2a3f4799499,0x3994995404045479,0x93f369324a3f6979,0x9139c95a3f3c969c,0x3f1970d7c1013933,75879434450255722,0x97a3f1010121a3f1,0x10a3121193913913,0x9339c931738a3f13,0x31e93f3103a3f397,0x9519401902693391,0x3f19381d6906919e,0x93919695690690f9,0x292029a3f6979311,0x73aa3f13232c9693,0x2313213292793231,0x4cba3f1819a3fc98,0x1214a18a21212121,0x921e3d14a2121292,0x60d1821212121622,0x820e9260daa3f1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 53 [0x95038214bb040d37,0x9239145038f92141,0xa5d7f92145033a8f,0x2160d45037214503,0x946038214503c2d7,0x72146037ee7f9219,0x6035b8241a603c2d,0x7f9214da037f9214,0x46ab03826dd14603,0x9728cd146037f921,0x6c1d038260d46038,0x7f9214bb037f9214,0x46ed036218ee4603,0xee0362116d503621,0x62116d6038972149,0x1dad603721dad503,0x37271e1450372a9,0x14ced503721f9d45,0x1d823914503d1d82,0xaee60372145033ad,0x1d72bee146037214,0x4603cee7214da03d,0xd1d7214603dee721,0x2147ed036214bb03,0xe0d372a4d145037,0x9821444d50372145,0x359ec8214195035,0x214591d035982145,0x59db823914503598,0x14503593a8214503,0x98982141a5035982,0x1ded460372145035,0xee37219946035982,0x21460fa59721460e,2286536725944]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 792 [0x23252327b0fb93f2,0xc23f373735982e98,0x7da3f363ca3f77a7,0x992fa3fea3fc3dd9,0x3f37903437a36363,0xd7763fd23f002fca,0x343d9339310b3fc3,0xb3f2b3f39921b3f0,0x3d97d94b3f730303,0xe23f102f30303534,0xb3f303d9369319d9,0xda3f303532373d95,0xb3f3419133f4202f,0xf92f3302f43433a5,0xb3f50a233f505995,0x3565329524343506,0x2f03a0709903a09,0x38c9833a00a863f4,0x838a538a7b3f8931,0x389383138b3f8953,0x109109138b3f0389,0x931091092121092,0xf091330f13532313,0xd0931d09120910a2,0x3131313098a09131,0x2f319b3f3132131,0xf359b3f303532316,0x20b01f121235702,0x98a193e92e92e982,0x89091e9092098a50,0x9009089323e9893,0x963f0f962963a090,0xfab3f373a293a60a,0x131310a673a29bb3,0x614c00a673a1293,0x50cb3f573a070593,0x73da33a53213db3f,0xb3f19353037eb3f3,0x3db3f1010ab3f30e,0x211931379fb3f130,0x30bb3f193530399,0x893c931319319353,0x32921098a1091091,0xe90791313131316,0xe93893e930e9730f,0x99a63f0496296993,0xa07b63f902f0996,0xc3f5050a599099,0x2f45a39439990425,0x9e33f54a2f3a2fa0,0xc3f1c3f199949959,0x2fc02f190a197432,0x4399410d3994395a,0xa37a994995404045,0x40467a365a1c3f45,0x37374c3f3c3f7a40,0xc3f5c3f737396a2f,0x90a7c3f7a6939696,0x93230a3973230a33,0x693393733932c3f3,0xac3f9c3f69328c3f,0x98b0f369d02f3737,0x3923904397903933,0xf3970dbc3f3970d0,0xe02f395c3f70dcc3,0x1dc3f397d63f7a2f,0x90a3923923233913,0x7fc3f323ec3f3933,0xf6c3f339339880f3,0x5694069026931f02,0x6939233969396920,0x98a2f012f6904393,0xd3f69339e9319693,0x23232371d3f69320,0x373d3f3232d3f393,0x4982323239329232,0xc98493cb0f0d3f3,0x11d3fc98798583a9,0x921521492594d3f8,0x21f2123132392492,0x2109123924c12123,36426173456673]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 52 [0xad898214da03597,0x2146030ad7214603,0x3fee72146ab03598,0x146c1d0359821460,0xd5038214bb035972,0xa1d5034a821419a1,0x372145039cd7214,0x14503bcd7214acd5,0x45037214596d0372,0x621450ccd37266d1,0x45005d36f4d14503,0x45036235d1450371,0xe621450381e7235d,0x94501ad382450381,0x38214195030d721c,0x5039b82140fe1950,0x621419509b721419,0x914195038214509b,0x3db7239141903723,0x14195033a8214190,0xd8a0d2141950382,0x98c5038214195039,0x382148c50372141,0x50371d82d4d14195,0x821450371d721419,0xd503821419503c3d,0x21419503821419c0,0x82141950302d8fed,0x950382141950337d,0x14195035a82a9141,0x31b8ca2141950382,0xc941950382141950,0xaa86b21419503821,0x195030b821419503,598002339377684]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 1245 [0x19a2f21252123132,0x4960d41341239212,0x2d3f34960d182310,0x40120d314943e0f,0x13d3f2131c913131,0x2e95209204920492,0x23825921982e9828,0x2e9823511f382325,0x9101979197190798,0x90247930b9430ea7,0x940179171930b947,0x791412f795107907,0xd3f795791512f790,0xcaea791612f79075,0x67a3101712f6eada,0x7a3215105167712f,0x3fa12f07cda037a6,0x32039316d3f0737,0x69315b12f0350505,0x73f08f2fc12f6da0,0xd12f6993a60a60a4,0xf070706573f09f2f,0xf6767307032037d3,0x70350703507038d3,0x650f047937370350,0x357d3f0509d3f390,0xa393ad3f3907b07b,0xd4790b4790bea2ce,0x3f49b2f1b2f79472,0x9194d53f19643f14,0x79cd3fbd3f40b7a5,0x3fed3fdd3f40b72d,0x479424597a0e3ffd,0x1979192c0ea7a59,0x7963030b942631f4,0xe3f1e3f306070790,85825741470174882,0xa0193e3f302c102c,0xf6e3f35e3f4e3f0e,0xf042c40ca40ca7e3,0xc3f319404ab2f2b2,0xa2c39e3f8e3f0ca3,0xce3fbe3f40ae3f4c,0xda0343ee3f43de3f,0xa3b2f0ca2c0ca2c0,0xbb4c3f3ca673f0c,0xf0ea07c40fe3f303,0x3f197190190190f3,0x2f3f409b4040611f,0x3f3f7a4339540740,0xf2d0f010104f3f30,0x91fc61f8e3f04bd3,0xf02d0f6f3f5f3f1,0xbb2f4b2f019b402d,0x7773f1743f0243f1,0xfca3f8f3f1707f3f,0xf3f459f3f419b5c3,0x4bf3f5470c1d745a,0x4640409b0606cf3f,0xfff3fef3fdf3f040,0x10139b104f676004,0xf439e3f04cd3f790,0x60f46c3f31016460,0x34343204f545414,0x40340540749b0404,0x690540ac4019081d,0x4f19737031935943,0x4374399243094330,0xa373434ea404f342,0x2432434319379437,0x40dd3f4690590403,0x5b2f406464c9ae3f,0x4647843f443fcb2f,0xf47a34647409f3f,0x4d94695504f45497,0x902505069069604f,0x4970f4065650406,0x569d969543f56b2f,0x57540402f3f50757,0xf54040704f525356,0x4f0ea0ed3f40804,0xc343f41f3f190199,0x4f439540504f408,0x40c04f30b04f7aa,0xf404306070547064,0x50faf3f404040fd3,0x60e04f439d04f407,0x750f02030507070,0xf04f039ea3f1873f,0xe63f40ea4014f04,0xf1900e3f46907a34,0xf454549c4db2fbe3,0xfce3f7a4d9469d04,0xf33d3673aa3aade3,0x7afa3f39eb2f37b2,0x7a34204fbf3faa04,0x93969aa33d404597,0xf3ea3594114f7a46,0x3f4304f194319214,0x4f424114f34309da,0x63737a3763414f31,0x943f35935a359403,0x93cf3f3b7c3fe53f,0xf343e04fa04fd935,0x3f43ea614f7a4514,0xf197aee3f47a431c,0x514f342459424fb2,0x7019714f0ea0240,0xf4024ac01814f197,0xf7a0432540740704,0x9b04040a14f30914,0x4019024034024024,0x7031935943205402,0x324421f3b14f1973,0xf3434611f4374324,0x7a37a593434eac14,0x7a32432431937943,0xb7aead14f7afe3f4,0xe14f0c2f8b2f4047,0x4246024f4747f14f,0x4542224f124f4245,0x46324f40a342f04f,0x24f0705901059030,0x4624f524f3059014,0x924f824f303724f0,0xf43b24f436a24f37,0x2430943404359c24,0x24f407d24f7a0399,0xf0107a034ff24f0e,0x4f604f0280f10280,52915879312000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 53 [0x5034a82142fd5037,0x2145033a4a823914,0xd4a8a0d2145034a8,0x145034a821450390,0xa82145034a5a82a9,0x34a1b8ca2145034,0x821c945034a82145,0x34aaa86b2145034a,0x2145034a0b821450,0xdcd0372f8d145037,0xc82391403ec72145,0x47c503721c94503e,0x532fe62147c53621,0xd72391491d037214,0x14506a72391450f1,0x10d38214506a6239,0x9145032a82391450,0x33a72145032a723,0xd23914503823914,0x382391450390d8a,0x145031b8ca239145,0xa82391c945038239,0x914503823914503a,0x3639e9145037239e,0x39145033b8e91450,0x33b639145033b72,0xdb7214509d037145,0xc94503db8214033a,0x33a8214519d03721,0x390d3a8a0d21450,0x8ca2145033a82145,0x5d50372145033a1b,0xd7229d145037214b,0xa2d03aa7214503ec,585284777242949]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 1065 [0xc570757690210501,0x505254040134f50b,0x109b49b169040253,0xd03931bc107134f,0x334f171019234f18,0x74534f30434f5c0,0x406934540ac4054,0x30943404019034e9,0x3193994324992434,0x3f9043634f197310,0xd734f5c3432195c,0x2413431934f9348,0x4f180d0231bc1071,0x4e9934f197101983,0x24b34f30a34f5c0,0x320240341e904024,0xf4375a4324301902,0x34f1973103193db0,0xd34f324373434f9c,0x43243410df93480d,0xf47b542405c43193,0xdf34f5c0a4547e34,0x1c2f47b47b45c380,0x46144f47b044f47b,0x44f1075a00910130,0x4303344f06010102,0x347544f5a373444f,0x4343439924343094,0x1015c0170644f15c,0x3ff12f0301015c02,0x503203931f1d0797,0x560693195022f050,0x107a73f122f09b03,0x44f390170f040393,0x7422f07b79039507,0x390944f39039844f,0x79079079393a44f,0x505622f522f63079,0x6ac3f9c3f35a3fc9,0x44f50567522fb44f,0x907903562d44f32c,0xf505622fe44f6307,0x63070356054f3f44,0x5922fe44fb44f035,0x3f0da05154f06931,0x4f254f083fb22f5f,0x903a099203979135,0x4f183fc22f6f3f09,0xf654f03931554f45,0xf3f0da0854f3754,0x282fd22f112f234f,0x6a3fb73f513f2c2f,0x954f3030bbcc3f3,0x190c1d19454f254f,0x3931f1d1fc104e2f,0xf01010e22f7f3f19,0x510c54f5ab54fa54,0xf354f1339710fc10,72113638863902036,0x64ff54fe54fd54f,0x9210519bc1021021,0xf312164f71071021,0xaf0f0af0f0121264,0xff22f334f1f3f190,0x3c2f382f132f212,0x190190dc3f0b3f1,0x65464f0364f19019,0x19379069d91591d0,0x399439920564f439,0x3193790530197c30,0xd30521f419379204,0x890f4320664f4331,0x79053031d197c303,0xf070d7c403204193,0xb404764f10404954,0x3930864f45364f07,0x64f439339100a302,0x464f45a404043799,0xf3f654f070d39920,0x39a64f1283f732fd,0x3911b3fd54fa54f,0xf3d70d030864f39,0xf832fef3f754f099,0xfb54f039c64f1383,0xf0990af3dd64fe54,0xc2f0932f2434f3f3,0xe40f99c73f713f4,0x9203039339399099,0xa483f0a32fff3f37,0xf3d303931f54f05,0x3a099f3d0393391,0x583fb32f004f854f,0xf4f3f03a064fc54f,0x3f5c2f0c32f09534,0x210101059d73f81,0xc3f3101d32f63021,0x3217107167d32f6f,0x42f05154f034624,0x30964f4540406931,0x404e64f104047930,0x19242f050393f64f,0x2031903020394b3f,0x3031903205431903,0x543219319301981d,0x2405430621f31903,0x304721f1981d3030,0xaa742f699319319,0x74f67742f699783f,0x2f0996995174f050,0x9099274f07883f94,0x2f09905059909909,0x59b42f03990995a4,0x93093219991933a0,0xf193a51903901953,0x96c2fc42f634f304,0x3a09393390aa83f3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 48 [0x386d721c5d45037,0x37214517d0372145,0xfcd45037239d1450,0x2d61c94503b2d721,0x214527d037214508,0x1dd03720dd145037,0x372199450372145,0x721450fa62a911a5,0x915030c72145035b,0x5034b6ba1450362a,0x5a8972145ab03714,0x8ca2150389721503,0xc1d03721c9450389,0x372162d450372145,0x4503a1e7291e1450,0x3eb714fb503aa721,0x72181d4503721450,0x5e5d03721450315d,0x372b1e145037214,0xc945030c721c1e45,0xf2d0372145050d61,0x372d1e1450372145,0x41d14506214ead50,0x1450372b91450372,0xbad62fc15036254d,0x76b1c94503721503,0x50349d7214503d2d,0x37214520d037214,0x45030baa721459d5,1]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 801 [0x57c2f0d42f40403a,0x9950a063f57374f,0x650295250a0564f5,0x2f03a07474f03a05,0xf42f63a00ac13fe4,0x67f42f60ac83f05a,0xf03a60a5574f055a,0xa674f07d83f152,0xa50505252f03a00a,0x990990821f03a00,0x4f0993099099352f,0x8c2f0452f2734f40,0x9030bb99e83fe13f,0xf83fc43f19552f39,0x774f370652f30353,0x935752f37874f399,0x6307907907907939,0xd61d3f3c9505d0d,0x32a74f505974f67d,0xc74f974f0352b74f,0x4f0da009d74f0231,0xf13faa2f29834f71,0x322930bb232093f0,0x97f0d0519bc10202,0xf192012092710712,0x9101f0d29934f814,0x74fc74f292090120,0x202e74f02020902e,0x29a34f914f099299,0xf99193f0123fba2f,0x14f03a9929990e40,0x223fca2f29b34fa,0x210210101059293f,0xd63d3f3101e0d630,0xf6243217107167e0,0x4fd74f034084ff74,0x84f3039310505f7,0x940435184f340432,0x204284f102793020,0x920290203902029,0xaa60969903020702,0x90509709609393f0,0x990384f09700900,0x9009099050500999,0xf1933a009030900,0xf29701d3611f19db,0x3a519584f0195484,0xa01d29c34fb14f19,0x931930a593fd43f5,0xf290403a184f2931,0xa263f57684f5da2,0x95293664f50890f5,0x3a07784f03a2952,0xa6263a00a523f029,0x2620527262693f05,0x3a20884f2702026,0x2023a0600a50202,0xc14f099302920202,0xf0623fea2f29d34f,0x293992930bb99793,0x35373893ff43f193,0x4f399984f3702930,0xd14f3993532937a8,0x5bc2f0c52f2f34f,0xfe14f7b990305995,0xd52f2844f044ff14,0x957b21d5cc2f0b2f,0xf0b84fe64f764f59,0xfe84fd84f124fc84,0x94f284f2599f84,0x394f6294f29194f2,0x24f19997b5021d52,0x940dc2fe52f944f0,0x23494f197124f471,0x4099890f02099505,0x324fad3f99099305,0x63f053f5a44f144f,0x4f864f599594f293,0x9694f629992999f6,0x543d09969950569,0x894f103a794f0505,0xa710710090724f69,0x2f0162f090424f13,0xf0703a0300a101ec,0x3030262f344f3724,0x44f5a924f824f33a,0x395fc2f3362f0935,0x93994fb24f3930a5,0x93390a5039039530,0x24fa24f3da33a093,0x350353404462f37b,0x53d05794f0530a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 53 [0xdd50372145e2d037,0x2199e1e460382143,0x9460382199603897,0x994603fad8f1e219,0xe8213fe994603821,0x946038219946034f,0x82a919960372a919,0x6031b8ca21994603,0x19906d4603821994,0x7d84ad2199460382,0x60377d8219946036,0x6b21994603821994,0xd02e8219946030b8,0x41a60fa7214603fa,0x3d72141a6035b821,0xa141a6037214603d,0x3d3d6141a6034b7b,0xeb821603d3d62460,0x46035fe72141a603,0x372141a6050d721,0x146037fe726fe146,0xdc4d7218fe460372,0x460c4d5b721460e3,0xdfa7214da0c4d621,0x1460fa5b721460e3,0x460fa7214da0fa62,0x4b6ba1460fa62ba1,0x214fb60fa71460fa,0xe3d3721c9460fa7,0xba1460e3d38214da,0x34b7ba1460e3d372,0x14da035b71460e3d,0x35b72ba146035b82,0x146035b4b8ba1460,0xb9fe8146035b4b72,34889781]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 716 [0x2f0662f20d24f199,0xf1e24fd90991010d,0x9019971071020a94,0x9762f07e24f09909,0xb081790809909909,0x353838383815180c,0x3538983138383838,0x80506083cb89805,0xc94fb94f30801303,0xd94f1cb03030cb01,0x1974f0e94f1c9150,0xc90c90a9890615b6,0x4f802320a4ff94f0,0x188981512a4f301a,0x64a4f3a4f3c93143,0x4f89c93c9893895b,0x831cb7a4f36a4f5a,0xf8383438383a9653,0x7b3f8951798cb8a4,0x2310a904e0fa74f8,0xcb3aa4f9a4f83823,0x89389353638ba4f3,0xb3f89538aa4f9a4f,0x34d3f89389831538,0xa90138da4fca4f89,0x3237f0fb74f87983,0x81810da4fca4f82,0x890890891891808,0x4f0f388938380505,0x30301d94f0535383,86148979346772016,0x209c74f01291e94f,0x5050290320a4f010,0x3588905d74f0231,0x4f38080808011a4f,0x232fa4fea4f012a,0x80b4f0106232632,0x493493588914a089,0x3a4f3896a4f31b4f,0x3892893493494a4f,0x7a4f3893896a4f31,0x8302083838308301,0x1209101291508090,0x1591212912129129,0x11d2f2914a212912,0x2914a29101029209,0x2912129121209101,0x2914a21291213121,0x14a2930292312d2f,0x209020920913d2f2,0x20914d2f2914a209,0x10214c4a29101029,0x60f24c2030209029,0x10121212b4f214aa,0x120916129124a202,0x9209101212129129,0x9101291212109120,0x9129129109129120,0x1296129121012914,0x9212121291291312,0x1291212109120920,0x9121291091210912,0x2120921212121210,0x1212912121213121,0x1212121091209029,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 53 [0x35b82146035bafe8,0x46035b0c8214fb60,0xaa821c946035b821,0xa14da0372146035b,0x34b7ba14da0362b,0x3714da034b6214da,0xa03cfe7214bfeda0,0x7dfe214da037214d,0x4da037214da03efe,0x37214da03aa721c9,0x603ffe72a916c1d0,0x382000f146037214,0x3100f72a9b91460,0x2a914620d0382146,0x6034b727dd146037,0xaad2146ab038ba14,0xb038287d146ab038,0x3300f8200f2146a,0x146ab035a82146ab,0x31b8ca2146ab0382,0xc946ab0382146ab0,0xe382146ab03aa821,0xbfd898287d146012,0x16c1d03897214603,0x3898214603eb8982,0x620d038982b91460,0xa7214bb022e37214,0x35adfd71460cfd35,0x8214bbc1d0371460,0xf82146c1d400f03,0x32e372146c1d0350,0x2e214bb037214bb0,0xb0372152e4bb0374,0x214bb030b76b214b,0xed82162d1ed46038,0x33fd72162d46039,0x2146600f0372146]
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 666 [0x9121091091091212,0x2020202009200900,0x12102e74f0202010,0x3b4f212fe0f21213,0x94b4f1091ba12121,0x21091091095b4f10,0x915d2f212ba0090,0x2914a20920902092,0x2910102920916d2f,0x32313234a323234a,0x7d2f2914a313214a,0x161614a1e3d10291,0x1612131629213132,0xa313121e3d14a313,0x6b4f8d2f212e3d24,0xb4f354a202101251,0x101203130934a317,0x202020730f009010,0x11b122b4f18a1290,0x11b1256b4f123b4f,0xa21a28a238b4f11b,0x2313234a523234a8,0x4f1491314c1330f5,0xb4f391493909395b,0x330ffa10957b4f14,0x954b4f0919d2f091,0x14a0931d209214a0,0xa24a231d2091b1d2,0x142431319b4f4104,0x141320d314313ec3,0x1419b3f42419b4f4,0x21010141414143ec,0xf74f431040403461,0x43bb4fab4f413103,0xc31345b084f68431,0x343461324313434e,0x4141cb4f4141ec41,0x4f13414141212109,0x94b31314341324db,0x1434121324313437,0x393499b4f1239149,0x8eb4f34930101313,0x2932349bb4fab4f3,0xf1329184f3293404,0x1b109fb4f151bcb4,0x2051284f215160d,0x491239149db4f154,0xf302020831313393,0xbb0202081c4f0c4,0xc4f0590202020c4f,0xc0f2030202092051,0x2021902031901924,0x20e9020905089190,0x8080808080902020,0x3f06808202089089,0x940408059009865,0x98086080900968,0x181210109009993f,0xfa0fa0508384f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 38 [0x4fb60371460399d6,0x214603eb4fd8181d,0x6037214603eb5fd8,0x21466fd037233d14,0x1460372146037fd7,0x14ead6030c72700f,0xf82146f2d800f038,0xd0372146f2d03900,0x3b00f7214a00f51,0xf1451d03721451d,0x21451d03d00f72c0,0xd460372146038fd7,0x2b91492d6038219f,0x11d8253db9146038,0x460347d82b914603,0x36214603b1d72b91,0x46afd037214e00f0,0x6d61c9462e603721,0x1f00f46037146037,0xf0362146010f0372,0xf4620d038214110,0x4620d03310f82121,0xf0362146032ed721,0x1510f46037214410,0x10f71472e603aa72,0x14710f0362146036,36838190744434]
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := stepQ (nl := 935) (nx := stop_x_7) (decH stop_P_8 518 [0x3f68a20093092092,0x1a8920806a93f092,0xb493235e0f1a8923,0x946b89494ba5e0f6,0xf891a895e0f484f4,0x906e0f1a493236e0,0x584f49a91a49890a,0x5392fa94951a6e0f,0x902c4f684f549549,0x11a4951aa903c4fa,0x2016b784f16b8912,0xa0492089884f16b1,0x3790193193290301,0x1931935193832919,0xab8aab590590593,0xb4046ab6304c4fab,0x790ab6ab0846ab6a,0xf9ab840f96292ab,0x5c4f08a0ab6f96ab,0x308a06c4fabf90ab,0x812101080808080a,0xfa53a935fa8984f1,0xa5fa5a93a93a84f5,0x21cbd2fe72f240df,0x5156a04d094fad0f,0x4d09c4f8c4f2492,0xa4ac4f28a2303032,0xf194f29d0f26a26,0xf8c4f2521bc4f29d,0xf212525194a949c4,0x26a1a28a2026ad72,0x6a251540d04d0d0f,0x394f294f0d0f2ba,0x303dc4fcc4f204d,0x4f5d0f25d0f1526a,0x24cd2f240d2512ec,0xa94dc4fcc4f25d0f,0x9ba29eb0f26a2194,0xf192196abafc4f01,0xf29eb0f296aba753,0x296996a29eb0f594,0x24a28a2996995056,0x2694f62052624046,0x8988905188980808,0x959794f50f72f18a,0x8615b60916594a0,0xa80863a030302009,0x49393594c0959860,0x394950d4f3959393,0x49339339309359fa,0xa853f49353032339,0xa60a50562963a3b,0x309054609404659,0x8908969906a06a02,0x205216216299699]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1060 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[0,1,3,5,9,11,2,7,10,6,13,12,14,18,17,16],[20,29,28,35,27,4,49,24,15,25,21,26,32,30,46,31],[19,44,59,56,33,75,38,54,52,79,85,100,88,72,36,81],[124,73,47,63,34,58,55,95,39,96,107,92,97,69,51,191],[48,77,180,101,106,62,89,78,125,61,535,536,538,539,552,553],[561,87,687,705,84,844,847,854,857,226,308,50,153,93,231,145],[53,76,121,649,126,696,132,199,98,102,148,1140,223,131,1289,183]]
def stop_d_9_0 : List (List Nat) := decS stop_W 38 [0xb0309821746cb038,0x72146cb03882146c,0x6035ad7214604d03,0x4d72146e6d037214,0x2145cb0372146039,0x35a82141a6cb038,0x212ad460372146cb,0x14603721460ffd37,0x362146010e37200e,0x146055d3645d1460,0x3e4d8214503e4d7,0x4603e4d5a82141a6,0x982170d4602c3821,0x320e72170d46030,0x2170d46069382146,0x450372170d460388,0x382146ad0362170d,0xe460372170d41a60,0x3721460340e72130,0xe146037214650e0,0x60362146070e3726,0xd8146001d36f0d14,0x3d0d7b82174603d0,0x1460693d0d821460,36584595445890]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 929 [0x21f707aaa9aaa9aa,0x52a92b21f3a9072a,0x92d21fc21fa9aaa9,0xf031ff21fe21f726,0x20331f231f210131,0x190806219261911d,0x70767606b503070,0x19180631f6531f03,0x611911d101191841,0x831f731fa21f13b1,0xa31f159109931f14,0x1f3739c6a9c09da0,0xfa621d731f021db2,0xc06fa3196d934083,0x54085b31f357570a,0x531f5820f6a190d9,0x5605262831f0820f,0x91480c21f1484862,0x1f4190d948484095,0xa0f7131d09590c3,0x1f131d8ead983858,0xa0fead91931f80d2,0xa899a8ead90d31f0,0xf0041ff31fe31f79,0xf07631f07f21fe21,0x3141f89303967a31,0xa39d31fc31f89589,0x64b0639606073907,0x41f084601241f009,0xf08411d010606043,0xfc0619541f07441,0x6aaa0290202610fc,0x741f57641f576aaa,0x2192691958402857,0x7196d93408376b06,0x941f786b938841f3,0x78d919899d905830,0xf7190d948484783b,0x1f76a1a709590a41,0x7191ad41f8c41fb4,0x789051f8f41fe41f,0x41f37641f573151f,0xb41f7aa41f941f78,0x899a899a7e41f397,0xe906396060251f7,0xf41fc41f6048351f,0x84451f07060e90e9,0x2a0619551f02a190,0x2a0051f20d41fdb0,0x3a315606b0102a0,0x1f61f9075609c026,0x1a0f6a60f903a365,0xab9d9b941841716b,0x1f1a0fb9f91f9516,0xeb1f91b9f951f975,0x951f0152851f11b1,0xb51f1216a51f1871,0x91c90c900917c51f,0xd51f184121017910,0x7f51fe51f13b1612,0x1591091c90c90091,0x1f5161f061f0899a,0x51f0b51f751f5765,0x711f5711f01b262e,0x97a39361f261f560,0x8c51f3531b36a063,0x83739a39d939f51f,0x939d9358339d931b,0x361f90f91461f08d,0x405184b60606c03a,0x4848261f409f9148,0xc2a0f7561f8d94f9,0xaf9105185ad98406,0xaa8f958361f2a0f5,0xf269132313aa6afb,0x19141841371aa3a0,0x213661f3a0f19269,0x1f871021bc6a8691,0x83861f4a0f2d9176,0x474848d9198240bc,0x2591021190d94348,0x61f3496a423961f4,0x49d61f8c61fb61fa,0xf191af61f83e61f,0x8271f171f071f3fc,0x1f83471ffc0f371f,0xf2323ac23232a957,0xa92a9aaa9071fa61,0x2323a671f3210232,0x233a15acaa20771f,0x21171fb61f213121,0xfb8871f181310121,0x271f091c61f9b109,0x1311b1eb1eb1fbeb,0xa71f1216131971f2,0x19184b71f13099b0,0x1fda109161212101,0x13b13b1371f091d6,2644559647]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 33 [0xd0d5a8214503d0d7,0x8a14602c38214603,0x37b828a17460382,0x8a1460309828a146,0x38828a146069382,0x214603b0d728a146,0x41a603828a145037,0x728a146035a828a1,0x3a10f7214910f603,0x4c63c14603621460,0x372146dc03714603,0x460390e72180e460,0xd8214602c300d821,0x300d7b8217460300,0x1460300d09821460,0x2c3821450300d72,0x5c217460385c2146,0x30985c2146037b8,0xc2146069385c2146,0x450375c214603885,0x85c2141a60385c21,395695227738]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 912 [0x961f861f37661f89,0x99a471f393e61f7a,0x71f671f39a899a38,0xcbc0623262c71f0a,0x20202033a02028f,0x1602020571ff61f2,0x60101d71f6708070,0xa9aaa9aaf71fe71f,0x61081fa9710101aa,0x81f281f181fa50f2,0x81f2a930101481f3,0x2781f681fa942045,0x2a92621926192509,0x1b12981f69a9881f,0x1f1718171a9a81f1,0xc81f101ac11916b8,0xe81f791d81f21213,0x30803f81f080a901,0xf191f670160091f6,0x109491f391f60291,0x791f691f591f11b,0x9991f1093b1891f,0x14141b91fa91f091,0x1f09109c91f109eb,0x13095a0f6ae91fd9,0xd91909713b315095,0x191f081f13b6a191,0x9f91f5a0f09d918,0x1f09a899a09d9091,0x1f281f181f1a1f0a,0x89c91f991f291fc8,0xf01b39639f91f897,0x64a1f8933a1f2a1,0x1f39893963965893,0x93906a1f49895a,0x6fc009009017a1f,0x1b0409a1f8a1f09,0x9009040094baa1f,0xb6a4bca1fba1f090,0x960900937da1f34,0xa09380196d934083,0x5fa1f35757ea1f56,0x201b06a190d95408,0x9062860526090090,0x81f881fe71f0c0f1,0x19d91f8a91f391fd,0xa1f88a1f5a1f0c0f,0xf981ff71f491a19b,0xe91f8b91f491fe81,0xaca1f89a1f6a1f49,0xd914141b1f0b1f16,0xf5152b1f316a0f99,0x6a0f99d9998433b1,0x14199d9994144b1f,0x75b1f50406a56abc,0x1f5352624046b1f5,0x919048454607577b,0x378b1f36a062192d,0x49b1f36a5ad9348,0x1f070646435a65a4,0xa9601601601704ab,0x3a952a9360f70b1f,0x1fbb1fa952a99b1f,0xaaa9aaa9aa2692cb,0xf360f2610101aaa9,0x10c1ffb1feb1fdb1,0x19261924204c9210,0x91814171c1f14262,0x119161a92c1f1411,0x1f101ac1200d1302,0x904034c1f040123c,0x5b1f071b1f64080a,0xf89605c1f6010603,0x8958936c1f8974b1,0xa899a899a397a393,0x1fdb1f8c1f7c1f09,0x6394045c1f3c1feb,0x4606ac1f9c1f0439,0x601601fa80390639,0xa960101190706907,0x692102169a969269,0x69cc1f20bc1f2692,0x9219269192009212,0x12dc1f1ab1191826,0x121012121191ab72,0x30690b90280b9212,0xf0b90b90160f90b9,0x691091091eb86ec1,0x1d1f010d1f2fc1f1,0x91092d1f11918709,0x9184091210119180,0x91093d1f10910911,0x1f03989398939890,0xec1f0bc1f25d1f4d,0x693949393d1f2d1f,0x4939493903949390,0x16d1f604b8f9039,0x8090190846009009,0x427d1f0690202190,9042521604757768]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 35 [0x36c8214602c36c8,0x2146036c7b821746,0x936c82146036c098,0x2146036c88214606,0xa6036c82145036c7,0x72146036c5a82141,0x603a0e7275d14603,0x2c37217462c37214,0x2a914602c3821450,0x2c38214602c35a8,0x14602c31b8ca2146,0x2c3821c94602c382,0x4602c3aa86b21460,0xea7214602c30b821,0x21746030a8217460,0x14600a62174600a7,0x6309721746030982,0x8822917460382174,0x9217460382174603,0x450372174603598f,0x4490372175036217,2286147559959]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 1058 [99103387494551802,0x69a969a926926926,0x92102169a9692692,0x12699d1f208d1f26,0x169119100d720092,0x121012121212ad1f,0xf9602b930690b92,0x89b80bd1f60160f9,0xd1f1691099b19b17,0xf109ed1f01dd1f2c,0x9121018da409fd1,0x9090e1f109da1da1,0xa393397a397397a3,0xe1f07a397a393397,0xfbd1f08d1f22e1f1,0x3906069390e1ffd1,0x1f60486908f90f90,0x2028db40096013e,0x202a0db24e1f069,0x1f3483835e1f7802,0x41906981987e1f6e,0x1194694345471948,0x9590348e1f7090,0x70625739e1f53605,0x1f741d3760739089,0x37373397498e1f5e,0x7b0be1f19c06ae1f,0xa03a3101229ce1f0,0xfe1f0ee1f60de1ff,0xa5022902a065032a,0xf1f6596e1f679602,0x1f601f1f63a37950,0xa60534a3f1f69c2f,0xffa64a56097e1f64,0x8a0170f8afa9c4f1,0x88a48a5f1ffa8ab9,0x1f170f8a28afa48a,0x1fa06020520520ae,74012463173535584,0xa6797647f1f67606,0x679679646867968,0x1fa0170198f1f0fa,0x1daa8baa60101fa0,0xaf1f9f1f21d56b52,0x90fbf1f5690f5269,0xfdf1f5690fcf1f56,0x921926919ff1fef1,0x92a91928b2a9aa26,0xba92a9102f002f2a,0x10212a92a925aa28,0x8b302f20202f28b2,0xb2a92a920402f212,0x2f502f2a92a9aa28,0xf802ffb702f5fb60,0x58ba02f58b229902,0x8d02fc02f58bb02f,0xb6a229252d9e02f5,0x9fbf02f8fb702f5f,0x8212f112f8b012fd,0x38d9412f5d9312f5,0x29612f512f3723a9,0x2f5056b5f920202,0x720d32610d707607,0x62526b950912f535,0x25353a30d3605370,0x51d9f1f590f0106,0xa90208802f00abb,0x71590f0590fa902,0xfd12fc12f40d40d7,0xf022f3010f12fe12,0xb05222f203020122,0x22f4422f322fbb0b,0xd722f4bb8622f05,0xbb303050200c60d5,0xbb22f0abb99a22f4,0x22fd22f0c22f799b,0xa912120f22f6902e,0x95213c940d721a91,0x952134c9032f312c,0x912c971c70d1424c,0x961da21f72169c96,0x9c913baf1f61d1c,0x61d161df02f902f1,0xf232f40d10d10d71,0xc91c9532f432f332,0x2f14832f732f632f,0x909b32f4c9a32f93,0xc91c909c9c32f59c,0x297276769d929691,0x2f297e32f296d32f,0x42f2959295042ff3,0x6919269192969191,0x42f25272342f242f,0xf542f24921925234,0x272727012f219642,0x2f27842f27742f27,0xf249219a42f20994,0x1f571d3b42f27e21,0x2112f58959a53967,0xd57370b7db1f181f,0x9232fc12f7330d20,0x5229d42fc42f3722,0x152f052ff42fe42f,0x25249539352f252f,0xf71d771df21f7229,0x202f5bf1f552f452,0xfeb1f281f71da02f,0xd652f70b78d1fbc1,0x32fd12f730d41d20,0x52f752f742fd32f3,0x52fb52fa52f952f8,0x2f5f52fe52fd52fc,0x2f362f262f162f06,0x7031f2662f562f46,0xfcf1f581d23762f2,0xfb1f381f2b02f302,0x9432fe12f735730b,0x29962f862f370b22,0x2fc62fb62fa62f52,0xd131f72292e62fd6,0x1d35381df62f3781,0xd1fcc1f0c1f481f8,0xf532ff12f73530b9,0xf072f370b842fe32,0x53535372f272f172,0x2f672f572f472f53,119]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 34 [0x17603721741a6038,0x89721746038982a9,0x2174fb6038217603,0x94603821746030c8,0x3721d946037217d,0x746039a82b10f146,0x3efd72146039a721,0x82178b4603821460,0x97460382174603bc,0xaa86b2174603821c,0x1746030b82174603,0x14603721421d0362,0xb72169d460372d0e,0x145037b721463097,0xb8982141a6037b82,0x4fb6037b82146037,0x7b82146037b0c821,0x146037b821c94603,0xb82146037baa86b2,0xe0e30982146037b0,0x214603c10f721460,2938099478680]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 1125 [0x54b509232a930202,0x53750d360212f50,0xb3ae42f3262c90c9,0x4c9352293872f532,0x2515126209260950,0xf15229157157b51,0x57545e50f972f5e5,0xd323a9352291252b,0x5312293a72f53770,0x3136085056c5f921,0x5313a32bf42f3261,0x71625265a5045353,0xd72fc72fb72f2b71,0x1fb50ff72fe72f15,0xf1b50fc02f151df,0xf2b942ff32f131b5,0x5182f4514082fa62,0x192482f1382f282f,0x2f0ba023293312f2,0x9582f23a052f3263,0x3269292009232922,0xd9269232682f2932,0x2f32732f07902369,0x1f26920592323a15,0x92a9782f291de923,0xf402fef1f5092a9c,0xe95e92c9581f2d02,0x9912f53c950d882f,0x32fc9e9422f322fc,0xdf52f591dc922928,0xb082f591db62f591,0xd522928a1d082f52,0x9229209259509a1,0x84771f5094e9331f,0xc4912f5e94094194,0xf4095909522f4740,0x5590945434747252,0xa8198a82f4194694,0x305229152c102126,0x4951985f60fb82f5,0xd1702a90a902190,0x4a1d52b3180d7137,0xff1f5050f212292,0x932f622f10512085,0x2f50062f580d0229,0xfc82fa1d51580dc6,0x80d781c82c902d82,0xf805181986984058,0xf80da42f142f1a32,0xa4e82f8505058352,0xf82f4070f3c41946,0x9242a11d21946945,0x2192424522924540,0xfba2b92292bae02f,0xf2b70f229b32fa22,0xb70fd62f2b70f162,0x50929229269182f2,0x923269292192c82f,0x9d92692692691926,0xc32fb22f79627926,0xe62f26262f269269,0x25d82f259282f269,0xaa092f412f219269,0x7192f2b928a2b1d2,0x2b1d2c98ac22fc92,0x2b1d472f2b1d362f,0x2f2524382f292f25,0x92192e82f8242439,0x6982969492f26924,0x29592f6976910291,0x12969572f290462f,0x509269692f290429,0x697792f692492f69,0x29695269892f2952,0x79669d929692992f,0x969c979d22fc9629,0x2969672f296562f2,0x2f6919298294482f,0x2192280f7b92f2a9,0x8219269c92f21925,0x662f2280f210212,0x82f4212280f772f2,0xf0f3537a92f2802a,0xd1fdc1f2c1fa81f5,0x92f535353537ca7a,0xf780a2ff92fe92fd,0x19850505840581a2,0x1841091091190698,0x5431542a2f709419,0xf374194694559094,0x97897262360359e1,0x2a2f1a2f70b70b73,0x81f233a2f2739749,0xa2f4a2f37373c1fc,0x33af905229252295,0x1092654105a72f35,0x22923e90e9603213,0x3a122913872f1621,0x1531015a1612b313,0xba20920682f233a2,0x2582f29229213ba0,0x925920233a23235b,0x2790f8a279235b07,0x6a2f28a2d92f790f,0x2f2192492428248a,0x2790f28a28a2ac7a,0x9129e92f1ab12179,0x29129108a2f1ab77,0x77949a2f79ab1791,0xb7900d229ab7900d,0xab479829f92f679a,0xab297967900d1979,0x217119aa2f172129,0x1012120a2f149121,0xf960a90190321212,0x4840ba2f60160f90,0x900919469430c419,0xf046430960943600,0x1da2fca2f0403512,0xb2f6190d07ea2f0,0x6b9037b031b2f0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 35 [0x60384d72ac146037,0x7214631d03098214,0x4603098214631d03,0x146b4d0309842d21,0x8098229146030982,0x9214603098214603,0x309721460359098f,0x982150309621450,0x916030972a914603,0x95a821603098972a,0x2146030982146030,0x98214603091b8ca,0x1460309821c94603,0xb821460309aa86b2,0x40380d6214603090,0xa6036217a4603721,0x39c62146039c7217,0x3722914669372160,0x9146069382145069,0x938214606938982a,0x14606938214fb606,0xb8214606930c8ca2,8931797297]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 1109 [0x2c872b2f80512f18,0xb2f290f4b2f3b2f1,0x87b2f6b2f3487835,0x819369831c869819,0x38612f083c1d613,0x2f02a05070090593,0xb033aab2f6800f9b,0x903bb2f06b9037,0x94f81f0419084009,0x402a612f04703c40,0xb2f474095909cb2f,0x3eb2f4194694745d,0x59ca2f6696095904,0xf6fb2f0796796b93,0x3c2f2c2fa0d670c2,0x9da2f66962604c2f,0x656b96b5c2f63b90,0x6b966c2f0800f24a,0x80708c2f7c2f60b9,0xa03c030504cb2f0,0x39c2f0707070990,0x2c90d14060b9ac2f,0xd70901090454c310,0x2f02b2fea2f14010,0xf59059fb2f09049b,0x1070f910f91096c2,0x1b94c73154cbc2f5,0xf0cf0f01b9164c6,0xc2fcc2f7010d71cf,0xc04cfc2fec2f010d,0x96696593b2f67604,0xf6b9761963656361,0xd2f2d2f631d2f0d2,0x2b969649a0db9603,0xc1d64b2f0b2f0967,0xb9490c2fb909ab2f,0xb90b93b94d2f5b97,0xd2f6d2f767275d2f,0x32629d2f68d2f267,0xeb2f5b2f35339389,0xd651f30f90739349,0x73730d20d3603b0,0xfad2f36d2f67cc2f,0x6ed2fdd2fcd2fbd2,0xb30d20db0dba2f30,0xc2fbb2f1b2f341d0,0xf37b0d631f77c2f2,0x1f291fb0d3b0dfd2,0xf0e2f7bd1fec1f5c,0xc2f9c2f732e2f1e2,0x2f3e2f37d2f0d2fd,0x2f7e2f6e2f5e2f4e,0xe1f020ae2f9e2f8e,0x705be2f06b0229f,0x3a37bad2f026190d,0xe2f60ce2fb905050,0xfe2fee2f0404050d,0xf2f0f2f18c2f3c2f,0xf17071df0f0df0f1,0xf2f2f2f7b8d2f1d2,0xf6f2f5f2f04f2f33,0x373739f2f8f2f7f2,0x9d2f61616432b37b,0xa0507ce1f06af2f3,0x502290206507b033,0x6b2f626bd2f02620,0x6ec2f07953f1f659,0x2f653a3cd2fa0d67,0x656bcf2f0f1f60bf,0x97b2f6260533a65,0xdd2f6fc2f0800f56,0xf2fb98a650f2b965,0x8040b93b90ef2fd,0x50fb96bff2fb9408,0x27003fb928a28a06,0xd2f650fb94c08ab9,0x90103fb95207e2fe,0x602af2f4f2f0523b,0xf030690360690b90,0x8e2f303f07601203,0x3f6364403f64606,0x86696b963603f675,0x9e2f64c079679646,0x3b9703f0b905f2f,0x9010b902b907803f,0x51f3903f76ae2f0b,0x40f0f591f430f0f8,0x3f37cd1ffc1f0f0f,0x3f4c03fb03f34a0,0x9971f5d1d27e03fd,0x24691f26a5851951,0xf547013f57f03f57,0x24354313f213f113,0xd1d7229219269519,0x1f4613f513f5413f,0xd1f0d1fd1d4d1d79,0x813f113f54713f7d,0x383b13fa13f4913f,0x69343537903f3719,0x7603e1d951f37193,0x13f34d13f37c13f3,0xe1d023f3064f13fe,0x223f34d13f3123f7,0x1d4e1d891f47323f,0xf423f47ed1f1d1fe,0x8723f4623f848523,0x7397897848095904,0xb51f923f823fa70f,0xd1fa70f4991fa71f,0xf3b23fa23f7fd1f2,0x7c13f37f03f57903,0x4723f7397497270f,0xf23fe23fd23fc23f,0x333f233f133f033f,0x733f633f533f433f,0xa33f1eb1933f833f,0x1d13f0152a03f1ca,0xf233f1812129b33f,0xf091c90c90414c33,0x4f33f1e33f791d33,0x113f51312b109591,0xc904333f15a16131,0xba3ba49ba0914c90,0x213f2093ba043f09,0x9433fba09ba09309,0x9c90f799b143f095,0x13f6795279b03f67,0x7959243f799b759e,0x91343f79533fc90f,0xf5947909143f5977,0x95b3543f799b443,0x3f27935b695b9b59,0x33f5b59795937931,0xaeb743f09643f596,0xf4a094a19843f094,0x3f4a494a0959943,0x94a09f13f60952c,0x643f09733f4a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 33 [0x930b86b214606938,0x2291460388214606,0x9146038229146387,0x722914603598f922,0x141a603822914503,0x38229146035a8229,0x41c6037229141c60,0xd72291460352d821,0x14fb603821460352,0xc8ca229146038229,0x46031b8229146030,0x82291c9460382291,0x14603822914603aa,0x91460395d822932d,0x60372111e4603722,0x72146382b7214d5d,0x1a6032b82145032b,0xb82146035a2b8214,0x46032b8214fb6032,0x82146032b0c8ca21,0x6032b82146031b2b,0x2146032baa821c94]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 941 [0x1a13f29d03f1691,0x33f181a43f09423f,0x591591b43f091098,0xf01b13f2e03f1491,0x410914933f109523,0x1597040d14147141,0x90e43fd43fc0d109,0x4847415910917095,0x975970a809590d0d,0x6153f59159053f79,0xa00a29253f61291,0xa0453f0a4597353f,0x9e0d0a19553f0a80,0x753f997990a990a1,0x9099853f49980990,0x7990979949f0d996,0x53fb53f09109a53f,0x97992d53fc1d121c,0xed0f072149e53f9,0xed0f89039089039,0x3f7063ff53f0ed0f,0xc2f07d12fc12f016,0xfc0dd0dc0d723f79,0xa53f053f7d0d270,0x3463f03363f263f,0x503763f663f563f,0x63f7963f863f0503,0xf49039c63fb63f0a,0x14040160d0390d63,0x909900ae63f00959,0x3ff63f0704040600,0x2009591404040407,0xe9022f0160d0290,0x50b53f153f1d43f,0xf906173f089900a,0x730c3603190830f9,0xf6e9d43f0e9122f3,0x3801936934083c53,0x373f07040106273f,0xf02a222f00a09903,0x2080d53f253f1e43,0x5753c51908190290,0x956954085473f357,0x2aac2f52a202021,0x285229052292e43f,0x9090ba01573f0290,0x99673f099809909,0x670f0a0496099099,0x1795979059790bb0,0xa863f670f773f0a,0x2060206070a1873f,0xf0a00a45979990a0,0xb73f080a0a73f973,0xac73f00a800a01,0x90a1900a07959079,0xf1d73f9951d9989,0x90990ae73f09996,0xa083ff73f9980994,0xf99094a0094a0bb4,0x920602060963f960,0xf1851d48994a0a09,0xf4994841e0d40c22,0x92273f840183fa63,0xd0a99283f849909,0xf1483f840383f41f,0x60b63f4794840d22,0x51d9980a480a0298,0xe0d9988a10e22f18,0xfc60f553f9909991,0x3f8990583f990c63,0xa9980a899099217,0x80683f0ad60f1f0d,0xa5987910f22f1899,0x860d63fd60fe53f0,0x285190780a80a029,0x2857883f57783f57,0x2902192695195840,0x983f376031908370,0xa83f380193693408,0xb83f4848623f486,0x3c83f73978970959,0x70f7983f37783f57,0xf0bd0f073974973,0x83f0b83fd83f70bd,0x93f193f093ff83fe,0x959073f04393f2,0x3f040ea0790e90e9,0x93f02a0095902ae6,0x593f0ba02a404044,0xa0ba0baea49603ba,0x279e90f797c0ea04,0xf797c7790a790679,0xfe90f7959797c693,0x7907791793f79093,0xc8790893f79479ea,0xb7c05b0703993f07,0x7905b07901907c05,0xa24aea4aa93f64a0,0xa31dea8ea994a064,0x4090ea79b93f0ea4,0x790193f4a094aea,0x8483f4a83f8284ea,0x3f47948a831d48ea,0x4090790840c93f29,0x40d93f479283f848,0x94797c8679297948,582240255815]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 34 [0x603882146021e388,0x2197d460372197d4,0x63d372146063d388,0x41e2146038821460,0x60388214651e0388,0x72146035988f9214,0xa914603882145038,0x6038821460388982,0x8ca21460388214fb,0x60381b821460380c,0xb86b21460388214,0x2146f5d062146038,0x3cad72112d46037,0xd7261e1460372146,0x45040d37214603d9,0x382141a6040d3821,0xd38982a9146040d,0x46040d35a8214604,0xa6038f9214503721,0x92a9146038f92141,0x35a8f9214603898f,0x148ad6037f921460,2]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 867 [0x9109109141411914,0x3fe93f0910910910,0x4143141090a3f1f9,0x59c90942a3f1a3f1,0x21851921591091c9,0x3522912c57bc2f51,0x24357543b0f3a3f5,0x1415141219169519,0x4a3f109159141414,0x3601319083090c90,0xf31936937353731c,0x41646435a3f61032,0x91096a3f11914141,0x9159141414146910,0x597591da597a3f15,0xa459191da5965929,0xa3f7097597da191d,0x3f594aa3f9a3f598,0x70919140949119ba,0x91909495a3f09209,0xea3fda3fca3f0970,0x9fa3f7097097094,0xdf1d894890a3f394,0xf0b3f34370fd0dc0,0xf3433b3f2b3f41b3,0xf394734a3f5451a3,0xf7397a3f494496a3,0x3f4b3ff1d7f1da31,0xd4c91fc71fe51f5b,0xf6b3f70e1f3d1ff1,0xfcc2f332f232f7b3,0xa3fb83fd0dc0ddc2,0x3f9b3f8b3f4fa3f8,0x3fdb3fcb3fbb3fab,0x3f1c3f0c3ffb3feb,0x3f5c3f4c3f3c3f2c,0x4f33f141417c3f6c,0x3f0c3f8c3f13b141,0x3f091c90c904149c,0x14b33f1bc3f591ac,0xc3f1414141410959,0x409780f0090c9041,0x920903094cc3f09,0x901dc3f09ba090,0x80f09ba090ba632f,0x9daec3f09592c3f7,0x459659259870f0a5,0x979870ffc3fda1da,0x3f591597959ec2fc,0x1d3f593c3f870f0d,0x945909ec3f597591,0x13d3fda45932d3f5,0x70f020905909770f,0x2f5bda5905925907,0xc3f770f597959073,0x95d3f09424d3f594,0x3f093b6d3f094091,0x98d3f02d0902d17d,0x960920902d99095,0x2d094a09fc2fc94a,0x141414d3f095c3f0,0x91096c3f1b43f09,0x914141591591a43f,0x9d3f7197097c3f10,0xd3f5719bd3f8ad3f,0x519ed3f57dd3f57c,0xf371943837195854,0x301e3f7190e3ffd3,0x2e3f719345471958,0x3f7399a9d3f39194,0x7fd3f37cd3f5733e,0x3f7397392e3f1e3f,0x397e3f6e3f5e3f4e,0xd3f09399e3f28e3f,0x4e9ae3f09e9094ba,0x3fe909e909009526,0x191bc1810920918e,0x51710e3f252be3f1,0x27de3f121ce3f271,0x3ee3f17149219121,0x3f516c185a109171,0x29e3f15a15a131ed,0x2a22a4fe3f2725a1,0x2a2fcbd3f0920f3f,0x3f77a0920922a092,0xf70d2f6d32f2961f,0xf3f6739498a3f053,0x62964f3f4933f3f2,0x6f3f5f3f49549329,0x96096e959677f3f6,0x46598f3f64669645,0x5cd9295c9f3f5946,0x1af3f29711d2f291,0x6cbbf3f296129229,0xb192902942962959,0xf615290cbcf3f29c,0xf636696362967df3,0x465965a61f32fef3,0x291926f9860ff3f6,0x9104f6297297004f,0x22a204fdb0db4592,0x429059292292a596,0x3731931a59295929,0x383499a3f0ba042f,1717396]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 41 [0xd46037214603a7d7,0x37214603c2d72160,0x4dad60372116d460,0x6037271e14603721,0x214503d1d721f9d4,0xd1d82141a603d1d8,0x389d1d82a914603,0x2146035ad1d82146,0x9ad3721b7d46037,0x372a4d1460372146,0x1450359721460e0d,0x35982141a6035982,0x4603598982a91460,0x37214603595a821,0x14503a3d7214a1d5,0x95037214501ad372,0xec72145034a72141,0x214591d037214503,0x4503db7239145037,0x2d0372145033a721,0x7a0d21450372145a,0x50390d7214503b2d,0x50372141a5037214,0xa72145038972a914,0x214fb50372145035,54258847799]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 1260 [0x304f49549751951a,0xf4a2d2f54a1a4585,0x41a549549aa3f353,0x4741943d2f242f8a,0xf434545f3f49453f,0x385849781981aff3,0xf49ba3f80342f11a,0x71a6a51a9f3f86f3,0x4f57504f57404f5,0x704f371a58546496,0x4f71a804f349438,0x3154a04f71a58309,0x4f573b04f77a494,0x4f904f7a704f374,0x629d04fc04f6497a,0x64e9e04f6e964929,0x29521596596e9659,0xcf04f1cb5171804f,0x16cb014f1291d915,0x17114f171cb19129,0x616161613604f613,0xadb42a214f292a61,0x4f6292a192159292,0x9659292adb592931,0x49574d2f5db0f195,0x14f535ca3f753f79,0x31958545195db0f4,0x9442f31943837349,0x542f119319da3f07,0x7a0f194987ea3f80,0x474494195830514f,0x5d2f642f79419345,0x3919614f419853f4,0x93395393714f3949,0x4f814f7614f514f3,0x77d2f6d2f742f291,0x14f49749fa3fa53f,0xf39d14fc14fb14fa,0x80f60939f14f2e14,0x2640919024f09428,0x67124f09e9090095,0xf880f09e90962609,0x292092095a096e14,0x1925219242126c0f,0x2f21324f219224f2,0x6c0f121424f2718d,0x25a20926c0f524f2,0x724f624f5a249219,0xc1d824f1715a3790,0xa526165a2098b0f7,0x942f215a40915a05,0xb0ff14f61619d2f6,0x924f2425a0920968,0xf29b0f7a24f21924,0x9b0f29092b24f9b0,0x920922a0922a092,0xf9d24fc24f08939a,0x452fb42f0e24f897,0x4b3f823ffd2f3a2f,0x99a3963901b39639,0x3907a39034ff24f8,0x1f37134f89063960,0x34f7a334f234f392,0x899a899a534f3934,0x5b3f0923f552f39a,0x8970639339339639,0x634f741d37607390,0x9749934f834f734f,0xe31f706a34f37373,0xc24f3251f7ccf31f,0x9c34f9ab34fcc3cc,0x34fe34f89d34fcc8,0xf0a1fcc3cc061f3f,0xb37371e1f4d1f7c1,0xf53f71e2f0e2f370,0x1f3f6b3fd83f063f,0x44f144f044f3814f,0x70b544f444f344f2,0x463f844f744f644f,0x2b3fb44fa44f944f,0xe44f49d44f39c44f,0xf154f054f339f44f,0xf554f454f354f254,0xb7397897754f654,0x954f854f7ca370b7,0xfd24f3041f739749,0xc0f33c0f161f33c0,0xe1f5d1f8c1f1a1f3,0xf3163f72e2f37372,0xfd54fc54fb54fa54,0xf164f064ff54fe54,0x9564f464f364f264,0x64f664f370b33938,0xf37360f907393497,0x3914f677b3f07652,0xf90f906964f864f,0x4fa64f3603390893,0xf404752fc64f37b6,0xdc3760f3a14f64e3,0x2d064d64f3393493,0x9a9c1f2a1f012d01,0x64f890390890e64f,0x44f012d012d074ff,0x42f864fa54f144f0,0x23f3e2f4a2f852fc,0x74f9b3f8b3f263fc,0x374f274f7463f071,0xb14fc04f2f3f5e3f,0x22ddc22d0d64f3ca,0x50ca030674f574f3,0x4f0974f874f774f3,0xd74f39c74fb74fa7,0x84ff74fe74f490,0xf37184f339389339,0x90f9393493ca3f70,0xd23f952f244f360f,0xf3c14f66e3fab3f0,0x908903906384f284,0x2b3f4484f0743908,0x943dc503ca22d070,0x2d032d3904944903,0x2d032dac1f3a1f03,0x2fd42fb54f344f03,0x363f044e2f5a2fa5,0x4f3f3f7e3fbb3f4,0xf284f322d03d14fd,0x4f784f030684f584,0x2f37984f39040488,0x49339cb3f0e23fb5,0x9339339b84fa84f3,0xc54f444f67ac84f3,0xff23f5e2f6c52f29,0x49749db3fe83f663,0x949584f574f3d84f,0xa394934932962963,0xf37094ff84fe84f7,0x2f3294f194f7a390,0x49349eb3f0033fd5,0x99a494f39394f7a3,0x94f39339497594f3,0xf2d54f544f6794f6,0x763f133f6e2f6e52,0x74f34939fb3ff83f,0x39262649349684f6,0x33908930f90f9393,0x404e42f37894f360,0x9349353e14f68e3f,0x5390202064994f33,0x54f02a94f58959a,0x3f0233fad2f5e54f,0xca2292b94f5750c,0x4f994f52290dc5dc,0x5d94f395229023c9,0xf339389350e94f49,0x90f9393493537f94,0xc3f0333ff42f360f,0xf0a4f3f14f69e3f1,0x5395895062a4f1a4,0x9549535ca5073a4f,0x5f54f154f0202023,0x229042292404bd2f,0x4a4f33924020a4f5,0x92c3f0433f052f37,0x4f39356a4f5a4f33,0x2f5064f254f67a7a,0x3f093f863f533fcd,0x774f68a4f497493c,0x4f5470f5470f784f,0xaa4f9a4f7a39491a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 38 [0x45031b72145030c7,0x4503721c94503721,0xb7214503aa76b21,0xe1e41a6038214503,0x37219941a603821,0x41a60302e8219946,0x35a7211a60389721,0xe2141a6038241a60,0x382141a603fad8f1,0x41a60372a9141a60,0x382a911a60372a9,0x1a6031b8ca2141a6,0xb86b2141a6038214,0x460c4d72141a6030,0xa62a91460fa72a91,0x91460e3d3821460f,0x5b72a9146035b82a,0x2a914da037214603,0x94603897214da036,0x60382a916035a72a,0x9146030c82a914fb,0xaa82a91c9460382a,0xba1460382a914603,0x36a9ba1460372a9,762182]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 956 [0xda4fca4f37ba4f7a,0x4c3f0633f152f37a,0xf39ea4f7ac94f349,0xf394970b4f59afa4,0x164f354f62b4f1b4,0x93f963f733fdd2f5,0x4f874f649395c3f1,0x34f399a3b4f39588,0xe1f964f264f454fa,0x397e2fed2f362f2a,0x93fa63f439274b4f,0xf439235b4f394392,0x395394f39384f974,0xa4f247b4f3936b4f,0xa8b4f3949ea4f392,0x462f29364f554f07,0x7496c3f833f8e2f0,0xab4f493609b4f49,0xf7a398b4f4954936,0x495493cb4f497bb4,0x29464f654f67a393,0x3fb63f49e2f6562f,0xc84f494a74f64939,0xdb4f7a7a4f296296,0x393fb4f397eb4f39,0x64f754f039493395,0xf933fae2f0662f25,0xb4f39039049397c3,0x90f910c4f00934bd,0xf400900960091900,0xe94600900938c0c4,0xf4e91c4f30960943,0x960946433c4f2c4,0xc461f30ce9241f8c,0x85c4f8c84c4f8c38,0x1f6d1f8c48c7a1f4,0x960d43e950d30c3e,0x4f0c124f7f3fe94e,0xf6c4f3e93750d389,0xc4f8c4f341c4f7c4,0xf19ac4f4e9760d49,0x419dc4fcc4f69bc4,0xe94090e9fc4fec4f,0xf0141096e9430c4,0x37943e943e909382,0x11c4f48734640d4f,0x6326236202574096,0x9646096096792c4f,0x966960960960961,0x93646090d4f3c4f6,0x16c4f1d4f04b0590,0x612d4f0e90404050,0x93d4f03a34994f02,0x4f09064055904322,0x365020205d4f604d,0x48536d4f53a32625,0xd4f8480095917c4f,0x6e9596798c4f6847,0x9659d4f593a38d4f,0x3a6096094bad4f65,0x64a9c4f609bd4f63,0x901ec4f6509609,0x59059090cd4f6009,0x401fc4f009dd4f0,0xf2f5126a86009009,0x52291fd4fed4f80,0x850ae0f0e4f5ae0f,0xf2f5121981a51985,0x522912e4f1e4f81,0x8585042d3e4f542d,0xa86e4fd95e4f4e4f,0x33fbe2f5be1f42d6,0x324fd9be3f8c3f8a,0xe4f581d4fa94f42d,0xfed4f8d98e4f5d97,0x22912c17b01511e4,0x515179e4f1515151,0x1ce4f79be4fae4f1,0xffd4f129127157b0,0x2cde4f1515152e4,0xf4ffe4fee4f1515,0x90d2c51918191f4f,0x1192f4f718717157,0x51fe0f11913f4f69,0x190d51fe0f1fe0f1,0xb94f2c424faf3f18,0x4f5f4f4f4f512d4f,0x13e4f0e4f7f4f86f,0x91de4f9e4f82f2f5,0x4f85831010ca0522,0x1dbf4faf4f9f4f8f,0x1d85301d83801d80,0x5df4fcf4f3801d80,0x3f8c33f3f2f3972f,0x4f014fbf3fde3f9c,0xfef4f3ca3ca3ca52,0x5f8005f535358ff4,0x53a32613538ca310,0x848229182ca4205f,0xf2ba02297e4f0190,0x90202305f03a34f4,0x5c405f020204921,0x94f35f4f279020d9,0x192bc285c19023ac,0x1505f4f2f218e4f2,0x4005f246f4f28a14,0x8492192605f84282,0xc805f842941705f4,0x97915f2f2918d985,0x46294105f847f4f2,0x214e4f21925c1929,0xee4fae4f22916f2f,0x8282ec8f4f2ec229,0x5e4f819852d25692,0xfbe4f522917f2f51,0x5850ec9f4f5ecfe4,0xf5de1fec194952d8,0xec19ac3f8d33fce2,27867044895055]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 38 [0x34b72a9146034b8,0x898146034b6a9146,0x146ab0372146ab03,0x8982146012e38982,0x4603898aad214603,0x2146035a898287d1,0x35a897246035a897,0x8ca2146038982160,0x6038982146031b89,0x21460389aa821c94,0x35a82146022e35a8,0x46c1d0372146c1d0,0xa72146032e35a821,0x214bb036214bb035,0x35a842e2146035a8,0xfb6035a82152e460,0xa82146035a0c8214,0x35a0b86b2146035,0x372162d460372146,0x4603a1e7291e1460,0x3aa7ca14fb603721,0x6214603eb714fb60,0x81d4603721426d03,0xd03721460315d721,0x2b1e1460372146e5]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 905 [0x5c192829cb229212,0x4f27918f2f212d92,0x82cbaf4f2602290f,0x82cb12921852d282,0xf516e4f81a81952d,0xf051f4fce4f89f2,0x85850ef0fbf4f5ef,0x33fde2f5ee1f491a,0x5d4fe94f49bc3f8e,0x3b05fa05f1371858,0x1816135a16132b31,0xf13181191811918,0x31c8090f1090f109,0x824fdf3f1813170d,0x171871371770d31c,0x9d05f69169c05f19,0x5f3e05f13f94f1c1,0xc215f1115f015ff0,0x133a315f17913131,0x86131315a16132b3,0x1e72f65a8679a05f,0x5fb05f868415f616,0x2f66c685a6968631,0x3d4f0860965a61f7,0xa0404022902ae05f,0xf026140405064033,0xf5306409590540a4,0x80326236202536d4,0x95918515f487d4f4,0xbd4f62679f05f640,0x4f615f616c90c965,0xf9d4f6064653a31a,0x65656c686264a015,0xa56c90c96560533a,0x8805f4848a115f85,0x382f2186c485a859,0x45a841715f4af2f0,0x648605a424052a4f,0x9215f861815f605f,0x486461482f686867,0x2915f01b0202190,0x20b15fa15f20202,0x4205fc15f03c704,0x2a02902022920404,0x80190801904c0f0,0x4052a404c0f04c0f,0x703ca24f004f2a40,0x19d15f470704705,0x3a4f3c190e15f69,0xc0404505515f205f,0xa0404f15f02a42a3,0x2d915f402a022902,0x25f457f15fc15f46,0x29245420202125f0,0x1f541f62d4243452,0xd462daa1f4353455,0x4353434e1f7d1f62,0x104f0f3f493ff63f,0x343473dcb24f314f,0x25f225f453534354,0x1904025f06902023,0x5f0ff0f020202020,0x90092904246912,0x905219405f033a02,0x202305f009020202,0x20db19033a02020,0x9225f0690400959,0xd4f090090090dd4f,0x5f0490202059059c,0xa3293ba192020232,0xf8a0f19dc3f573fb,0x293293ba372934a4,0x9429525f8294425f,0xf19625f87102911,0x19819483835a4f9a,0x41934547725f4198,0x92936a4f41940290,0x3a349ec3f0143f31,0x9561949925f825f5,0x900902901949194,0xd491a019807a4f49,0xf8794a25f77957a0,0xa0d579491a479b25,0x8a4f490d3f773f79,0x353491a615f58d4f,0x1d3f793f873f343f,0xf1f41a535349ca49,0x93f47c25f4bf2f51,0xa454341949a4f498,0x58497d25f8925f1,0xa4f49443f80511a4,0xb73f793235b1a58a,0x2479372723493d3f,0x2323ba4f49428798,0x4f49e25f8710211a,0x1a84984948383ca]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 23 [0x31b0c721c1e46037,0xd61c946030c71460,0x146f2d0372146050,0x14603721451d0362,0x6214ead60372d1e,0x2b9146037241d146,0x603bad72fc146037,0x2d76b1c946037214,0x1462e6037214603d,0xd037214603d10f72,0x21c7d46037214620,0x30baa7214c0e6037,0x372146e2d0371460,0x72e603721e10f460,532]
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := stepQ (nl := 1060) (nx := stop_x_8) (decH stop_P_9 484 [0xf4947f25f402041a,0x25f1949234354da4,0xf0643f319035f538,0x80194919491a34d3,0x590591902049191a,0x9691901952ea4f49,0x3fcf2f52f1f1c0f1,0xa4f1c0f196d3f874,0xf4a654a1958ad4ff,0x576aa0f197d3fd73,0x946235f864135f76,0x31956560b4faa0f1,0x3f943f35435f335f,0x3ca3198d3fb93fe7,0x535319635f535f37,0xf19735f87105119,0xf4195840581b4fba,0x2b4f419465647835,0xf035f1945419365,0x2f7a2f092f4f1fca,0x43b4fca0f19484ff,0x3f192f8a980f1948,0xf980f1948ae0d400,0x935f715f505f44b4,0x5c35f3b35f5a35f3,0x890f198a47e0d419,0x75c93f183f4103f5,0xb4f5890f519d35f5,0x954890fe35f53546,0x7f35f31951935451,0x19404292f3194353,0x940492f11947b4f3,0x5f84045f4948b4f4,0x3150951309491a14,0x303f592f11a71871,0x31a091099b4f4918,0x83490900937245f,0x45f5045f1a380494,0xa4085445f4954973,0x8549549090095491,0x4503f792f79491a5,0x5545f37949479f0d,0x7797f0d43645f579,0x15f705f4bb4f4999,0x7603f5491a6a51a8,0x49d93f383f4745f5,0x354495449845f535,0x4892f37945f31a5,0xf194943494353494,0x92f1a45f84194145,0x3fb92f119db4f40a,0x155931da0f191880,0xfda0f19718713595,0x758c0f1959159eb4,0xf5351959059b45f5,0x5840190858c0fc45,0x195905937d45f319,0xa45f19380194083]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 382 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[13,7,10,31,18,9,5,11,21,68,49,75,103,89,93,56],[114,231,72,106,191,125,79,394,395,81,115,475,476,153,88,127],[591,592,610,611,116]]
def stop_d_10 : List (List Nat) := decS stop_W 33 [0x603e4d72146cb037,0xd72170d46037214,0x28a146037214603d,0x14603721460300d7,0x2c372146036c75c2,0x7b72174603721460,0x7214603097214603,0x2914603721460693,0x4603872146032b72,0x60372146040d3721,0x7214603d1d7f9214,0x7214503621460359,0xa91460372141a603,0x6035a72146038972,0x6037214fb6037214,0xb72146030c7ca214,0x21c9460372146031,0x4603aa76b2146037,2286536406817]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := stepQ (nl := 382) (nx := stop_x_9) (decH stop_P_10 1261 [0xf2b21fa21f109309,0xd21f3ea0f0191c21,0xf080031ff21fe21f,0x331f2231f131fea0,0x31f431f130190190,0x1831f8731f631f5,0xa31f13091091931f,0x190190c31f2b31f,0xe31f7d31fa90f309,0x141f2041ff31f313,0x41f3241fa90f0190,0x19072441f0a90f3,0x3019080641f541f3,0xf841f30a80f1741f,0x9b41f030a41f8941,0xc41f6a80f0930930,0x190f41f2e41fd41f,0x6151f26051fa80f0,0xfb80f09309019019,0xf551f451f351f251,0x851f313751f2651,0x2a51f951fb80f019,0x190d51fc51f3b51f,0xf51f43e51f030190,0xf161f3c80f1061f3,0xf09309309080261,0x1f561f461f361fc8,0x61fc80f019052566,0x3030301901905257,0x1fa61f961f861f40,0xf4040d61f2c61fb6,0x4040071f2f61fe61,0x80808080d80f1080,0x371f271f171fd80f,0xf0671f2571f471f,0x971f2871f771fd8,0xf64b0fd31f610131,0xf861f361f251f4b0,0x4b71fa71f1591171,0xe71f6d71fc71f101,0x281f181f081ff71f,0x21f1581f481f381f,0xf69c41f769d9169a,0x1f3781f693709681,0x461f351f69981f88,0x9e9c71f1271f961f,0xd81fc81f1f959e9f,0x1f091fd9f81fe81f,0x7491f1391f291f19,0x891f791f691f591f,0xc91fb91fa91f991f,0xa1ff91fe91fd91f,0xa1f2a1f071a1f470,0x29101315a1f4a1f3,0x8a1f7a1f1d96a1f1,0x60fd41f7560f1014,0x71fa61f561f451f5,0xf7ba1faa1f9a1f13,0xffa1fea1fda1fca1,0xb1f062b1f1b1f0b1,0x6159d9f9e90a3633,0x7b1f6b1f5b1f4b1f,0x464ab1f09b1f8b1f,0x65910ab21f10bb1f,0x61f551f0a60ae31f,0x1ff9e91471fb61f6,0x1feb1fdb1fcb1f9a,0xc1f61c1f0c1f59fb,0xc1f5c1f4c1f3c1f2,0xc1f9c1f8c1f7c1f6,0x1ff50f10131bc1fa,0xff50f5651fe41f04,0xfcc1f1291571fc61,0x90d1ffc1fec1fdc1,0xf52d1f1d1f101417,0xf6d1f5d1f4d1f3d1,0x1ad1f9d1f8d1f7d1,0x23202892891a1892,0x1fc81f1289289320,0x3a792a3a2a1d1fcb,0xffd1f1aed1fdd1f1,0x3e1f2e1f1e1f20e1,0x5e1f4e1f7b1fc91f,0x9e1f8e1f7e1f6e1f,0x20ce1fbe1f2ae1f1,0xee1f1013102de1f4,0x4a24a101411afe1f,0x1f1f0f1f124a24a2,0xf1f4f1f3f1f22f1f,0xf1f8f1f7f1f6f1f5,0x3a2a5a353af1f059,0xf1fbf1f4b1f5791a,0x51ef1fdf1ff91fc,0x21f10002f454ff1f,0xf41f141f5a7915ac,0x1671fd61f5a5751f,0xf1f3a2adb1fd81f,0xf5302f79202f102f,0xf702f602f502f402,0xb02fa02f902f802,0xe02fd02f1009c02f,0x112f1010012ff02f,0x512f412f312f212f,0xfdd1feb1fe81f180,0x2f712f612f404102,0x2fb12fa12f912f81,0xf12f18e12fd12fc1,0xf418222f122f022f,0xf622f522f422f322,0x2f822f0fa0f40722,0xff81f1b22fa22f92,0xf010202fed1ffb1,0x2fe22fd22fc22ffa,0xf131fb30f0032ff2,0xf241f232f132fa31,0xfe61f761f951f051,0xf532f432f332f771,0xf191f091fd71f632,0xf2d1f1c1f0c1faa1,0xf112f302f1f1ffd1,0x32f29c22f322f612,0x32fa32f932f832f7,0x32fe32fd32fc32fb,0x42f242f142f042ff,0x42f642f542f442f3,0xf99a42f942f842f7,0x93b42f065b31f231,0xa51f5699441f6359,0x56a871ff61f99599,0x1f6e42fd42fc42f1,0xf0e1f5ba1f491f4b,0xf422f712f212f2f1,0xa5397a6f32f6ad22,0x252f454152f05498,0x7a6552f452f352f0,0x52f5752f652f68a5,0x7a9292a92a9952f8,0x2f32073709a52f02,0x1f292a92a9c52fb5,0xf3c1f2c1f591f7e7,0x1f71d52f402f23d1,0xf312ff52fe52f1c9,0x42f29e22f522f812,0x52f352f162f062f0,0xfaa49aa79a2552f4,0x62f9a392562f7462,0xf0962f862f762f26,0x62fc62fb62f47a62,0x62f160236320607d,0x91072f7b1f6f62fe,0x72f06299a26a7a63,0x92b92b90272f4641,0xf6392b92b92b9263,0xf4c1fca1f791f691,0x912f412f502f24d1,0xa6142f39f22f622f,0x572f472f372f9a27,0x2f2872f772f672f6,0xf15c9353a72f0597,0xd72ff91f5c72fb72,0x29aa7f72fe72f491,0x2f454082f056a8a5,0x495c31f331fc9018,0x95c9b51f5151f7c9,0x7f71f49971f071fc,0x12f3f1f1e1f55c1f,0xf49032f722fa12f5,0x72f372faa78a5242,0x2f5382f282f572f4,0x682f0390f0582f48,0xf5d1fda1f891f601,0x390f0602f4f1f6e1,0x6882f782f040342f,0x82f982f0282f462f,0x6d1f6c1f7081f48a,0xf414702f5f1f7e1f,0x52f29c82f442fb82,0x82f80982f4672f76,0x92f8041f82fe82fd,0xfea1f991f64192f0,0x4802f6f1f8e1f7d1,0x2f8382f562f6542f,0x2f009492f0392f29,0xf040692fba0ba159,0x1f7181fba892f792,0x2f7f1f9e1f8d1f7c,0x2f7752f642fba090,0xf009992f292f077,0x1ffa1f2a1f281f08,0x1fae1f501a92f08c,0xb92f0742f080f08f,0x2f0872f662f5c92f,0x1f381f48d92f0439,0xf29d1f9c1f0b1f3a,0x2f842fe92f414a02,0xa2ff92f4482f285,0x2a2f411a2f80d92f,0xf4a1f481f4803a2f,0x9f1fbe1f5ac1f1b1,0xf8972f762f5942f4,0x80f15a2f04a2fa82,0xe80f047a2f6a2f0e,0xbc1f2b1f5a1f581f,0x2fe80f0b02f2ad1f,0x4a2f0582f2952fa4]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 33 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[68,186,298,299,75,300,301,302,303]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [34889782]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := stepQ (nl := 33) (nx := stop_x_10) (decH stop_P_11 38 [0x1f031f8765014320,0xf431f331f231f113,0xf831f731f631f531,0xfc31fb31fa31f931,0xf041ff31fe31fd31,0xf441f341f241f141,0xf841f741f641f541,172095809]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 18216181103871868979
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.not, [0]⟩, ⟨.or, [7,5]⟩, ⟨.or, [1,3]⟩, ⟨.and, [1,4]⟩, ⟨.or, [6,4]⟩, ⟨.and, [8,11]⟩, ⟨.and, [2,3]⟩, ⟨.or, [10,13]⟩, ⟨.and, [14,12]⟩, ⟨.and, [4,5]⟩, ⟨.or, [9,16]⟩, ⟨.not, [17]⟩, ⟨.or, [15,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127910__k14

theorem PEqualNP.Outside.V_meta_127910__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127910__k14.upper, PEqualNP.Outside.V_meta_127910__k14.lower⟩
