import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127865__k14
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xff00ff00ff00ff00
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xcccccccccccccccc
def w4:=0xffff0000ffff0000
def w5:=0xfcfcfcfcfcfcfcfc
def w6:=0xffffffff00000000
def w7:=0xfcfc0000fcfc0000
def w8:=0xaa00aa00aa00aa00
def w9:=0xfafafafafafafafa
def w10:=0xff000000ff000000
def w11:=0xff00ff000000ff00
def w12:=0xff00ff0000000000
def w13:=0xfc00fc00fc00fc00
def w14:=0xffff0000
def w15:=0xff0000ffff0000
def w16:=0x5555000055550000
def w17:=0xf0f00000f0f0000
def w18:=0x5500550055005500
def w19:=0x3030303030303030
def w20:=0xaa00aa00aa00aa
def w21:=0xf000f000f000f000
def w22:=0xaa00ff00aa00ff00
def w23:=0xaaaa0000aaaa0000
def w24:=0xc0c0c0c0c0c0c0c0
def w25:=0xc0c0c0c0c0c0c0c
def w26:=0xff000000ff0000
def w27:=0xa0a0a0a0a0a0a0a0
def w28:=0xffffffffcccccccc
def w29:=0x300ff000300ff00
def w30:=0xff00ff00
def w31:=0xffff000000000000
def w32:=0x5454545454545454
def w33:=0x3333000033330000
def w34:=0xf0f00000f0f00000
def w35:=0xf000f000f000f0
def w36:=0xa8a8a8a8a8a8a8a8
def w37:=0x55ff000055ff0000
def w38:=0x8888888888888888
def w39:=0xffaaffaaffaaffaa
def w40:=0xff000000ff00
def w41:=0x3300330033003300
def w42:=0xffcc0000cccc0000
def w43:=0xa0a0a0a0a0a0a0a
def w44:=0xfaf0faf0faf0faf0
def w45:=0xffccffcccccccccc
def w46:=0xa8a80000a8a80000
def w47:=0xfc000000fc000000
def w48:=0xff55ff00ff55ff00
def w49:=0x2222222222222222
def w50:=0xaa88aa888888aa88
def w51:=0xffffffffffff0000
def w52:=0xeeeeeeeeeeeeeeee
def w53:=0xffff0000cccc0000
def w54:=0xf000f000f000f00
def w55:=0xa0f0a0f0a0f0a0f0
def w56:=0xff550000ff550000
def w57:=0xfc00fc00fc00fc
def w58:=0xffffffff33330000
def w59:=0x2aa02aa02aa02aa
def w60:=0x5050505050505050
def w61:=0xa8a8fcfca8a8fcfc
def w62:=0xaa88aaaa8888aaaa
def w63:=0xaaff0000aaff0000
def w64:=0xafafaaaaafafaaaa
def w65:=0xcc00cc00cc00cc00
def w66:=0xfafa0000fafa0000
def w67:=0xffccffccccccffcc
def w68:=0xfffcff00fffcff00
def w69:=0xfc54fc54fc54fc54
def w70:=0xffaa0000ffaa0000
def w71:=0x2a2a2a2a2a2a2a2a
def w72:=0x5454000054540000
def w73:=0x54fc54fc54fc54fc
def w74:=0x5757000057570000
def w75:=0x33330000
def w76:=0xff000000
def w77:=0xffff00000000
def w78:=0xf00ff000f00ff00
def w79:=0x5f005f005f005f00
def w80:=0xaa88000088880000
def w81:=0xaaaaaaaa8888aaaa
def w82:=0xaaffaaaaaaffaaaa
def w83:=0xab00ff00ab00ff00
def w84:=0xccccccccffffcccc
def w85:=0xfaf0fff0faf0fff0
def w86:=0xff00000000000000
def w87:=0x33000033330000
def w88:=0xfc000000fc0000
def w89:=0x5700570057005700
def w90:=0xaa00aaaaaa00aaaa
def w91:=0xee00ee00ee00ee00
def w92:=0xfc00fcfcfc00fcfc
def w93:=0xfca8fca8fca8fca8
def w94:=0xfeaafeaafeaafeaa
def w95:=0xff00ff00cc00cc00
def w96:=0xff00ff00ffffff00
def w97:=0xffffcccc
def w98:=0x3ff000003ff0000
def w99:=0xccc0ccc0ccc0ccc
def w100:=0x5500000055000000
def w101:=0x5500ff005500ff00
def w102:=0xaaa0aaa0aaa0aaa0
def w103:=0xab00ab00ab00ab00
def w104:=0xcccc0000ffff0000
def w105:=0xf0000000f0000000
def w106:=0xf3f0f3f0f3f0f3f0
def w107:=0xfa00fa00fa00fa00
def w108:=0xffffffff0000ff00
def w109:=0xfcfc0000fcfc
def w110:=0x3333333300000000
def w111:=0xaa000000aa000000
def w112:=0xcc00ff00cc00ff00
def w113:=0xf2f2f2f2f2f2f2f2
def w114:=0xfc540000fc540000
def w115:=0xff00ff00ff000000
def w116:=0xfff0ff00fff0ff00
def w117:=0xffffff00ffff0000
def w118:=0xf0f0f000f0f0f0
def w119:=0xffffff00000000
def w120:=0x3300ff000000ff00
def w121:=0x44cc44cc44cc44cc
def w122:=0x54fc000054fc0000
def w123:=0xa800a800a800a800
def w124:=0xa800fc00a800fc00
def w125:=0xaa88aa8888888888
def w126:=0xaaaa0000aaaaaaaa
def w127:=0xf000f0f0f000f0f0
def w128:=0xf5f0f5f0f5f0f5f0
def w129:=0xfaf00000faf00000
def w130:=0xfca80000fca80000
def w131:=0xff0f0000ff0f0000
def w132:=0xff54ff00ff54ff00
def w133:=0xffffffffff000000
def w134:=0xff00ff00ff00
def w135:=0xffffffff0000
def w136:=0xaaaaaa00aaaaaa
def w137:=0xfcfcfc00fcfcfc
def w138:=0x202aaaa0202aaaa
def w139:=0xaaa0aaa0aaa0aaa
def w140:=0x30f030f030f030f0
def w141:=0x50f050f050f050f0
def w142:=0x54fc00fc54fc00fc
def w143:=0x88aa88aa88aa88aa
def w144:=0xa000a000a000a000
def w145:=0xaa000000aaaaaaaa
def w146:=0xc000c000c000c000
def w147:=0xf3f3f0f0f3f3f0f0
def w148:=0xf8f8f8f8f8f8f8f8
def w149:=0xfefeaaaafefeaaaa
def w150:=0xff000000cc000000
def w151:=0xfff0fff0fff0fff0
def w152:=0xaaaa0000aaaa
def w153:=0xaa0000aaaa0000
def w154:=0xaa00aaaaaa00aa
def w155:=0xf0000000f00000
def w156:=0x50f0000050f0000
def w157:=0xe0e0e0e0e0e0e0e
def w158:=0xf0c0f0c0f0c0f0c
def w159:=0xfff00000fff0000
def w160:=0x22aa22aa22aa22aa
def w161:=0x3f003f003f003f00
def w162:=0x555f0000555f0000
def w163:=0x5700ff005700ff00
def w164:=0x5f5f00005f5f0000
def w165:=0xa0a0f0f0a0a0f0f0
def w166:=0xa8fca8fca8fca8fc
def w167:=0xaa00aaaa0000aaaa
def w168:=0xaa02aa02aa02aa02
def w169:=0xaa88aa88aa88aa88
def w170:=0xccff0000ccff0000
def w171:=0xeecceecceecceecc
def w172:=0xfaf8fa00faf8fa00
def w173:=0xfcfc0000fcfcfcfc
def w174:=0xfd005500fd005500
def w175:=0xfd55fc00fd55fc00
def w176:=0xff00ff0000003300
def w177:=0xff00ff00cc00ff00
def w178:=0xffccffccffccffcc
def w179:=0xffffccccffffcccc
def w180:=0xaaaaaaaa
def w181:=0x22aaaa2222aaaa
def w182:=0xaa00aaaaaaaaaa
def w183:=0x4444444444444444
def w184:=0x4c4c4c4c4c4c4c4c
def w185:=0x5400540054005400
def w186:=0x5577000055770000
def w187:=0x7070707070707070
def w188:=0x7700770077007700
def w189:=0x8080808080808080
def w190:=0x8800880088008800
def w191:=0xa0aaa0aaa0aaa0aa
def w192:=0xa0f0a0a0a0f0a0a0
def w193:=0xa8fc0000a8fc0000
def w194:=0xaaa8aa00aaa8aa00
def w195:=0xaaaaaaaa0000aaaa
def w196:=0xaf00af00af00af00
def w197:=0xc0ccc0ccc0ccc0cc
def w198:=0xc0f0c0f0c0f0c0f0
def w199:=0xccccffff00000000
def w200:=0xcf00cf00cf00cf00
def w201:=0xd0d0d0d0d0d0d0d0
def w202:=0xdd00dd00dd00dd00
def w203:=0xeaeaeaeaeaeaeaea
def w204:=0xf000ff00f000ff00
def w205:=0xf0ff0000f0ff0000
def w206:=0xf8f80000f8f80000
def w207:=0xf8fa00faf8fa00fa
def w208:=0xfa50fa50fa50fa50
def w209:=0xfe00aa00fe00aa00
def w210:=0xff000000ff00ff00
def w211:=0xffa8ffa8ffa8ffa8
def w212:=0xffff000000ff0000
def w213:=0xffff00ff00000000
def w214:=0xccccffcc
def w215:=0xff00cc00
def w216:=0xfa00fa00fa00fa
def w217:=0xff000033ff0000
def w218:=0x357000003570000
def w219:=0x505000005050000
def w220:=0x5af00aa05af00aa
def w221:=0xa000a000a000a00
def w222:=0xf0000000f000000
def w223:=0xf0a0f0a0f0a0f0a
def w224:=0x11ff000011ff0000
def w225:=0x2aaa2aaa2aaa2aaa
def w226:=0x3000300030003000
def w227:=0x3300000033000000
def w228:=0x3300330000003300
def w229:=0x5000500050005000
def w230:=0x5454fcfc5454fcfc
def w231:=0x5500ff007700ff00
def w232:=0x5544554455445544
def w233:=0x5550555055505550
def w234:=0x5554550055545500
def w235:=0x5577000077770000
def w236:=0x55aa55aa55aa55aa
def w237:=0x5700030057000300
def w238:=0x5703000057030000
def w239:=0x5f000f005f000f00
def w240:=0x5f0f00005f0f0000
def w241:=0x7755000077550000
def w242:=0x8888aaaa8888aaaa
def w243:=0x88cc88cc88cc88cc
def w244:=0x8a8a8a8a8a8a8a8a
def w245:=0xa0a0aaaaa0a0aaaa
def w246:=0xa0f00000a0f00000
def w247:=0xa0f000f0a0f000f0
def w248:=0xa2a2a2a2a2a2a2a2
def w249:=0xa800fcfca800fcfc
def w250:=0xa888a888a888a888
def w251:=0xaa00aa000000aa00
def w252:=0xaa0aaa0aaa0aaa0a
def w253:=0xaafaaafaaafaaafa
def w254:=0xaf0faa00af0faa00
def w255:=0xafaaafaaafaaafaa
def w256:=0xbbaabbaabbaabbaa
def w257:=0xbbbbaaaabbbbaaaa
def w258:=0xc4c4c4c4c4c4c4c4
def w259:=0xcc000000ff000000
def w260:=0xcc00cc00ff00ff00
def w261:=0xccffccccffffcccc
def w262:=0xcececececececece
def w263:=0xdcdcdcdcdcdcdcdc
def w264:=0xdddd0000dddd0000
def w265:=0xee000000ee000000
def w266:=0xeecc0000eecc0000
def w267:=0xeeccffcceeccffcc
def w268:=0xeeee0000eeee0000
def w269:=0xf0a0f0a0f0a0f0a0
def w270:=0xf0faf0faf0faf0fa
def w271:=0xf500f500f500f500
def w272:=0xf5f05500f5f05500
def w273:=0xf5f0f0f0f5f0f0f0
def w274:=0xf5f50000f5f50000
def w275:=0xf5f5f0f0f5f5f0f0
def w276:=0xf8f8fcfcf8f8fcfc
def w277:=0xfa00ff00fa00ff00
def w278:=0xfaaafaaafaaafaaa
def w279:=0xfaf0f0f0faf0f0f0
def w280:=0xfafaaaaafafaaaaa
def w281:=0xfafaf0f0fafaf0f0
def w282:=0xfcccfcccfcccfccc
def w283:=0xfcf0fcf0fcf0fcf0
def w284:=0xfd550000fd550000
def w285:=0xff00cc00ff00cc00
def w286:=0xff00ff00ccccff00
def w287:=0xff030000ff030000
def w288:=0xff33ff0033330000
def w289:=0xffcc0000ffcc0000
def w290:=0xfff00000fff00000
def w291:=0xffff00ffcccc00cc
def w292:=0xffffcccc00000000
def w293:=0xffffcccccccccccc
def w294:=0xff00
def w295:=0x33003300
def w296:=0xcc00ff00
def w297:=0xff000000cc00
def w298:=0xff003300ff00
def w299:=0x33aaaa3333aaaa
def w300:=0x33ff003333ff00
def w301:=0xcc00cc00cc00cc
def w302:=0xee00ee00ee00ee
def w303:=0xff00ccffffcccc
def w304:=0x500050005000500
def w305:=0x5aa05aa05aa05aa
def w306:=0x5ff000005ff0000
def w307:=0x707000007070000
def w308:=0xa000f000a000f00
def w309:=0xa00ff000a00ff00
def w310:=0xa0a00000a0a0000
def w311:=0xa0f0a0a0a0f0a0a
def w312:=0xaff00000aff0000
def w313:=0xc000c000c000c00
def w314:=0xcae0cae0cae0cae
def w315:=0xe0c0e0c0e0c0e0c
def w316:=0xe0c0f0c0e0c0f0c
def w317:=0xf0affaa0f0affaa
def w318:=0xf5f00000f5f0000
def w319:=0xff0ff000ff0ff00
def w320:=0xff0fff00ff0fff0
def w321:=0x1133000011330000
def w322:=0x2200000022222222
def w323:=0x2200330022003300
def w324:=0x2200ff002200ff00
def w325:=0x22220000aaaaaaaa
def w326:=0x22ff000022ff0000
def w327:=0x2a0a2a0a2a0a2a0a
def w328:=0x3333ff330000ff00
def w329:=0x5000f0f05000f0f0
def w330:=0x5050000050500000
def w331:=0x50f000f050f000f0
def w332:=0x54ff000054ff0000
def w333:=0x55fd000055fd0000
def w334:=0x55fd00fc55fd00fc
def w335:=0x56aa56aa56aa56aa
def w336:=0x5700000057000000
def w337:=0x57ff000057ff0000
def w338:=0x5f0000005f000000
def w339:=0x5f0055005f005500
def w340:=0x5f5500005f550000
def w341:=0x7700550077005500
def w342:=0x7755330077553300
def w343:=0x8800000088888888
def w344:=0x88aaaaaa88aaaaaa
def w345:=0x8c8c8c8c8c8c8c8c
def w346:=0xa0aaaaaaa0aaaaaa
def w347:=0xa0f0f0f0a0f0f0f0
def w348:=0xa0ff0000a0ff0000
def w349:=0xa0ffa0a0a0ffa0a0
def w350:=0xa800ff00a800ff00
def w351:=0xa8a80000a8a8a8a8
def w352:=0xa8fc00fca8fc00fc
def w353:=0xa8ff0000a8ff0000
def w354:=0xa8ffa8a8a8ffa8a8
def w355:=0xaa0a0000aa0a0000
def w356:=0xaa88ffccaa88ffcc
def w357:=0xaaa0fff0aaa0fff0
def w358:=0xaaaa00aaaaaa22aa
def w359:=0xaaaaaaaa88888888
def w360:=0xaafaaaaaaafaaaaa
def w361:=0xabab0000abab0000
def w362:=0xaeaeaeaeaeaeaeae
def w363:=0xaf00aa00af00aa00
def w364:=0xaf00ff00af00ff00
def w365:=0xafff0000afff0000
def w366:=0xb0b0b0b0b0b0b0b0
def w367:=0xb300b300b300b300
def w368:=0xbabababababababa
def w369:=0xbb00aa00bb00aa00
def w370:=0xc0cc0000c0cc0000
def w371:=0xc444c444c444c444
def w372:=0xc4c0c4c0c4c0c4c0
def w373:=0xcc40cc40cc40cc40
def w374:=0xccccffffcccccccc
def w375:=0xccff0000ffff0000
def w376:=0xd050d050d050d050
def w377:=0xddff0000ddff0000
def w378:=0xe0e0e0e0e0e0e0e0
def w379:=0xee00eeeeee00eeee
def w380:=0xeeaaeeaaeeaaeeaa
def w381:=0xf050f000f050f000
def w382:=0xf0a00000f0a00000
def w383:=0xf0fff0f0f0fff0f0
def w384:=0xf2f0f3f0f2f0f3f0
def w385:=0xf300f300f300f300
def w386:=0xf3f0f0f0f3f0f0f0
def w387:=0xf4f4f4f4f4f4f4f4
def w388:=0xf500ff00f500ff00
def w389:=0xf5ff0000f5ff0000
def w390:=0xf8f8fafaf8f8fafa
def w391:=0xfa000000fa000000
def w392:=0xfa00f000fa00f000
def w393:=0xfa00fafafa00fafa
def w394:=0xfaff0000faff0000
def w395:=0xfbf0fff0fbf0fff0
def w396:=0xfc005400fc005400
def w397:=0xfcfcfc00fcfcfc00
def w398:=0xfe02feaafe02feaa
def w399:=0xff00cccc0000cccc
def w400:=0xff00ff0033000000
def w401:=0xff00ff00ffffffcc
def w402:=0xff50ff00ff50ff00
def w403:=0xff50ff50ff50ff50
def w404:=0xffa0ffa0ffa0ffa0
def w405:=0xffaaaaaaffaaaaaa
def w406:=0xffaaff00ffaaff00
def w407:=0xffcc5544cccc4444
def w408:=0xffccff00ffffff00
def w409:=0xfff0f0f0fff0f0f0
def w410:=0xffff0000ccff0000
def w411:=0xffff0000ffff3300
def w412:=0xffffffffcc00ff00

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w3,w378],[w263,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w49,w3,w2],[w60,w3,w2],[w27,w3,w2],[w3,w52,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1203]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w248,w3],[w0,w258]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w43,w0,w3],[w25,w0,w3],[w27,w0,w3],[w0,w24,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x1302]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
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
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s2_d_2:=[[w38,w52,w2],[w244,w3,w2],[w345,w0,w2],[w27,w3,w9],[w248,w3,w2],[w0,w366,w3],[w0,w24,w5],[w0,w258,w2],[w0,w3,w201],[w0,w3,w113],[w0,w3,w387],[w0,w262,w2],[w0,w263,w2],[w362,w3,w2],[w368,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3:=[[w43,w0,w3,w2],[w25,w0,w3,w2],[w49,w0,w3,w2],[w19,w0,w3,w2],[w183,w0,w3,w2],[w60,w0,w3,w2],[w38,w0,w3,w2],[w27,w0,w3,w2],[w0,w24,w3,w2],[w0,w3,w52,w2],[w0,w3,w2,w9],[w0,w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0x41b6a33b8952b70b,0x210210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0x130b860a75492]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32]
def s3_QM : List Nat := [1,2,4,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w43,w49],[w38,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w43,w0,w3],[w49,w0,w2],[w38,w0,w2],[w27,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x1100]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [786]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w43,w25],[w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w43,w3,w2],[w25,w0,w2],[w0,w2,w5],[w3,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 4 [0x1100]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x1203]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2170205185142300190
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
def s5_PM : List Nat := [2,4,8,16]
def s5_QM : List Nat := [1,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_1:=[[w52,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2:=[[w49,w3,w2],[w183,w0,w2],[w0,w52,w2],[w3,w52,w2],[w52,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 5 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 5) (nx := s5_x_2) (decHints s5_P 5 [0x10432]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7668058320836127338
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64]
def s6_QM : List Nat := [1,4,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1:=[[w0,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2:=[[w25,w0,w3],[w19,w0,w2],[w0,w24],[w0,w24,w3],[w0,w24,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x10243]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1:=[[w3,w113],[w262,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2:=[[w43,w3,w2],[w49,w3,w2],[w3,w52,w2],[w3,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [1]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [786]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2:=[[w0,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 503847896420845310
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s10_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_4:=[[w0,w3,w52,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [2]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
def s10_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 14 [0x1e13e01e13e03242,480]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 7704087667619293930
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s11_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x8e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3380566053639302890
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_4:=[[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [2]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 8 [0x23249e19e0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7694517372380015304
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(2,[(0,1,2)]),(3,[(0,1,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,5,6,4,7,9,14,16,10,17,18,19,8],[15,20,21,22,23,24,25,26,27,36,38,44,52,28,29,39],[40,41,42,45,46,47,48,49,50,53,11,12,13,30,31,32],[33,34,35,37,43,51]]
def s13_d_3:=[[w139,w8,w3,w2],[w314,w0,w3],[w99,w0,w24,w1],[w160,w8,w3,w2],[w71,w38,w24,w1],[w71,w8,w24,w3],[w71,w8,w3,w2],[w121,w38,w8,w2],[w121,w8,w0,w24],[w121,w0,w24,w1],[w184,w0,w24,w1],[w38,w8,w24],[w38,w8,w24,w2],[w38,w8,w24,w1],[w0,w367,w3,w2],[w0,w3,w376,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 10 [0x5140461e544]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 16 = s13_d_3.length := rfl
def s13_d_4:=[[w20,w25,w0,w3],[w20,w0,w24,w3],[w20,w0,w24,w3,w2],[w139,w0,w3,w2,w1],[w25,w8,w0,w3],[w25,w8,w0,w3,w1],[w99,w0,w3,w2,w1],[w160,w0,w3,w2,w1],[w71,w0,w24,w3,w1],[w71,w0,w3,w2,w1],[w140,w0,w3,w2,w1],[w161,w0,w24,w3,w1],[w161,w0,w3,w2,w1],[w121,w8,w0,w3,w2],[w121,w0,w3,w2,w1],[w184,w0,w3,w2,w1],[w141,w8,w0,w3,w2],[w141,w0,w3,w2,w1],[w79,w0,w3,w2,w1],[w187,w0,w3,w2,w1],[w188,w0,w3,w2,w1],[w189,w0,w24,w3,w1],[w189,w0,w3,w2,w1],[w190,w8,w0,w3,w2],[w190,w0,w3,w2,w1],[w38,w8,w3,w2],[w38,w8,w3,w2,w1],[w38,w0,w24,w2,w1],[w38,w0,w24,w1],[w144,w8,w0,w3,w2],[w144,w0,w3,w2,w1],[w27,w0,w24,w3,w1],[w8,w0,w24,w3],[w8,w0,w24,w3,w2],[w8,w0,w24,w3,w1],[w8,w0,w65,w3,w2],[w8,w0,w3,w21,w2],[w0,w146,w24,w3,w1],[w0,w146,w3,w2,w1],[w0,w24,w3,w21,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 16) (nx := s13_x_3) (decHints s13_P 140 [0xe5656840b885b80b,0xb62e490384b8661,0x21b03c2a210b774b,0xb03125216b13b2b1,0x3430ab2c319b08b7,0x7b744003371b6ab0,0x1cb20db3177bbcb7,0x966bbdb62b655221,0xb763b68b7650ab04,0x9b1446cb6b04466b,0x15a49001b100e5db,0x5a1]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 40 = s13_d_4.length := rfl
def s13_d_5:=[[w20,w0,w3,w2],[w25,w0,w3,w1],[w38,w0,w3,w2,w1],[w27,w0,w3,w2,w1],[w8,w0,w3,w2],[w8,w0,w3,w2,w1],[w0,w24,w3,w2,w1],[w0,w24,w3,w1],[w0,w65,w3,w2,w1],[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 40) (nx := s13_x_4) (decHints s13_P 219 [0xd9885ba5e07e3030,0xb3b1e13e21211e21,0xeb0e02e14b90b4b2,0xc001006d33fb5d22,0xeb02117c6c1004c5,0x2004d330c003c11,0x9ddb778d03028c0e,0x9cac045e04c02d44,0x20c2c11fb0372b44,0x330e04005c003d2,0xeb433dc733cc3bbc,0x2aac6228c16c09b0,0x11220e1cb331c0e1,0x17c168b67d252ec5,0xad12165b569cbc1e,0xc07b0fb151e1bb55,0xc133e1ab221c133c,0x6b11c3dcfc201b00,0x232e230d32ec1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 10 = s13_d_5.length := rfl
def s13_d_6:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 10) (nx := s13_x_5) (decHints s13_P 28 [0x9302b3b0201b010a,0xb1318b15b217b6b0,0x2329]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 12465028069888666876
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 2948776850784790764
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,2048,8192]
def s15_QM : List Nat := [1,2,16,256,512,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s15_d_3:=[[w71,w3,w2,w1],[w0,w3,w200,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4:=[[w19,w0,w3,w2,w1],[w0,w24,w3,w2,w1],[w0,w65,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [0x11334051]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 10 [0x5e1614225be0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 621506232009623712
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,128,2048]
def s16_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 8191 3 13 8192 67117057 549755813887 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x7e0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 7992322441884626666
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,0,2)]),(2,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s17_QM : List Nat := [1,4,16,256,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4,16,5,6,7,8,15,9,22,10,11,14],[18,26,17,23,12,13,19,20,21,24,25,27,28,29,30,31]]
def s17_d_3:=[[w60,w0,w373,w2],[w18,w0,w372,w1],[w0,w371,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 3 [0xab34]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 3 = s17_d_3.length := rfl
def s17_d_4:=[[w139,w0,w3,w2,w1],[w229,w0,w3,w2,w1],[w60,w27,w0,w3,w1],[w60,w0,w196,w3,w2],[w60,w0,w3,w21,w1],[w60,w0,w3,w2,w403],[w141,w0,w3,w2,w1],[w18,w55,w0,w3,w1],[w18,w8,w0,w3,w2],[w18,w0,w3,w21,w2],[w18,w0,w3,w128,w1],[w79,w0,w3,w2,w1],[w144,w0,w3,w2,w1],[w55,w0,w3,w2,w1],[w55,w0,w3,w1],[w0,w196,w3,w2],[w0,w196,w3,w2,w1],[w0,w3,w2,w278,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 3) (nx := s17_x_3) (decHints s17_P 31 [0xb340e140349b0152,0xe3b34a340030034,0x30e2b4]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 18 = s17_d_4.length := rfl
def s17_d_5:=[[w60,w0,w3,w2,w1],[w18,w0,w3,w2,w1],[w27,w0,w3,w2,w1],[w8,w0,w3,w2,w1],[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 18) (nx := s17_x_4) (decHints s17_P 108 [0x7b0e1bba05822800,0x105b88080e052c3c,0xc0cdb0e0eba92291,0x18b10e90e11b11b1,0xe0fb116b05622600,0x6b72271140660650,0x110e71b1e11bcb00,0xb8b15b0a4b4c6b3,0x13e0110b00b20b2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 5 = s17_d_5.length := rfl
def s17_d_6:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 5) (nx := s17_x_5) (decHints s17_P 24 [0x22a117b4b0051e2,0x105b22111e20]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 623758066183571624
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,2048]
def s18_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3377751260921868000
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(2,0,2)]),(1,[(2,1,2)]),(1,[(3,2,0),(3,3,1)]),(1,[(3,2,1),(3,3,0)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s19_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,10,11,4,5,6,7,8,9,12,13,14]]
def s19_d_3:=[[w0,w198,w3,w1],[w0,w3,w200,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xa0b]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4:=[[w19,w0,w3,w2,w1],[w41,w0,w3,w2,w1],[w0,w24,w3,w2,w1],[w0,w65,w3,w2,w1],[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 13 [0x1703603941852]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 5 = s19_d_4.length := rfl
def s19_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 5) (nx := s19_x_4) (decHints s19_P 17 [0x5222b4111b8e0300,0x1213b]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 3237011625050123500
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s20_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x5e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 2233256542012841726
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s21_QM : List Nat := [1,256,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x4e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 2938643597002025160
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,1,2)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(2,[(0,0,2)]),(2,[(0,0,1)]),(2,[(2,0,2)]),(1,[(0,0,2)]),(2,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,2048,8192]
def s22_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,5,12,6,7,13,14,16,21,22,28,15],[18,19,20,24,25,8,17,23,26,27,29,30,36,37,45,50],[9,38,39,40,41,46,47,48,51,52,54,10,11,31,32,33],[34,35,42,43,44,49,53,55,56,57,58,59]]
def s22_d_2:=[[w250,w24,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3:=[[w35,w38,w27,w3],[w99,w226,w0,w2],[w99,w41,w0,w2],[w99,w0,w24,w21],[w49,w0,w24,w21],[w327,w3,w2,w1],[w71,w24,w3,w21],[w225,w3,w21,w2],[w225,w3,w2,w1],[w140,w0,w3,w21],[w141,w0,w3,w21],[w187,w0,w3,w21],[w38,w27,w24,w1],[w38,w0,w24,w21],[w250,w3,w21,w2],[w0,w24,w21,w282],[w0,w198,w3,w21],[w0,w3,w201,w21],[w24,w3,w203,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 6 [0x466044]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 19 = s22_d_3.length := rfl
def s22_d_4:=[[w35,w49,w0,w3,w2],[w35,w38,w0,w3,w2],[w35,w27,w0,w3],[w139,w0,w3,w21,w2],[w139,w0,w3,w2,w1],[w99,w0,w3,w21,w2],[w99,w0,w3,w2,w1],[w49,w0,w24,w2,w1],[w49,w0,w3,w21,w2],[w160,w0,w3,w2,w1],[w71,w0,w3,w2,w1],[w71,w24,w3,w2,w1],[w71,w3,w2,w1],[w226,w0,w3,w21,w2],[w19,w38,w0,w2,w1],[w140,w0,w3,w2,w1],[w41,w0,w3,w21,w2],[w161,w0,w3,w2,w1],[w121,w0,w3,w2,w1],[w184,w0,w3,w2,w1],[w141,w0,w3,w2,w1],[w79,w0,w3,w2,w1],[w187,w0,w3,w2,w1],[w188,w0,w3,w2,w1],[w189,w0,w3,w2,w1],[w190,w0,w3,w2,w1],[w38,w27,w3,w2,w1],[w38,w8,w3,w2,w1],[w38,w0,w24,w2,w1],[w38,w0,w3,w21,w2],[w143,w0,w3,w2,w1],[w244,w0,w3,w2,w1],[w144,w0,w3,w21,w2],[w144,w0,w3,w2,w1],[w27,w0,w24,w3,w1],[w8,w0,w65,w3,w2],[w8,w0,w3,w21,w2],[w0,w146,w3,w21,w2],[w0,w146,w3,w2,w1],[w0,w24,w3,w21],[w0,w24,w3,w21,w1],[w0,w198,w3,w2,w1],[w0,w65,w3,w21,w2],[w0,w3,w200,w2,w1],[w0,w3,w201,w2,w1],[w0,w3,w202,w2,w1],[w0,w3,w21,w2,w282],[w24,w3,w203,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 19) (nx := s22_x_3) (decHints s22_P 110 [0x15c4107600878765,0xb00b52a04b9015c0,0x1b093b555b20b4f,0x8b052cb22b01a3b0,0xb9b4cb09b8b0ab16,0x6b442b0028b28842,0xb9b45b40c47b21b,0xbb231144beb1100,0x1eb4db2fb51b03b,197]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 48 = s22_d_4.length := rfl
def s22_d_5:=[[w35,w0,w3,w2],[w49,w0,w3,w2,w1],[w19,w0,w3,w2,w1],[w41,w0,w3,w2,w1],[w38,w0,w3,w2,w1],[w27,w0,w3,w2,w1],[w8,w0,w3,w2,w1],[w0,w24,w3,w2,w1],[w0,w65,w3,w2,w1],[w0,w3,w21,w2],[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 48) (nx := s22_x_4) (decHints s22_P 229 [0x35e0a076790107e1,0xe23ed113dd0030e2,0x8d22367b1d336b51,0x2e033dbcd1130300,0x1313bd003117d223,0xc5d001c0e2313b0e,0xc27c26c23226d112,0x331c0099cababdb8,0xe026c4d113c022d,0xc332c11a81e0ac2,0xe10d227c123d003c,0xb200f21c1cc1bc20,0x30e0ac6b8c28bcb2,0xdcec030e0fb114c0,0x4c0e1bc21b22c00,0x7b49c1fc31e13eb0,0xbfdad42e044b49d4,0xb23c012e0dc09bb,0xec35b34c411cc402,0x113e013b11fc0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 11 = s22_d_5.length := rfl
def s22_d_6:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 11) (nx := s22_x_5) (decHints s22_P 26 [0xb2115b200bb2920b,0x101b2b4b117ba006,6]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 2304189318492200954
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s23_QM : List Nat := [1,4,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0xcfe0]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 2013139751509433328
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(2,1,2)]),(1,[(3,0,2)]),(0,[(3,2,1),(3,3,0)]),(1,[(3,0,2),(1,3,1)]),(0,[(2,0,2)]),(1,[(1,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s24_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s24_d_3:=[[w18,w55,w3,w1],[w18,w3,w128,w1],[w55,w0,w3,w1],[w0,w3,w128,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 4 [0x7676]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 4 = s24_d_3.length := rfl
def s24_d_4:=[[w54,w0,w3,w2,w1],[w60,w0,w3,w2,w1],[w18,w0,w3,w2,w1],[w18,w3,w2,w1],[w8,w3,w2,w1],[w0,w3,w21,w2,w1],[w0,w3,w2,w9,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 21 [0x118954145a0b301b,0x2b0e20e122]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 7 = s24_d_4.length := rfl
def s24_d_5:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 7) (nx := s24_x_4) (decHints s24_P 22 [0x123b1915b10e0300,0x8224b36e00ba]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 480766596137879212
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)]),(5,[]),(0,[(2,0,1)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(1,[(0,0,2)]),(3,[(1,1,2)]),(1,[(2,0,2)]),(3,[(2,1,2)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(1,[(0,0,2),(0,0,1)]),(3,[(1,1,2),(1,0,2)]),(1,[(2,0,2),(2,0,1)]),(3,[(2,0,2),(2,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,128,512,1024]
def s25_QM : List Nat := [1,2,16,64,256,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 22 22 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,22,23,24,25],[26,12,13,27,28,14,15,16,17,18,19,29,30,31,35,36],[37,20,21,32,33,34,38,39,40,41]]
def s25_d_3:=[[w20,w43,w25],[w36,w8,w3,w2],[w36,w8,w2,w5],[w8,w0,w44,w5],[w0,w44,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 6 [0xfb5fbeb5eb]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 5 = s25_d_3.length := rfl
def s25_d_4:=[[w20,w43,w3,w2],[w20,w25,w0,w2],[w20,w0,w3,w2,w5],[w20,w0,w2,w5],[w43,w25,w0,w1],[w25,w8,w0,w2],[w25,w8,w0,w2,w1],[w143,w0,w3,w2,w1],[w191,w0,w3,w2,w1],[w36,w0,w3,w2,w1],[w36,w0,w2,w5,w1],[w8,w0,w3,w171,w2],[w8,w0,w3,w2,w44],[w8,w0,w3,w2,w5],[w8,w0,w2,w5],[w8,w0,w2,w5,w1],[w0,w3,w2,w113,w1],[w0,w3,w2,w106,w1],[w0,w3,w2,w44,w1],[w0,w2,w13,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 99 [0x7b1b96c99009db69,0x50b6b51b90e756b7,0x722476b7590e590b,0x77b5aa71b7c0e7bb,0x2b1260607b877887,0x4b038cbab3b521ab,0xb1e5884b50ba02b5,0xb314140b525ba753,0x5bc]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 20 = s25_d_4.length := rfl
def s25_d_5:=[[w20,w0,w3,w2],[w43,w0,w3,w2,w1],[w25,w0,w2,w1],[w54,w0,w3,w2,w1],[w49,w0,w3,w2,w1],[w41,w0,w3,w2,w1],[w8,w0,w3,w2],[w8,w0,w3,w2,w1],[w0,w3,w2,w5,w1],[w0,w2,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 20) (nx := s25_x_4) (decHints s25_P 208 [0xb3b901b5e05e3030,0x360014410292b6b4,0xb2bb221bdb3e0263,0x9b25b1e21e123e15,0x1c0061e272b7b78b,0x2230e2360e231441,0xe01633424bc20e01,0x124cc2130c004142,0x69c6030113114361,0x3c81e082e086ac6a,0x6dc214410388ba4c,0x369b5c0331e08002,0x402c251441633663,0x141412122e13b3c0,0x5448c0e252243361,0x1e20e154b0b54c5c,0x40b4ec]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 10 = s25_d_5.length := rfl
def s25_d_6:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 10) (nx := s25_x_5) (decHints s25_P 28 [0x309b0c02b0205b01,0xb13123b12c1c101b,0x4b2328]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 3240389376311045368
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(0,[(2,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,10,11,13],[0,1,2,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,64,128,1024,2048,8192]
def s26_QM : List Nat := [1,2,4,256,512,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,9,8,4,5,13,10,19,11,12,21,6,7],[14,15,16,17,18,20,22,23,24,25]]
def s26_d_3:=[[w25,w140,w0,w1],[w0,w3,w21,w283]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4:=[[w313,w0,w3,w2,w1],[w25,w0,w24,w2,w1],[w25,w0,w65,w2,w1],[w99,w0,w3,w2,w1],[w54,w191,w3,w2,w1],[w54,w0,w3,w21,w2],[w54,w255,w3,w2,w1],[w160,w65,w3,w2,w1],[w71,w24,w3,w2,w1],[w140,w0,w3,w2,w1],[w161,w0,w3,w2,w1],[w0,w146,w3,w2,w1],[w0,w197,w3,w2,w1],[w0,w65,w3,w21,w2],[w0,w3,w2,w385,w1],[w0,w3,w2,w283,w1],[w24,w3,w203,w2,w1],[w65,w3,w380,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 26 [0x1633720735616023,0x2204407235]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 18 = s26_d_4.length := rfl
def s26_d_5:=[[w25,w0,w3,w2,w1],[w54,w0,w3,w2,w1],[w0,w24,w3,w2,w1],[w0,w65,w3,w2,w1],[w0,w3,w21,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 18) (nx := s26_x_4) (decHints s26_P 99 [0x406bb1150e042332,0x5221b0e35b2090e0,0xdb320e181811ab00,0x9b11a0e04327b23,0x3b326b23eb32040,0x90e08b5cba014b1,0xb0a71323212b010,0x81e180e12b0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 5 = s26_d_5.length := rfl
def s26_d_6:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 5) (nx := s26_x_5) (decHints s26_P 24 [0x509311232323002,0x4111b0100b]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9845019008500271264
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,128,2048,32768]
def s27_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 2229315832208432880
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,128,512,1024,2048,4096]
def s28_QM : List Nat := [1,2,4,8,256,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x6e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 776882790012029640
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512,2048]
def s29_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3]]
def s29_d_3:=[[w301,w0,w2,w1],[w43,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4:=[[w0,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 4 [0x2130]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9845056391895624352
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s30_B s14_B s14_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,7,9,11,13,15,21,23,27,31],[0,1,2,3,4,6,8,10,12,14,16,17,18,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,128,512,2048,8192,32768,2097152,8388608,134217728,2147483648]
def s30_QM : List Nat := [1,2,4,8,16,64,256,1024,4096,16384,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 481039618619014908
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s31_B s25_B s25_L (by decide +kernel)
def s31_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,21,23,25,26],[0,1,8,16,17,20,22,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,67108864]
def s31_QM : List Nat := [1,2,256,65536,131072,1048576,4194304,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1afe0]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 2938872020542748808
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,2,1,4],false) := mkSlice (w := 8) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false),(18446462603027742720,7,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,6,[0,2,1,4],false),(6148914691236517205,5,[2,1,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(18374686483949813760,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(5,[]),(3,[]),(7,[]),(6,[]),(8,[]),(0,[]),(1,[]),(9,[]),(10,[]),(0,[(0,1,2)]),(1,[(0,0,1)]),(11,[]),(1,[(0,1,3)]),(1,[(0,0,1),(3,4,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,7,11,12,13,14,15,19,22,23,27,29],[0,1,2,4,5,6,8,9,10,16,17,18,20,21,24,25,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,128,2048,4096,8192,16384,32768,524288,4194304,8388608,134217728,536870912]
def s32_QM : List Nat := [1,2,4,16,32,64,256,512,1024,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,268435456,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 16 16 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,2,4,3,6,5,9,8,7,10,11,12,14,15,16],[13,17,18,19,20]]
def s32_d_6:=[[w18,w38,w3,w2,w1,w4],[w188,w0,w3,w2,w1,w4],[w243,w0,w3,w2,w1,w4],[w243,w0,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 102 [0x420a2003220e1202,0x6210011e36a76330,0x3b883b001e322711,0x122173b1e370e600,0xe2a88a0110533522,0x1e56a6a676765651,0x9e21ea77661e51e2,0x1e79e5]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 4 = s32_d_6.length := rfl
def s32_d_7:=[[w183,w0,w3,w2,w1,w4],[w18,w0,w3,w2,w1,w4],[w38,w0,w3,w2,w1,w4],[w8,w0,w3,w2,w1,w4],[w0,w65,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 4) (nx := s32_x_6) (decHints s32_P 273 [0xe260e230e2101e1,0x10160e260e260e24,0x602202602202602e,0x3553553559e12202,0xb2212114e21e7355,0xe20e050e230e28b7,0x2022024b0a0e280,0x6335202040022002,0x53551e4546a6a1e4,0xe030e0101e11e435,0x80e06b0e040e030,0x4b2e033e03e11b0e,0x11b1175e1311b2e0,0x1013e07a71b9e31e,0xe020030e030e060,0x5e043e062e070e08,0xe31e4341e61e41e3,0x61e1270627061e43,0xe0b14176761e4767,0x2b2b0e10b0b30b30,0xe145e12b2b85b85b,0x1e43e0b1e40b43]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 5 = s32_d_7.length := rfl
def s32_d_8:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 5) (nx := s32_x_7) (decHints s32_P 34 [0x86b448b1e94b117b,0x918181419b19191e,0x48485e9449]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 7694658075508665024
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,7,[3,1,2,4],false) := mkSlice (w := 1) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (14757395258967641292,7,[2,0,3,4],false) := mkSlice (w := 2) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (17361376567555522560,4,[1,0,3],false) := mkSlice (w := 20) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s33_B s6_B s6_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,7,[3,1,2,4],false),(14757395258967641292,7,[2,0,3,4],false),(18446462603027742720,7,[0,1,2,3],false),(17361641481138401520,5,[1,0,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(11574427654092267680,4,[1,3,4],false),(14699973487531969536,4,[0,2,4],false),(17294086455919964160,4,[0,1,4],false),(17361376567555522560,4,[1,0,3],false),(18374686483949813760,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[]),(1,[]),(8,[]),(9,[]),(2,[]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(5,[(0,0,2)]),(6,[(0,0,2)]),(0,[(2,2,0),(3,4,3)]),(1,[(3,0,2),(3,4,3)]),(2,[(0,2,3)]),(5,[(0,1,2)]),(6,[(0,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,7,9,11,13,14,15,19,22,23,25,27,29,30],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824]
def s33_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 21 21 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2,3,4,7,5,8,6,9,10,11,12,13,14,15],[16,17,21,22,23,24,18,19,20]]
def s33_d_5:=[[w355,w252,w3,w2,w1],[w0,w370,w197,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 23 [0xb4b775b75b4b4b77,0x56b56b551e3bcb74,0xdb0e]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 2 = s33_d_5.length := rfl
def s33_d_6:=[[w252,w3,w2,w1,w4],[w0,w197,w2,w1,w4],[w0,w3,w2,w205,w1],[w0,w3,w2,w1,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 2) (nx := s33_x_5) (decHints s33_P 104 [0x7b71e11b142241e3,0x13e31e13322331e7,0x1e01e21e1242422e,0x8b543341e02b09e2,0xe234342e031e01e5,0x6b51e06b09e21e01,0x41e31e45e01e41e5,0xe31e75b71e15b11e,0x1e11e41e13e31e13]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 4 = s33_d_6.length := rfl
def s33_d_7:=[[w35,w0,w3,w2,w1,w4],[w54,w0,w3,w2,w1,w4],[w0,w3,w21,w2,w1,w4],[w0,w3,w2,w1,w151,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 4) (nx := s33_x_6) (decHints s33_P 242 [0x30e17b1b1e1621e1,0x1951e10e041130e1,0x1b120022323ab71e,0x33003327521b71e1,0x40411e0113e31e1,0x831e020e020e01e1,0x951e042e08b2b1e0,0x11221e01e29b51e0,0x2b531131e02b05e2,0xa14141e013e03553,0x42000e24422a4232,0x330b42a52aa2411a,0xb311334000b43344,0xb40e00e130b530b0,0x4000e1004450e4b,0xe1211e01e2141404,0xe11e0304e22e0201,0x19e01004e32e0301,0x50e0501e10]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 4 = s33_d_7.length := rfl
def s33_d_8:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 4) (nx := s33_x_7) (decHints s33_P 10 [0x8b7bab9bde802fe6,0x5e9]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 481038536287256064
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,7,[1,3,0,4],false) := mkSlice (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s34_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (71777214294589695,4,[4,0,1,2],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (868082074056920076,4,[3,4,0],false) := mkSlice (w := 2) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (1085086035472220160,4,[1,0,3],false) := mkSlice (w := 16) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (4919131752989213764,3,[3,4,2],false) := mkSlice (w := 2) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_18 : SliceProp true s34_R s34_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_19 : SliceProp true s34_R s34_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_20 : SliceProp true s34_R s34_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_21 : SliceProp true s34_R s34_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s34_B s9_B s9_L (by decide +kernel)
def s34_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(1085102592571150095,7,[1,3,0,4],false),(18446462603027742720,7,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(6148914691236517205,5,[1,3,2,4],false),(3472328296227680304,4,[0,3,4],false),(71777214294589695,4,[4,0,1,2],false),(2459565876494606882,4,[3,2,4],false),(723401728380766730,4,[3,1,4],false),(868082074056920076,4,[3,4,0],false),(13889313184910721216,4,[0,3,4],false),(1080880403494997760,4,[0,1,4],false),(12297641735351828480,4,[1,2,3],false),(3689292520605548544,4,[0,2,3],false),(1085086035472220160,4,[1,0,3],false),(18374686483949813760,4,[0,1,2],false),(4919131752989213764,3,[3,4,2],false),(6124988953138320640,3,[1,2,4],false),(3674993371882992384,3,[0,2,4],false),(14757170082422194176,3,[3,2,0],true),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_21
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(3,[]),(5,[]),(9,[]),(12,[]),(17,[]),(4,[]),(13,[]),(1,[]),(7,[]),(0,[]),(2,[]),(10,[]),(20,[]),(16,[]),(13,[(1,0,1)]),(8,[(0,1,2)]),(15,[]),(14,[]),(11,[]),(12,[(0,1,2)]),(21,[]),(9,[(0,1,2)]),(2,[(1,1,2)]),(3,[(0,2,3)]),(3,[(3,0,3)]),(6,[(3,0,2)]),(3,[(3,0,2)]),(2,[(0,0,3)]),(5,[(2,0,2)]),(3,[(3,2,3)]),(1,[(0,1,2)]),(18,[]),(0,[(0,0,1)]),(16,[(1,1,2)]),(2,[(1,1,2),(0,0,3)]),(1,[(0,2,3)]),(3,[(1,0,2)]),(0,[(0,1,3)]),(3,[(3,0,3),(3,4,2)]),(6,[(0,0,2)]),(6,[(1,0,1)]),(13,[(2,0,1)]),(1,[(0,1,3)]),(6,[(2,0,1)]),(0,[(0,0,3)]),(2,[(1,1,2),(0,4,3)]),(1,[(0,2,1),(3,4,3)]),(2,[(2,0,2)]),(3,[(0,0,3)]),(2,[(3,2,3)]),(0,[(0,0,1),(3,4,3)]),(11,[(3,0,2)]),(0,[(0,2,3)]),(2,[(2,0,1)]),(0,[(2,0,1)]),(0,[(3,1,3)]),(9,[(2,1,2)]),(2,[(2,1,2),(0,0,3)]),(12,[(0,0,2)]),(6,[(0,0,1)]),(15,[(0,1,2)]),(11,[(0,0,2)]),(12,[(2,1,2)]),(2,[(1,1,2),(0,0,4)]),(2,[(2,0,3),(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,3)]),(10,[(0,0,2)]),(9,[(0,0,2)]),(2,[(0,0,3),(1,4,2),(1,1,2)]),(8,[(3,0,2)]),(16,[(2,1,2)]),(0,[(0,2,3),(0,4,1)]),(1,[(0,0,3),(0,1,2)]),(2,[(0,0,3),(1,4,2)]),(19,[]),(4,[(1,0,1)]),(0,[(0,2,3),(0,0,1)]),(1,[(0,0,3)]),(0,[(0,2,3),(0,0,4)]),(1,[(2,1,2)]),(16,[(1,1,2),(1,0,2)]),(6,[(0,1,2)]),(6,[(3,1,2)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,2,3),(3,4,1)]),(1,[(0,0,3),(0,0,1)]),(2,[(0,0,3),(1,4,1)]),(6,[(3,0,1)]),(0,[(0,1,3),(0,2,3)]),(0,[(2,0,1),(3,4,3)]),(1,[(0,0,3),(0,4,1)]),(15,[(2,1,2)]),(16,[(2,0,2)]),(0,[(0,0,1),(0,4,3)]),(0,[(0,0,1),(3,4,2)]),(0,[(0,2,3),(0,0,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(3,1,3),(0,2,3)]),(0,[(3,1,3),(3,4,0)]),(1,[(0,1,3),(2,2,4)]),(1,[(0,2,3),(0,1,2)]),(1,[(0,0,3),(0,0,1),(0,1,2)]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(3,0,1)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(2,[(2,0,3)]),(10,[(0,1,2)]),(10,[(2,0,2)]),(10,[(2,1,2)]),(11,[(2,0,1)]),(16,[(1,0,2)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,2,3),(0,1,2)]),(0,[(0,2,3),(2,4,1)]),(1,[(0,0,1),(0,1,2)]),(1,[(0,0,3),(0,2,4)]),(1,[(0,0,3),(3,4,1)]),(1,[(0,2,0),(3,4,1)]),(1,[(0,2,1),(0,4,3)]),(1,[(2,0,3),(0,1,2)]),(2,[(3,1,3),(1,4,2)]),(1,[(0,2,1),(0,0,3),(3,5,1)]),(1,[(2,0,3)]),(5,[(2,1,3)]),(6,[(1,1,2)]),(11,[(1,0,1)]),(11,[(2,1,2)]),(14,[(2,0,2)]),(15,[(3,1,2)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,1,3),(0,0,1)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,2,1),(3,4,3)]),(0,[(0,2,3),(1,4,1)]),(1,[(0,0,1),(3,4,3)]),(1,[(0,1,3),(0,0,3)]),(1,[(0,2,1),(3,4,0)]),(2,[(2,0,1),(1,4,2)]),(2,[(2,0,2),(2,1,2)]),(2,[(2,0,3),(2,0,2)]),(1,[(0,2,1),(3,4,0),(0,0,3)]),(2,[(0,0,3),(1,1,2),(0,0,5)]),(6,[(2,1,2)]),(14,[(0,0,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,3),(3,0,1)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(3,4,2)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,3),(2,1,2)]),(1,[(0,1,2),(0,0,2)]),(1,[(0,1,3),(2,0,4)]),(1,[(0,2,1),(0,4,0)]),(1,[(0,2,3),(3,4,1)]),(2,[(2,0,3),(2,1,2)]),(2,[(3,1,3),(3,4,0)]),(3,[(3,0,3),(1,4,2)]),(6,[(3,0,2),(1,3,1)]),(16,[(2,0,2),(2,1,2)]),(0,[(0,0,1),(3,4,2),(0,2,3)]),(0,[(0,0,3),(3,4,2),(0,2,3)]),(0,[(0,1,2),(0,0,1),(0,0,2)]),(0,[(0,2,3),(0,1,2),(0,0,1)]),(0,[(0,2,3),(0,1,3),(2,2,5)]),(0,[(0,2,3),(2,0,4),(3,5,1)]),(0,[(0,2,3),(3,1,3),(3,5,2)]),(0,[(2,0,1),(0,2,3),(0,1,2)]),(0,[(2,0,1),(3,4,2),(0,2,3)]),(1,[(0,0,1),(0,0,3),(3,5,1)]),(1,[(0,0,3),(0,1,3),(2,0,5)]),(1,[(0,2,0),(3,4,1),(3,5,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[9,10,11,12,14,18,19,21,23,25,26],[1,2,5,6,8,16,17,22,24,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [512,1024,2048,4096,16384,262144,524288,2097152,8388608,33554432,67108864]
def s34_QM : List Nat := [2,4,32,64,256,65536,131072,4194304,16777216,134217728,268435456,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 179 179 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[1,0,4,5,6,3,8,2,16,14,10,15,13,7,21,18],[9,22,17,20,12,24,11,23,25,19,29,35,30,36,32,26],[31,34,28,37,40,43,27,47,33,39,44,48,38,41,52,49],[50,51,53,65,46,45,184,55,57,62,185,54,56,59,60,61],[182,186,63,66,67,209,75,183,189,251,259,267,70,71,76,179],[180,181,187,188,190,198,199,201,204,230,239,241,252,73,200,202],[203,212,213,220,221,222,243,261,264,271,274,68,74,78,191,192],[193,194,195,196,197,205,210,211,214,215,216,219,223,225,236,238],[245,246,247,255,262,263,268,269,275,207,208,217,224,232,233,234],[237,240,249,253,254,256,257,260,265,272,273,291,42,82,83,218],[226,227,228,231,250,266,270,276,284,285,286,304,306,307,308,320],[321,331,359,412,438,72,80,86,87,92,206,229,242,244,248,258],[277,278,281,282,283,287,288,289,305,314,315,316,318,319,327,328],[329,332,333,335,336,344,356,357,358,394,445,448,81,91,93,102],[119,122,235,279,280,290,296,298,303,309,310,313,317,322,330,334],[337,338,339,343,345,346,347,349,353,363,381,382,383,384,387,390],[395,405,406,407,408,409,410,423,424,426,436]]
def s34_d_3:=[[w29,w3,w208,w7],[w29,w208,w7,w5],[w29,w208,w5,w4],[w29,w9,w69,w7],[w32,w172,w7,w1],[w8,w64,w13,w7],[w0,w207,w13,w7],[w0,w172,w13,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 8 = s34_d_3.length := rfl
def s34_d_4:=[[w20,w29,w3,w9,w7],[w20,w29,w9,w7,w5],[w20,w29,w9,w5,w4],[w20,w17,w0,w13,w7],[w88,w32,w9,w7,w1],[w57,w8,w64,w5,w4],[w137,w0,w9,w7,w1],[w59,w22,w2,w5,w4],[w59,w66,w5,w1,w4],[w59,w9,w13,w7,w1],[w29,w32,w8,w2,w7],[w29,w32,w9,w7,w1],[w29,w122,w0,w3,w2],[w29,w122,w0,w2,w5],[w29,w73,w0,w2,w7],[w29,w73,w0,w2,w4],[w29,w37,w0,w2,w5],[w29,w0,w103,w2,w7],[w29,w0,w2,w69,w7],[w29,w0,w9,w13,w7],[w98,w0,w66,w5,w1],[w220,w8,w5,w1,w4],[w17,w32,w8,w7,w1],[w17,w73,w0,w7,w1],[w17,w61,w0,w7,w1],[w17,w8,w0,w13,w7],[w17,w0,w103,w7,w1],[w17,w0,w83,w7,w5],[w17,w0,w92,w7,w1],[w17,w0,w69,w7,w1],[w17,w0,w130,w5,w1],[w17,w0,w93,w7,w1],[w17,w0,w7,w5,w132],[w72,w8,w2,w13,w7],[w72,w9,w13,w7,w1],[w32,w8,w2,w7,w68],[w32,w2,w7,w174,w1],[w32,w9,w47,w7,w1],[w32,w9,w7,w1,w68],[w142,w0,w85,w5,w4],[w73,w0,w2,w7,w68],[w16,w8,w2,w13,w7],[w16,w9,w13,w7,w1],[w37,w0,w129,w5,w1],[w335,w2,w5,w1,w4],[w237,w0,w2,w7,w1],[w163,w0,w2,w13,w7],[w74,w0,w206,w5,w1],[w123,w2,w7,w94,w1],[w124,w22,w0,w2,w7],[w124,w0,w83,w2,w7],[w124,w0,w2,w7,w1],[w124,w0,w85,w5,w4],[w249,w0,w2,w7,w1],[w46,w9,w13,w7,w1],[w61,w8,w2,w7,w1],[w61,w0,w206,w5,w1],[w61,w0,w276,w7,w1],[w61,w9,w7,w1],[w8,w64,w13,w5,w4],[w8,w64,w7,w5,w1],[w8,w2,w13,w7,w94],[w8,w2,w5,w175,w4],[w22,w102,w85,w5,w4],[w22,w0,w2,w13,w7],[w22,w0,w85,w7,w5],[w168,w64,w5,w1,w4],[w194,w2,w13,w7],[w23,w9,w13,w7,w1],[w0,w103,w2,w7,w68],[w0,w83,w2,w13,w7],[w0,w83,w395,w7,w5],[w0,w64,w13,w7,w1],[w0,w3,w172,w7,w1],[w0,w2,w396,w7,w1],[w0,w2,w13,w7,w209],[w0,w2,w7,w398,w1],[w0,w207,w7,w5,w1],[w0,w207,w5,w1,w4],[w0,w172,w7,w5,w1],[w0,w66,w13,w7,w1],[w0,w66,w92,w5,w1],[w0,w9,w13,w7,w68],[w0,w9,w92,w7,w1],[w3,w9,w114,w7,w1],[w3,w9,w7,w1,w56],[w9,w13,w7,w94,w1],[w9,w114,w7,w5,w1],[w9,w114,w5,w1,w4],[w9,w69,w7,w1],[w9,w69,w7,w1,w4],[w9,w130,w7,w5,w1],[w9,w93,w7,w1],[w9,w7,w5,w1,w56],[w9,w7,w5,w132],[w9,w7,w5,w48],[w9,w5,w284,w1,w4],[w9,w5,w175,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 107 [0xf8861f50f51f41f,0x84b84b1bd94b8fd5,0xf488483b3b93b3b,0x97b87b87b3b93b1c,0x70df2e8bc93b8191,0x5a0dfbd8bd9a0df1,0xfbd7b0e899447b80,0x860fc0ffd811180d,0xb836f83b8860f408,0x836f30e8350f3b03,0x3b1e83b3b0e83b2e,0x3b3b0e8]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 98 = s34_d_4.length := rfl
def s34_d_5_0:=[[w109,w20,w9,w5,w1],[w20,w29,w0,w3,w2,w7],[w20,w29,w0,w3,w2,w4],[w20,w29,w0,w2,w7,w5],[w20,w29,w0,w2,w5,w4],[w20,w17,w0,w3,w13,w4],[w20,w17,w0,w13,w5,w4],[w20,w17,w0,w7,w5,w1],[w20,w0,w2,w13,w7],[w20,w0,w2,w13,w7,w4],[w20,w3,w9,w7,w1],[w20,w3,w9,w7,w1,w4],[w20,w9,w13,w5,w4],[w20,w9,w7,w5,w1],[w20,w9,w7,w5,w1,w4],[w136,w9,w5,w1,w4],[w88,w17,w0,w7,w5,w1],[w88,w32,w0,w2,w7,w1],[w88,w0,w3,w9,w7,w1],[w88,w0,w9,w7,w5,w1],[w57,w17,w8,w0,w5,w4],[w57,w16,w8,w2,w5,w4],[w57,w16,w9,w5,w1,w4],[w57,w22,w0,w2,w5,w4],[w57,w23,w9,w5,w1,w4],[w57,w0,w64,w5,w1,w4],[w57,w0,w66,w5,w1,w4],[w137,w0,w2,w47,w7,w1],[w137,w0,w2,w7,w1],[w137,w0,w9,w5,w1,w4],[w26,w32,w0,w2,w7,w1],[w26,w89,w0,w2,w5,w4],[w26,w36,w9,w5,w1,w4],[w26,w0,w3,w66,w5,w1],[w26,w0,w3,w9,w7,w1],[w26,w0,w66,w5,w1],[w26,w0,w9,w7,w5,w1],[w138,w32,w2,w7,w1],[w138,w0,w2,w13,w7,w1],[w59,w17,w0,w5,w1,w4],[w59,w185,w2,w5,w1,w4],[w59,w18,w2,w5,w1,w4],[w59,w16,w2,w5,w1,w4],[w59,w0,w2,w13,w7,w1],[w59,w9,w13,w5,w1,w4],[w59,w9,w5,w1,w4],[w29,w32,w0,w2,w7,w1],[w29,w8,w0,w3,w2,w7],[w29,w8,w0,w2,w7,w5],[w29,w8,w0,w2,w5,w4],[w29,w0,w3,w9,w7,w1],[w29,w0,w2,w13,w7],[w29,w0,w2,w13,w7,w1],[w29,w0,w9,w7,w5,w1],[w29,w0,w9,w5,w1,w4],[w218,w0,w3,w2,w1,w4],[w218,w0,w2,w5,w1,w4],[w98,w0,w2,w47,w5,w1],[w98,w0,w2,w13,w7,w1],[w98,w0,w2,w5,w10,w1],[w98,w0,w9,w5,w1,w4],[w156,w37,w0,w5,w1,w4],[w156,w8,w0,w5,w1,w4],[w305,w3,w2,w107,w4],[w220,w8,w3,w2,w1,w4],[w307,w74,w0,w5,w1,w4],[w25,w37,w0,w2,w10,w1],[w25,w0,w63,w2,w10,w1],[w25,w0,w273,w10,w1,w4],[w316,w22,w0,w3,w2,w4],[w158,w22,w0,w3,w2,w4],[w17,w72,w0,w7,w5,w1],[w17,w32,w8,w5,w1,w4],[w17,w32,w0,w7,w1],[w17,w73,w0,w3,w1,w4],[w17,w73,w0,w5,w1,w4],[w17,w18,w36,w5,w1,w4],[w17,w18,w0,w7,w5,w1],[w17,w37,w0,w3,w5,w1],[w17,w89,w0,w5,w1,w4],[w17,w123,w0,w5,w1,w4],[w17,w46,w0,w7,w5,w1],[w17,w36,w8,w5,w1,w4],[w17,w166,w0,w5,w1,w4],[w17,w8,w0,w13,w5,w4],[w17,w8,w0,w7,w5,w1],[w17,w168,w0,w5,w1,w4],[w17,w0,w103,w5,w1,w4],[w17,w0,w3,w69,w1,w4],[w17,w0,w3,w93,w1,w4],[w17,w0,w3,w5,w1,w70],[w17,w0,w47,w7,w5,w1],[w17,w0,w13,w7,w1],[w17,w0,w69,w5,w1,w4],[w17,w0,w93,w5,w1,w4],[w17,w0,w7,w5,w1,w39],[w17,w0,w5,w1,w70],[w185,w0,w2,w13,w7,w1],[w72,w8,w3,w2,w7,w1],[w72,w8,w2,w7,w5,w1],[w72,w0,w2,w13,w7,w1],[w72,w9,w7,w5,w1],[w32,w8,w2,w7,w1],[w32,w8,w2,w7,w1,w4],[w32,w0,w2,w47,w7,w1],[w32,w0,w2,w7,w10,w1],[w32,w0,w2,w7,w1,w68],[w32,w9,w7,w1],[w230,w0,w2,w7,w1],[w122,w0,w3,w2,w7,w1],[w122,w0,w3,w2,w1,w4],[w122,w0,w2,w7,w5,w1],[w122,w0,w2,w5,w1,w4],[w142,w22,w0,w3,w2,w4],[w142,w22,w0,w2,w5,w4],[w142,w0,w3,w2,w1,w4],[w142,w0,w2,w5,w1,w4],[w73,w0,w2,w13,w1,w4],[w73,w0,w2,w7,w1],[w73,w0,w2,w7,w1,w4],[w332,w0,w2,w5,w1,w4],[w18,w74,w3,w2,w1,w4],[w18,w74,w2,w5,w1,w4],[w18,w46,w3,w2,w7,w1],[w18,w46,w2,w7,w5,w1],[w18,w46,w2,w5,w1,w4],[w18,w36,w148,w5,w1,w4],[w18,w23,w3,w2,w7,w1],[w18,w23,w2,w7,w5,w1],[w18,w0,w2,w13,w7,w1],[w101,w0,w3,w2,w7,w1],[w101,w0,w2,w7,w5,w1],[w234,w3,w2,w7,w1],[w234,w2,w7,w5,w1],[w16,w8,w3,w2,w7,w1],[w16,w8,w2,w13,w5,w4],[w16,w8,w2,w7,w5,w1],[w16,w8,w44,w5,w1,w4],[w16,w168,w2,w5,w1,w4],[w16,w0,w2,w13,w7,w1],[w16,w44,w5,w1,w4],[w16,w9,w13,w5,w1,w4],[w16,w9,w7,w5,w1],[w162,w22,w102,w3,w2,w4],[w162,w22,w0,w3,w2,w4],[w186,w22,w0,w3,w2,w4],[w333,w0,w2,w5,w1,w4],[w334,w0,w2,w5,w1,w4],[w37,w0,w3,w266,w2,w1],[w37,w0,w3,w2,w129,w1],[w37,w0,w3,w2,w7,w1],[w37,w0,w2,w7,w5,w1],[w37,w0,w2,w5,w10,w1],[w37,w0,w44,w5,w1,w4],[w336,w0,w2,w5,w1,w4],[w237,w0,w2,w5,w1,w4],[w89,w36,w9,w5,w1,w4],[w89,w0,w2,w5,w10,w4],[w89,w0,w148,w5,w1,w4],[w89,w0,w9,w5,w1,w4],[w163,w0,w3,w2,w7,w1],[w163,w0,w2,w7,w5,w1],[w163,w0,w2,w5,w1,w4],[w238,w0,w3,w2,w1,w4],[w238,w0,w2,w5,w1,w4],[w74,w36,w9,w5,w1,w4],[w74,w8,w2,w5,w1,w4],[w74,w0,w148,w5,w1,w4],[w74,w9,w5,w1,w4],[w337,w0,w2,w5,w1,w4],[w241,w0,w3,w2,w48,w4],[w123,w0,w2,w13,w7,w1],[w123,w2,w5,w94,w1,w4],[w124,w22,w0,w2,w5,w4],[w124,w0,w2,w5,w1,w4],[w249,w0,w2,w5,w1,w4],[w350,w0,w2,w5,w1,w4],[w46,w0,w2,w13,w7,w1],[w46,w3,w2,w149,w1],[w46,w3,w9,w7,w1],[w46,w3,w9,w7,w1,w4],[w46,w2,w5,w149,w1],[w46,w9,w7,w5,w1],[w46,w9,w7,w5,w1,w4],[w46,w9,w5,w1,w4],[w36,w0,w206,w5,w1,w4],[w36,w9,w5,w10,w1,w4],[w36,w9,w5,w1,w211,w4],[w61,w8,w3,w2,w1,w4],[w61,w8,w2,w5,w1,w4],[w61,w0,w2,w7,w1],[w61,w0,w2,w7,w1,w4],[w61,w0,w276,w5,w1,w4],[w61,w9,w5,w1,w4],[w193,w0,w3,w2,w7,w1],[w193,w0,w2,w7,w5,w1],[w193,w0,w2,w5,w1,w4],[w352,w0,w2,w5,w1,w4],[w166,w0,w2,w13,w1,w4],[w353,w0,w2,w5,w1,w4],[w354,w0,w2,w5,w1,w4],[w8,w0,w254,w5,w1,w4],[w8,w0,w3,w2,w7,w68],[w8,w0,w2,w13,w7],[w8,w0,w2,w13,w7,w1],[w8,w0,w2,w13,w7,w4],[w8,w0,w2,w7,w5,w68],[w8,w0,w129,w5,w1,w4],[w8,w64,w5,w1,w4],[w8,w2,w13,w5,w94,w4],[w22,w102,w3,w2,w85,w4],[w22,w102,w3,w2,w4],[w22,w0,w3,w170,w2],[w22,w0,w3,w377,w2],[w22,w0,w3,w2,w384,w4],[w22,w0,w3,w2,w106,w4],[w22,w0,w3,w2,w7],[w22,w0,w3,w2,w7,w1],[w22,w0,w3,w85,w5,w4],[w22,w0,w2,w13,w5,w4],[w22,w0,w2,w7,w5],[w22,w0,w2,w7,w5,w1],[w22,w0,w85,w5,w1,w4],[w22,w0,w85,w5,w4],[w194,w3,w2,w7,w1],[w194,w2,w7,w5,w1],[w23,w0,w2,w13,w7,w1],[w23,w3,w9,w7,w1],[w23,w44,w5,w1,w4],[w23,w9,w13,w5,w1,w4],[w23,w9,w7,w5,w1],[w0,w63,w3,w2,w7,w1],[w0,w63,w2,w7,w5,w1],[w0,w63,w2,w5,w10,w1],[w0,w103,w2,w7,w1],[w0,w103,w2,w7,w1,w4],[w0,w83,w3,w2,w7],[w0,w83,w3,w2,w7,w1],[w0,w83,w3,w2,w7,w4],[w0,w83,w2,w7,w5],[w0,w83,w2,w7,w5,w1],[w0,w83,w2,w7,w5,w4],[w0,w64,w13,w5,w1,w4],[w0,w64,w7,w5,w1],[w0,w3,w2,w114,w7,w1],[w0,w3,w2,w114,w1,w4],[w0,w3,w2,w130,w7,w1],[w0,w3,w2,w130,w1,w4],[w0,w3,w2,w7,w174,w1],[w0,w3,w2,w7,w209,w1],[w0,w3,w2,w7,w1,w56],[w0,w3,w2,w7,w1,w70],[w0,w3,w2,w7,w132],[w0,w3,w2,w7,w132,w4],[w0,w3,w2,w7,w48],[w0,w3,w2,w175,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_0 : LevelN true s34_T 5 s34_d_5_0 := levelStep_fast (nl := 98) (nx := s34_x_4) (decHints s34_P 1325 [0x4c70df848840e848,0xf51f893f41f4480e,0xf0cf4f114b50f61,0x3b4491d440e10e45,0x3b183bea0df3b1e4,0xb0f7b4114418350f,0xb447b4848484a4f4,0xe82d2f4b0f141f3,0xe4883316f35afad3,0xb4f1e4a6f4b0fad0,0x443b451f3b488484,0xf3e5f4c4f01f3b0f,0x488330044840e861,0xc0f488490ce4f884,0xf94f84550df1484,0x1330bc33bd670dfc,0x8891830fbd54f033,0xf0c1b0dffd4b91e1,0x84884fd10499ba0d,0x30f1100814841133,0x1840e8460df88c5f,0x145d44460df894f1,0x1b19944e3f49440e,0x214fad14b44cc84f,0x481f4181b160fad0,0xd4f40033ad481f30,0x1b1944944ad71f44,0xdf33f7bd0f91f83f,0x70df53f43f8cbe70,0xe70df73f63f0d0fe,0x194441f490df4148,0xe90b0dfa1f991191,0xf1483b99191b13b0,0x140a1f51f91f18a5,0xb1f04118861f1b5f,0x2001104b21fa2f82,0xdf01156f032f620,0xf52f81b19c09c06a,0xe80e1c1f09f7fc3,0x1f99a3f899111b11,0xb6811e842f4b128c,0x144f118988d11b14,0xf42f12cf1f14bd1f,0x3f14b54f14bd1fc1,0x1e1e0f0ccc00202a,0x99119950fd1f881b,0xf8b3f9a0f0f4f4b1,0xf23221e01b3f9a0,0x3b45f3bbc93b848a,0x3be1f3b11b62f9bc,0x441b1b62f872f75f,0xf5e8f5f3b855fbc8,0xb844940e14e4bc72,0x8c1fcb1d0fd3f7bc,0xf4838f8848f3f848,0x48482e11b84d3f05,0xc0f05ff3f5e14848,0x4480e1414411491f,0x178a0df884494488,0xfcb25f11b0733f7b,0x120746f02201243,0xdf0e489414140e1,0xf9453f04f7a0df29,0x84001263f42f290d,0xe848840016f28848,0x7b8898187183b410,0x3b90e897b997b97b,0xc93b93b0e97b99cb,0x45f3b82f0bc02f3b,0xe3036f82f9bc3b,0xf892fb2f3be1f11b,0xbc40e2332bc23282,0x881b1b92f30c6f1e,0xf2f3b855fbc0e844,0x120120b3bc92f5e8,0xf111ba7b11a2f110,0x2f421223173fcb25,0x4070df315f121fa,0x48170df24f18711,0x1b1b56f8109bc3,0xc81b1128bc884433,0x60f066f14f066f7,0xe1f21076f9c86f2,0x3b83b1b12125f121,0x17b493e4cb35f24f,0x848443b847b41144,0x947b92e484bc147b,0x488443b844842d49,0x43344848bc80435f,0x436f8056f8800448,0xb45f09bc30909393,0xf1180e134f994b8c,0x998cb55fcb815fe1,0xb080e197bcbcb45f,0x34f7af0010e052fc,0x8844330e0170df00,0xbcb8178855f8bc00,0xe47b3b012b0df01c,0xf3b1e4940e144110,0xdf62f0e465f4860d,0x811b182caa0df860,0xf4860df9143bcb3b,0xb04f83d1f860df82,0xa2f21f222ccbd3f3,0x90df880e032f21f0,0xe8f1fbd44f030e06,0xf9c2218f065f16f0,0x9c0080dfa7f9ca7,0x1e89c7b09c0080df,0x10e09c7b18cb7bcb,0x76fcb28fb2f60f0e,0x1b1880e7bcb1e89c,0xf86f22029cb2fe1f,0x1f21f0e020018f46,0x3b943b2e421f28f2,0x64f3b44943b992e4,0x14414874f881b144,0x1e47b84844884841,0x74f481e42233442d,0x48844881e4800484,0x2e40e1281e17474f,0x3f38f7bcb8449411,0xcb9c7b2e8a3fcb98,0xf2e829c7b718cb7b,0x80e7bcb9c08fcb96,0xb029c75f1e1f1b18,0xe0f790df44f8f7fc,0x18111b1b8f1f80e1,0xb7b417a4f1e0f188,0x71ca0df78177b073,0x1187b1313d2f17cb,0x3b7b3b83b7b7b0e8,0x1e8280e3b7b83b7b,0xb7b3b7b3b83b7b7b,0x6b0e3b7b83]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_1:=[[w0,w3,w9,w47,w7,w1],[w0,w3,w9,w7,w10,w1],[w0,w3,w9,w7,w1,w68],[w0,w2,w47,w13,w7,w1],[w0,w2,w47,w92,w5,w1],[w0,w2,w13,w7,w397,w1],[w0,w2,w13,w7,w94,w1],[w0,w2,w13,w7,w149,w1],[w0,w2,w13,w7,w10,w1],[w0,w2,w13,w7,w68],[w0,w2,w92,w7,w1],[w0,w2,w92,w7,w1,w4],[w0,w2,w114,w7,w5,w1],[w0,w2,w114,w5,w1,w4],[w0,w2,w69,w7,w1],[w0,w2,w69,w7,w1,w4],[w0,w2,w130,w7,w5,w1],[w0,w2,w130,w5,w1,w4],[w0,w2,w93,w7,w1],[w0,w2,w93,w7,w1,w4],[w0,w2,w7,w5,w174,w1],[w0,w2,w7,w5,w209,w1],[w0,w2,w7,w5,w1,w56],[w0,w2,w7,w5,w1,w70],[w0,w2,w7,w5,w132],[w0,w2,w7,w5,w132,w4],[w0,w2,w7,w5,w48],[w0,w2,w5,w174,w1,w4],[w0,w2,w5,w284,w1,w4],[w0,w2,w5,w175,w1,w4],[w0,w148,w5,w1,w211,w4],[w0,w129,w5,w1,w4],[w0,w279,w5,w10,w1,w4],[w0,w44,w5,w10,w1,w4],[w0,w66,w13,w5,w1,w4],[w0,w66,w7,w5,w1],[w0,w9,w47,w7,w5,w1],[w0,w9,w47,w5,w1,w4],[w0,w9,w13,w7,w1],[w0,w9,w13,w7,w1,w4],[w0,w9,w92,w5,w1,w4],[w0,w9,w7,w5,w10,w1],[w0,w9,w7,w5,w1,w68],[w0,w9,w5,w1,w287,w4],[w3,w9,w5,w1,w56,w4],[w9,w13,w5,w94,w1,w4],[w9,w69,w5,w1,w4],[w9,w93,w5,w1,w4],[w9,w7,w5,w1,w39],[w9,w5,w1,w56,w4],[w9,w5,w48,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_1 : LevelN true s34_T 5 s34_d_5_1 := levelStep_fast (nl := 98) (nx := s34_x_4) (decHints s34_P 378 [0xdf14881448450df,0x3b99112f41843b18,0xfd5f10e93b11b0c1,0x95f9911b4165f866,0x464f943bc2f1933b,0xb94f0e95c19111e9,0x91e1da0df3b11883,0xc11ba6f11e4f3b9,0xb4f3b401201f3b3b,0xdf3b41143b41144,0x3bc4f93f3b1194fa,0xa0f887bb6f393f4f,0xb43b40e83be2f3b8,0xf3b0811997b3b113,0xc1cb185fe3f90b3,0x83b0c1311be5f95f,0x3b0e83bf5f3b8810,0x3b3b883b3b0e7b0e,0xbf2f3b88c3f3b028,0x3b3b0e7b0e3b0e83,0xfc6f012d4f3b3b88,0xf30f3e1001301202,0xb1f871f042436f30,0x183e181001b1bf0f,0xf481f0f30f30f188,0x1f8d5f811b40fdf3,0x113b43b472f35f88,0xfc2f11880e1570df,0x831f0f92f74f8a1,0x5ffd148894f1c5f4,0x2f148fb80df843b0,0xd3d5f40d2f14018c,0x433401f00334ad4a,0x388335e044b4fc4f,0x81b1b3e8e2f816f3,0xe2f816f3b3b8b6f8,0xe5f36f01f1e84488,0x32e00e3833080308,0x1e31e8f2f81e37e0]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5 : List (List Nat) := (s34_d_5_0 ++ s34_d_5_1)
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := (LevelN_append s34_l_5_0 s34_l_5_1)
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 307 = s34_d_5.length := by decide +kernel
def s34_d_6_0:=[[w109,w20,w0,w2,w5,w1],[w109,w18,w0,w2,w5,w1],[w109,w8,w0,w2,w5,w1],[w109,w0,w2,w5,w1,w39],[w109,w0,w9,w5,w1],[w20,w17,w0,w3,w5,w1,w4],[w20,w17,w0,w5,w1,w4],[w20,w17,w3,w9,w1,w4],[w20,w22,w0,w3,w2,w4],[w20,w0,w112,w3,w2,w4],[w20,w0,w3,w91,w2,w4],[w20,w0,w3,w204,w2,w4],[w20,w0,w3,w2,w147,w1,w4],[w20,w0,w3,w2,w13,w4],[w20,w0,w3,w2,w7,w1],[w20,w0,w3,w2,w7,w1,w4],[w20,w0,w2,w13,w5,w4],[w20,w0,w2,w7,w5,w1],[w20,w0,w2,w7,w5,w1,w4],[w20,w0,w9,w5,w1,w4],[w20,w3,w9,w5,w1,w4],[w20,w9,w5,w1,w4],[w136,w25,w0,w2,w1,w4],[w136,w0,w2,w5,w1,w4],[w136,w3,w2,w9,w1,w4],[w216,w0,w9,w5,w1,w4],[w88,w0,w3,w2,w7,w1],[w88,w0,w3,w2,w7,w1,w4],[w88,w0,w2,w7,w5,w1],[w88,w0,w2,w7,w5,w1,w4],[w57,w17,w0,w5,w1,w4],[w57,w16,w0,w2,w5,w1,w4],[w57,w8,w0,w2,w5,w4],[w57,w23,w0,w2,w5,w1,w4],[w57,w0,w9,w5,w1,w4],[w137,w0,w2,w5,w1,w4],[w26,w157,w0,w3,w2,w1,w4],[w26,w32,w0,w2,w5,w1,w4],[w26,w36,w0,w2,w5,w1,w4],[w26,w0,w3,w264,w2,w1],[w26,w0,w3,w91,w2,w4],[w26,w0,w3,w2,w113,w1,w4],[w26,w0,w3,w2,w66,w1],[w26,w0,w3,w2,w7,w1],[w26,w0,w3,w9,w5,w1,w4],[w26,w0,w2,w7,w5,w1],[w26,w0,w9,w5,w1,w4],[w138,w0,w3,w2,w7,w1],[w138,w0,w2,w7,w5,w1],[w138,w0,w2,w5,w1,w4],[w59,w0,w3,w2,w13,w1,w4],[w59,w0,w2,w13,w5,w1,w4],[w59,w0,w2,w5,w1,w4],[w29,w0,w3,w2,w7,w1],[w29,w0,w3,w2,w1,w4],[w29,w0,w2,w7,w5,w1],[w29,w0,w2,w5,w1,w4],[w98,w0,w3,w2,w1,w4],[w98,w0,w2,w13,w5,w1,w4],[w98,w0,w2,w5,w1,w4],[w219,w0,w5,w1,w4],[w156,w37,w0,w3,w2,w1,w4],[w156,w8,w0,w3,w2,w1,w4],[w306,w0,w3,w2,w1,w4],[w221,w16,w3,w2,w1,w4],[w308,w22,w0,w3,w2,w4],[w309,w0,w3,w2,w1,w4],[w43,w3,w2,w1,w56,w4],[w43,w3,w2,w1,w70,w4],[w43,w3,w2,w48,w4],[w312,w0,w3,w2,w1,w4],[w25,w223,w0,w1,w4],[w25,w100,w0,w2,w10,w1,w4],[w25,w18,w23,w2,w1,w4],[w25,w18,w0,w2,w10,w1,w4],[w25,w101,w0,w2,w1,w4],[w25,w16,w8,w2,w1,w4],[w25,w37,w8,w0,w2,w1,w4],[w25,w37,w0,w2,w1,w4],[w25,w111,w0,w2,w10,w1,w4],[w25,w111,w0,w2,w1,w4],[w25,w8,w23,w2,w1,w4],[w25,w8,w0,w2,w10,w1,w4],[w25,w90,w0,w2,w1,w4],[w25,w22,w0,w2,w1,w4],[w25,w22,w0,w2,w4],[w25,w0,w63,w2,w1,w4],[w25,w0,w2,w1,w56,w4],[w25,w0,w2,w1,w70,w4],[w25,w0,w2,w48,w4],[w25,w0,w275,w1,w4],[w315,w8,w0,w3,w2,w1,w4],[w157,w23,w3,w2,w1,w4],[w157,w0,w3,w2,w10,w1,w4],[w54,w22,w0,w3,w2,w4],[w158,w16,w0,w3,w2,w1,w4],[w158,w23,w0,w3,w2,w1,w4],[w17,w32,w0,w5,w1,w4],[w17,w18,w0,w3,w5,w1,w4],[w17,w18,w0,w5,w1,w4],[w17,w37,w8,w0,w3,w2,w1],[w17,w37,w0,w3,w2,w1],[w17,w36,w0,w5,w1,w4],[w17,w8,w0,w3,w44,w1,w4],[w17,w8,w0,w3,w5,w1,w4],[w17,w8,w0,w5,w1,w4],[w17,w0,w3,w2,w1,w70],[w17,w0,w3,w107,w1,w4],[w17,w0,w3,w13,w1,w4],[w17,w0,w3,w5,w1,w39,w4],[w17,w0,w13,w5,w1,w4],[w17,w0,w7,w5,w1],[w17,w0,w5,w1,w39,w4],[w321,w37,w0,w3,w2,w1,w4],[w224,w0,w3,w91,w2,w4],[w224,w0,w3,w2,w1,w4],[w323,w22,w0,w3,w2,w4],[w324,w0,w3,w2,w1,w4],[w326,w0,w3,w2,w1,w4],[w41,w22,w0,w3,w2,w4],[w33,w0,w3,w2,w1,w56],[w185,w0,w2,w13,w5,w1,w4],[w72,w0,w3,w2,w7,w1],[w72,w0,w3,w2,w7,w1,w4],[w72,w0,w2,w7,w5,w1],[w72,w0,w2,w7,w5,w1,w4],[w32,w8,w3,w2,w1,w4],[w32,w8,w2,w5,w1,w4],[w32,w0,w2,w7,w1],[w32,w0,w2,w7,w1,w4],[w32,w0,w2,w5,w10,w1,w4],[w32,w9,w5,w1,w4],[w230,w0,w2,w5,w1,w4],[w73,w0,w3,w2,w1,w4],[w73,w0,w2,w5,w1,w4],[w100,w0,w2,w5,w10,w1,w4],[w18,w242,w3,w2,w1,w4],[w18,w143,w3,w2,w1,w4],[w18,w245,w3,w2,w1,w4],[w18,w36,w3,w2,w1,w4],[w18,w36,w2,w5,w1,w4],[w18,w23,w3,w2,w5,w1,w4],[w18,w23,w2,w5,w1,w4],[w18,w0,w3,w2,w106,w1,w4],[w18,w0,w3,w2,w147,w1,w4],[w18,w0,w3,w2,w7,w1],[w18,w0,w3,w2,w7,w1,w4],[w18,w0,w2,w13,w5,w1,w4],[w18,w0,w2,w7,w5,w1],[w18,w0,w2,w7,w5,w1,w4],[w18,w0,w2,w5,w10,w1,w4],[w101,w0,w3,w2,w5,w1,w4],[w101,w0,w2,w5,w1,w4],[w16,w8,w3,w171,w2,w1,w4],[w16,w8,w3,w2,w44,w1,w4],[w16,w8,w3,w2,w5,w1,w4],[w16,w8,w3,w2,w48,w4],[w16,w8,w2,w5,w1,w4],[w16,w169,w3,w2,w1,w4],[w16,w102,w3,w2,w1,w4],[w16,w0,w3,w170,w2,w1],[w16,w0,w3,w2,w106,w1,w4],[w16,w0,w3,w2,w13,w1,w4],[w16,w0,w3,w2,w7,w1],[w16,w0,w3,w2,w1,w290],[w16,w0,w2,w13,w5,w1,w4],[w16,w0,w2,w7,w5,w1],[w16,w3,w91,w2,w1,w4],[w16,w3,w2,w107,w1,w4],[w16,w3,w2,w44,w1,w4],[w16,w9,w5,w1,w4],[w162,w102,w3,w2,w1,w4],[w162,w0,w3,w2,w1,w4],[w186,w169,w3,w2,w1,w4],[w186,w0,w3,w2,w1,w4],[w236,w0,w3,w2,w4],[w37,w8,w0,w2,w5,w1,w4],[w37,w0,w3,w171,w2,w1,w4],[w37,w0,w3,w2,w44,w1,w4],[w37,w0,w3,w2,w5,w1,w4],[w37,w0,w3,w2,w10,w1],[w37,w0,w2,w5,w1,w4],[w89,w36,w0,w2,w5,w1,w4],[w89,w0,w3,w2,w1,w4],[w89,w0,w2,w5,w1,w4],[w74,w36,w0,w2,w5,w1,w4],[w74,w0,w3,w2,w1,w4],[w74,w0,w2,w5,w1,w4],[w339,w0,w3,w2,w1,w4],[w340,w0,w3,w2,w1,w4],[w341,w0,w3,w2,w1,w4],[w241,w0,w3,w2,w1,w4],[w342,w0,w3,w2,w1,w4],[w143,w0,w3,w2,w10,w1,w4],[w344,w0,w3,w2,w10,w1,w4],[w346,w0,w3,w2,w10,w1,w4],[w123,w0,w2,w13,w5,w1,w4],[w123,w0,w2,w5,w1,w4],[w46,w0,w3,w2,w7,w1],[w46,w0,w3,w2,w7,w1,w4],[w46,w0,w2,w7,w5,w1],[w46,w0,w2,w7,w5,w1,w4],[w46,w0,w2,w5,w1,w4],[w36,w8,w2,w5,w1,w4],[w36,w0,w3,w2,w10,w1,w4],[w36,w0,w2,w5,w10,w1,w4],[w36,w0,w2,w5,w1,w211,w4],[w36,w0,w148,w5,w1,w4],[w36,w0,w9,w5,w1,w4],[w36,w9,w5,w1,w4],[w61,w0,w3,w2,w1,w4],[w61,w0,w2,w5,w1,w4],[w166,w0,w3,w2,w1,w4],[w166,w0,w2,w5,w1,w4],[w111,w0,w2,w5,w10,w1,w4],[w111,w0,w2,w5,w1,w4],[w8,w23,w2,w5,w1,w4],[w8,w0,w254,w3,w2,w1,w4],[w8,w0,w112,w3,w2,w4],[w8,w0,w3,w266,w2,w1,w4],[w8,w0,w3,w204,w2,w4],[w8,w0,w3,w2,w106,w1,w4],[w8,w0,w3,w2,w147,w1,w4],[w8,w0,w3,w2,w129,w1,w4],[w8,w0,w3,w2,w13,w4],[w8,w0,w3,w2,w7,w1],[w8,w0,w3,w2,w7,w1,w4],[w8,w0,w2,w13,w5,w1,w4],[w8,w0,w2,w13,w5,w4],[w8,w0,w2,w7,w5,w1],[w8,w0,w2,w7,w5,w1,w4],[w8,w0,w2,w5,w10,w1,w4],[w8,w0,w44,w5,w1,w4],[w8,w0,w9,w5,w1,w4],[w8,w64,w3,w2,w1,w4],[w8,w256,w3,w2,w1,w4],[w8,w257,w3,w2,w1,w4],[w90,w0,w2,w5,w1,w4],[w22,w0,w3,w267,w2,w1,w4],[w22,w0,w3,w267,w2,w4],[w22,w0,w3,w2,w85,w1,w4],[w22,w0,w3,w2,w85,w4],[w22,w0,w3,w2,w5,w1,w4],[w22,w0,w3,w2,w5,w4],[w22,w0,w3,w2,w48,w4],[w22,w0,w3,w2,w178,w4],[w22,w0,w3,w2,w151,w4],[w22,w0,w2,w5,w1,w4],[w22,w0,w2,w5,w4],[w168,w0,w2,w5,w1,w4],[w356,w0,w3,w2,w1,w4],[w357,w0,w3,w2,w1,w4],[w23,w0,w3,w2,w205,w1],[w23,w0,w3,w2,w106,w1,w4],[w23,w0,w3,w2,w13,w1,w4],[w23,w0,w3,w2,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 307) (nx := s34_x_5) (decHints s34_P 5953 [0x48840e0c40c490c4,0x8441141b1b40e11e,0x40df0c2e441fad4,0x1b1e8cb3e89890e4,0xa30df447c1181b11,0x47cac0c48487c1e8,0xe48840e2c42c492c,0x48441141b1b40e11,0x440c0e4c70dfed0e,0x989883b2e80e420f,0xac0e840c4816f1e8,0xe41811d11b11b1d,0x11e818182e1840e8,0xbe1841f48844e11b,0xd30001f1131b114b,0x133c311334b4b31b,0xc0e00c39322e5f1,0xf3fd322322e50df3,0x23c631134b830c60,0xe3ad22ad35544632,0xe61e22e0a0063660,0x4026020e0332e0a1,0x270df000b4771d0e,0x24e04480df433004,0xe0421e040064641e,0xb311e50df3a3660,0x1b115171e3003300,0x331d3117743044,0x6bd34990df303033,0xe1441140e741446,0xe47b4ccf4941b1b4,0xc43b43b2e4d0f3b0,0x1b11751f3b443b40,0x1fda1df494dcf595,0x34380f3b61f30c29,0x3333f34111d330e1,0xf81f48833fd34300,0x4941b1b40e13e471,0xc1df440e144fb1df,0xb3b4e443f3b43b41,0xf3b40c43ba90df3,0xf3931b14471f3b45,0x9c1df4942c1df10a,0x1fc0f360f3b0253f,0x133c030380f3b0c8,0x304040083830041,0x834434080404042e,0x300433c031103310,0x30e030022e0fd1df,0x4d0f91f434004040,0xe1df2e33c3c33834,0x40ad4e1df2e30e01,0x1e333f3080803030,0x81e3441f8443f53f,0xb21121c1c11b1b13,0x1c4af4430034b004,0x44acac22f1c22f1c,0xb20441142240e142,0xc0e463f4af432034,0x188440c0c41c0c40,0x63f4af4350065251,0x3032e6a665544af,0xe00e1083834e132e,0x32e180e131108030,0x13b0e73b147b7b48,0xf5c99db3b1b111b1,0xe3b0c1e3b93f670d,0x4930c3dba173b990,0xbdb3b1b111b43bcb,0xf5c3ba1f99f9f5c3,0xc0c5c3b670df3b83,0xeb1dfdb0e3b993b5,0xc9373f3bd40df3db,0x930e13d5f2231e10,0x133b1f31e1d1f0c3,0x131bf003641df02e,0x3034332fc1f42f3,0x3431130e140e3843,0x44b1f34332f0e40e,0xe3452f31424383,0xdf3830e131e14003,0x1f52f1e340e13ed1,0x40042e131a3f1e1c,0x30c4b119db0c2112,0x2ff90dff4f311db1,0xe4f0cdbdb0e0cdb2,0xc32112210c0cdbdb,0xdf3a0f8834003405,0x3fb3f33dd4243b71,0x61b1ba0e76b7755c,0x4004a99aa7f5c1e,0x30e6a28b8b266077,0xe161e10035c1b11,0xf30fd3f30f62f66a,0x73b147b7b40e6a30,0x3b3b1b111b113b0e,0xf460df5c99dba0e1,0xa99a3b3b4b1e3b72,0x72f62feb88134103,0x3b3b1b111b43bcb4,0x3b0e13b3bdb3b0e1,0xf5c3be3f99f9f5c,0x4b4b5c3b460df3ba,0x400300e30e3b993b,0x80e3bd1df1138113,0xf0e8dd88338c3f33,0x414480e38e3f88d3,0x1b1b40e1441140e7,0xdf1e4ba1df43b494,0xf94360df492e4360,0x41b1b40e12e4360d,0xdf43b4ab440e1449,0xf99f3f1e492e47c1,0x1420e405f494360d,0x3344b4411442240e,0x96e41142041ec1df,0x3144a5310449941c,0x44a2f404f414f310,0x120131132240e142,0xe415fad4fc1df494,0xc90df41c92f482f2,0x797119497b0e446f,0x7f9db0e91b111b17,0x951f56f970df08fd,0x53b1e9d7f99d7f,0xa33a1aa211217715,0xb490ead7f961fa11,0xe91b1b90e191b49c,0xdf25fdb9911914b1,0xf9950f66f24f9970,0x99e1f86f93b3e9d7,0x91192290e1924004,0xdf35f1193391db9,0x3b6e9d7fc0f76f97,0x3312112177150059,0xf139aaa80df5caa1,0x32112400455fcc34,0xff1fdb34f1331311,0xccccc5ca80dfc80d,0x18be1011cc44f5c5,0xb5621e87e15e01e,0x4b65f31f6b149f6,0x121771500502f035,0xa0d0d6a116336121,0x21156252559250e6,0xc02002e25522330e,0xb2e2a26b66a2a0a9,0x10e2112177150056,0xba22a380df1e2133,0x332211331e535356,0xe230055363306232,0x20e033551e200114,0x2202205e2321e02,0x232e2190df060303,0x112177150051e31e,0xcfe1aa5e213312,0x4f20f1c374f1e35e,0xc002ac022e022f06,0x1c04b0e0332204b1,0xc1b11b122f064f4b,0x124b004b8c7fc7fa,0xac1c1c03301c1c21,0x320e022f022e0ac,0xc4b4b00221c0e033,0x20f0e1c03034baca,0x3d3d2c0e3d1b11b1,0x20f33ac021123003,0xfac54f0d0d1e1c00,0xc1c22f54fac0ac20,0x441c060df1b11b1a,0xd1cac1c21121c1c,0x540df1cf60dfacac,0x1c2d34b34b3441c,0xc331c221c4b4b1c0,0xf4b04b01cacac001,0xdf1b11b1ac1c054,0x33021120e341c56,0xc320f1c1e30d001c,0x21125e021e0101a,0x20f1e21e00d331c0,0xe25e029e020facac,0xe25e020facac20f1,0x21125e0200101001,0xfac64f2200ac331c,0x3e7f22f1b11b13e7,0x12121c1c01c01c1e,0xe3ac330ac30300e3,0x124e0321e0101200,0x29e025e03e32212,0x6fe11e35e25e030,0xf4b4b090df5e15e0,0x1b1710505101090d,0x166226b005252624,0xd266225d24002616,0xe00e21db21213262,0x6a2a0a9c02000e20,0x501316b2e2a26b6,0x551314cbc75f3310,0x23e10e03e1441300,0x128292a6f2321211,0xe01112f812e0f0e,0x2214b12212121b1,0x4f112e200580df0e,0x831e284f82923c29,0x520e526a1e58a5f2,0xededa663d3d5eded,0xe0db5ffb626b6b2a,0x1e101e188116b6b0,0x98d48f33f0f12112,0xe184fc2f20e18d9,0x1b10e014b323a0e5,0xf640fb5f985f111b,0xf14bc71df4b16b40,0xc0ed03cf0ed4b102,0x5f11f0f3322eded6,0x2e0fc2f2c992c229,0xd2fb1fa4f2c2c233,0x20e0233261e0882c,0xe2d4f2c4f232260e,0x36621124e1226230,0xe11e63e166236322,0xe15b8b1bd6b2232,0xb1210066118b0e13,0xe15a1df9c4f1b4f1,0x3fda4f246f2f0f37,0xcc11311cc99cc0e1,0x1b7e16a1df1e1e2f,0x96f99c5f1e1ab5e1,0xf60ff2fd2f12f2e1,0xf1973f9b6f14b1a5,0xe24b1211e01e1e2,0x238f2f121f5f1e23,0xb56124b922d4f82,0x77040049c6b739f6,0x6a65c6a28b8b2660,0x602112177150050e,0x6a65c3d5c6a00633,0xa2a981df20a3e00e,0xa0881df6ba0e6a,0x11210011e06b009c,0xe090077a33a7002,0x10011e091ea380df,0xaa05c0073372112,0x2ae9f20a2e010101,0xa1781df6ba0e6aa,0x3343344556b009c1,0xf460b0b141151514,0xb199c6f04f04971d,0x441b111b117b0e77,0xf7b7bfa1df3b7b7b,0x889cb98f91df0a1d,0x7b58f94948cb7b7b,0xdf5174c7b8cb7bcb,0x982908941a1df0b1,0xcb441b11811b1b89,0x1df3bcbcb171df4c,0x2a1df3a1dfcb3bbc,0xb9894948cb9afcb8,0x880e7bcbcb68f89c,0xdf271df411b4c8af,0xb02990844a1dfcc1,0xe03052e040896fc,0xe6241e020011004,0x4422030422032042,0xe4e0f21e01120e1,0x81b0e1884478f88f,0xb844b8ab484180e1,0xf6f1814d91df484c,0xf48f3f4cb8481b11,0xb11b1cb1bcb84878,0x83fe6f98f11b11b7,0x8494b9418181124f,0x81844b98948e91df,0x188484888f949481,0x12f811b1cb81b7b1,0x404083a0f88d6f11,0x85e0300104e1d6f8,0x41e82e1f6f802fe1,0x4211412244b44114,0x4884211410443384,0x4a8f84884ac4484e,0x5115140e74151154,0x60df1e464c8f0110,0xdf4160df4160df1,0x1141224311385fe8,0xf2e49406f2110442,0xbaf95fe80df4160d,0xf2c0e4921dfcaf44,0x605008b00500c087,0x50e053220e50050,0xc6b50025005008b0,0x625511526baadc07,0xe25530550e0550,0xf5533e0505011005,0xf2421e11d202c21d,0xd21df07f332e0d8,0x52004247c7c84f20,0x2942242282617f06,0x821e033807f0e282,0x7c051b11017827f,0x70dfac1b1101b171,0x7871187b7b07c050,0x71df997b1b111b17,0xb883bcb7b887b445,0x3b47b47be21df7b7,0x90717c7b8cb7bcb,0x17f0588bcf997bdc,0x34971df14110827b,0x111b3b3b37f382f0,0xcbcb8671df99cb1b,0xdf3b883b447c1181,0xcbcb887ccbdafd90,0x7f880e7bcb3b43b4,0x9cb18771df0907c3,0xb27f8007f8b91df9,0x4b404b08a5fcb02c,0xdc11617710c0387f,0x8211240046eafc7f,0x488233044871df11,0x6c0e8faf88c7fac4,0x303370df5023f0b0,0x93f61df00209f553,0xb060bf0b6b059bc9,0x2200600b02022e00,0x203200c266026600,0x9f40e2332071df2,0xc2009900992229f2,0x50882cf8f32fe8f2,0xb003300308b2e0,0x15204c56005bc005,0xf0b22330e2112124,0x992256005259554c,0xfa7fa1b1b50e7577,0x6b959599781dfaa7,0xf31b11031a7f4c6b,0x3a02b1df004c05e9,0x17b777b19926b50a,0xb450e157b1b111b1,0xdf7b7b1b1df3b7b7,0xb7b889cb985cfc81,0xbcb7b0bf95958cb7,0xb1e10b0b4c7b8cb7,0xbcbc50e1511f0e30,0xb0b11f11f0b50b5,0x1df3dbf00d1df013,0x919fe8f92f047fe8,0xcbcb1b11811b1b89,0xf4ccb11cbcb440e1,0xbdc1df3bcbcb171d,0xcb8f81df091dfcb3,0x89cb9894948cb57f,0x19f880e7bcbcbf8f,0x2261e020064e04c,0xe06b020116622660,0xe2522e0260e0330,0x332334e2111e6006,0x55992229f2bc5522,0x1df8e06600bc26b2,0x83e05e1df30e047,0x57f8bcc1fbc47fbe,0xb22112144150b5e8,0x7d554cf0b2bf0e30,0xd0d550b50b55bc5,0x1101770e15000b1,0x7d5500341df330b0,0xd0d550b50b55bc5,0xb33038b8b3077059,0xc55950b557d59550,0x500970b0b7d0b0b4,0xf330b02112177177,0xb557d595500441d,0x7d0b0b4c3d4c5595,0xbe01e61e25e00b0b,0x2302f22391e24e02,0x10702c40d440d69f,0x639f63d6b0e50077,0xe5221122125950df,0x2177131f649f69f0,0xf2c3d3d06b11c8f1,0x5a33653135659fb5,0x6a0b0ba54f67fa5a,0x21165f1220d30036,0x2c3380261df1106f,0x2c2c3d0d44884422,0x82c867f2c3bf2c0d,0x1489f446af5bf213,0x66a5501101771100,0x10016ba6af7c556b,0xf9979f4421102110,0xc6af446af6bfa71d,0x3f99f1e7c48f6af7,0x1a9f4488abf9109b,0x5a33a01101771100,0xc21df0e5bc0e590e,0x81001680df4c55,0x3379f211021128f1,0x8bcbbfbc844361df,0xdf44d21df9bf8998,0x14c4c8d8d4c680,0x5300355011017711,0x17711001440e4b0e,0x53e50df0e0330110,0x71e344335535535,0xb00a552112177170,0x7adceb7ceb0e5e,0xe0cbfa211217717,0x6b557d5955a480df,0x210013e09e7f4c55,0xd0e0577512e01211,0xea0614c1e04c06b7,0x31a53505a5a5010,0xe51df4f51df7cbaf,0x47c0e42240e14244,0xa0df41c44c51df49,0x41140e7411e4f0f0,0x43b47b41b1b40e14,0x4d9f2d0e45d447bf,0xf4e21df0e4c9f90e,0xc01b11741af8d41a,0xe11e48d45977f94,0x3b4a8f44cb41b1b4,0xe4961df2d4451df4,0xf0e45d1e4861df90,0x8d41af1af870dfda,0x61df4c801b14b9f4,0x5f870df1af8d949a,0xe42240e142448dc,0xebf2d44c4551df33,0x48d8d41c4407f4e4,0x3342232442131314,0x240e1440e149bf44,0xf1e4c2fe90df41c2,0x50b5eb3390df390d,0x9f379f40c43eca3a,0x7c3431d1dfd61df9,0x1001011214e61df,0xabf4845bf41d1df4,0xdf11d8f400e101e1,0xf334101b142e1c61,0x4040101e1084846b,0x111b1e181e104040,0xf489f343e61df410,0xf04fe1bbfa9f48eb,0x1191e01c3f88d61d,0x33a000e100100702,0xdf023e05114c154a,0x18d24c1e021e0f61,0xe1371df2190202,0x14c1444bf33dbf2e,0x92002471df204c1,0x4c8d20e00e2071df,0x110014c4c171df8d,0xdc51150110100702,0x17c0023e0651df66,0xdf7c1140e0112100,0x200221e08bf99771,0xd1df0e7c971df94f,0x14244840c67f8033,0x442c48441142240e,0x3434388442c2c41c,0x24494221e48cf2d4,0xc41c224330e43244,0x1df03501881e42c2,0x6b447740707044c7,0x3006b4540df404a0,0x39f91505590df42b,0xea11a00e10336005,0xb330aa040f40f6b1,0x10172b3eded006b6,0x40f1b11517040521,0x549f31f252504054,0xe743331f62281df0,0x334400e10411440,0x6b30405af46b404a,0x140e74144666b6b4,0x8f4941b1b40e1441,0xb0e4f40df1e47b4b,0xf0e43b458f4b0f3,0xffbf44f40df42c4b,0x494c8f5951b11756,0xbf405b0ff40df59f,0x114312c2ca32c20,0x4331cf0e3423baf1,0x4340e1400e1240e1,0xe404481df05af34,0x833a4f5af45afe8f,0xb40e13e40cf2cf48,0x440e144aaf4941b1,0xb0f3b0e4cb4921df,0xf443b478f1e468f4,0xdf42c4b0ff40dfb0,0x1440cf1cf466f181,0xf494caf106f4941b,0x2f8f488f24b0f3b,0xe2c2cf76f3d2fb0f,0x67f4b042434d1df0,0x2241140e20e38423,0x2443300469f421f4,0x2f281df0409f4233,0x30330321f21f1e40,0xe043008484004114,0x2f881e4080404030,0x30e05006600110b,0xe04661e03cf2003,0x440020450021e022,0x43002006400220e0,0x1142230e14233020,0x40e3432c20403324,0x83442c3432c4334,0xca5e0a3e0a000b17,0x66950df238f9c209,0xa2191df00b2129c,0xcf581df1e2a22022,0x91df2d81df020204,0x6631fa29c09c0222,0x21df11a21177131f,0xdfa0b0ba9c09c006,0x2d81df09c9c06c81,0x202ce0421dfa9ca,0x5cf2c9c2c2002c08,0xe25e0300b2c662c6,0xe00b020e06336001,0xe0111e61e22e0265,0xf20b2a009c2e00b0,0x4cf0b2e20b660b75,0xba29c00b02202020,0x1191df220020b660,0x721df11dbf0e20e,0xe20e0202002c3340,0xf9c42f9ce81df2c2,0x20022c882c2c091d,0xc061df0e2291df0e,0x22c882c521df9c9,0xe21e020202020020,0x2c2c88f81df2c2c2,0x1241142230e14233,0x40e343541df49401,0xb44d5f3431bf4334,0xe0211210011e0700,0xb7d0e0577501010,0x20110b0e04c91e0,0xe2002011017711,0x20b220b227d25115,0xaa00e101e10b0b1e,0x6b06b02d2d70f70f,0x5611530f30f6b6b0,0x7414424506565040,0x41b1b40e1441140e,0x44eaf43b47b00e10,0x4090447cf2d0e45d,0xdf84260df417f40,0x426]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1:=[[w23,w0,w3,w2,w1,w289],[w23,w0,w2,w13,w5,w1,w4],[w23,w0,w2,w7,w5,w1],[w23,w3,w202,w2,w1,w4],[w23,w3,w91,w2,w1,w4],[w23,w3,w2,w113,w1,w4],[w23,w3,w2,w271,w1,w4],[w23,w3,w2,w128,w1,w4],[w23,w3,w2,w107,w1,w4],[w23,w3,w2,w44,w1,w4],[w23,w3,w9,w5,w1,w4],[w23,w9,w5,w1,w4],[w0,w63,w3,w2,w5,w1,w4],[w0,w63,w3,w2,w10,w1],[w0,w63,w2,w5,w1,w4],[w0,w103,w3,w2,w1,w4],[w0,w103,w2,w5,w1,w4],[w0,w361,w2,w5,w1,w4],[w0,w363,w3,w2,w1,w4],[w0,w64,w5,w1,w4],[w0,w369,w3,w2,w1,w4],[w0,w3,w170,w2,w10,w1],[w0,w3,w265,w91,w2,w4],[w0,w3,w265,w2,w1,w4],[w0,w3,w91,w2,w10,w4],[w0,w3,w379,w2,w1,w4],[w0,w3,w268,w2,w10,w1],[w0,w3,w2,w113,w10,w1,w4],[w0,w3,w2,w386,w10,w1,w4],[w0,w3,w2,w106,w10,w1,w4],[w0,w3,w2,w147,w1,w39,w4],[w0,w3,w2,w388,w1,w4],[w0,w3,w2,w273,w10,w1,w4],[w0,w3,w2,w128,w10,w1,w4],[w0,w3,w2,w274,w10,w1],[w0,w3,w2,w389,w1,w4],[w0,w3,w2,w391,w1,w4],[w0,w3,w2,w392,w1,w4],[w0,w3,w2,w393,w1,w4],[w0,w3,w2,w277,w1,w4],[w0,w3,w2,w277,w4],[w0,w3,w2,w129,w1,w4],[w0,w3,w2,w279,w10,w1,w4],[w0,w3,w2,w44,w10,w1,w4],[w0,w3,w2,w394,w1],[w0,w3,w2,w47,w7,w1],[w0,w3,w2,w47,w7,w1,w4],[w0,w3,w2,w47,w1,w4],[w0,w3,w2,w13,w94,w1,w4],[w0,w3,w2,w92,w1,w4],[w0,w3,w2,w69,w1,w4],[w0,w3,w2,w93,w1,w4],[w0,w3,w2,w7,w149,w1],[w0,w3,w2,w7,w10,w1],[w0,w3,w2,w7,w1,w39],[w0,w3,w2,w7,w1,w39,w4],[w0,w3,w2,w7,w1,w68],[w0,w3,w2,w5,w1,w56,w4],[w0,w3,w2,w5,w1,w70,w4],[w0,w3,w2,w5,w48,w4],[w0,w3,w390,w1,w4],[w0,w3,w66,w5,w1,w4],[w0,w3,w9,w7,w1],[w0,w3,w9,w7,w1,w4],[w0,w3,w9,w5,w10,w1,w4],[w0,w2,w47,w13,w5,w1,w4],[w0,w2,w47,w7,w5,w1],[w0,w2,w47,w7,w5,w1,w4],[w0,w2,w47,w5,w10,w1,w4],[w0,w2,w47,w5,w1,w4],[w0,w2,w13,w7,w1],[w0,w2,w13,w7,w1,w4],[w0,w2,w13,w5,w94,w1,w4],[w0,w2,w13,w5,w10,w1,w4],[w0,w2,w92,w5,w1,w4],[w0,w2,w69,w5,w1,w4],[w0,w2,w93,w5,w1,w4],[w0,w2,w7,w5,w149,w1],[w0,w2,w7,w5,w10,w1],[w0,w2,w7,w5,w1,w39],[w0,w2,w7,w5,w1,w39,w4],[w0,w2,w7,w5,w1,w68],[w0,w2,w5,w1,w287,w4],[w0,w2,w5,w1,w56,w4],[w0,w2,w5,w1,w70,w4],[w0,w2,w5,w48,w4],[w0,w270,w5,w1,w4],[w0,w107,w9,w5,w1,w4],[w0,w44,w5,w1,w4],[w0,w66,w5,w1,w4],[w0,w281,w5,w1,w4],[w0,w9,w13,w5,w1,w4],[w0,w9,w7,w5,w1],[w0,w9,w7,w5,w1,w4],[w0,w9,w5,w10,w1,w4],[w3,w2,w107,w39,w4],[w3,w2,w9,w1,w56,w4],[w3,w2,w9,w48,w4],[w9,w5,w1,w39,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 307) (nx := s34_x_5) (decHints s34_P 2486 [0xf44070701e37744,0xb880df404900b447,0xcf4429cf84843140,0xe1241b1b40e11e46,0xb4a8f440e144cb00,0x29044acf2d4faf43,0xdfab27f0e45d4404,0x46cf484260df260,0x6500dc0e05d2e050,0x70df5d55001e60e0,0x62266006b2d66444,0x5d2d0e0505510516,0x6b2df60df053e0,0x40e2553552525116,0x1e26211265522022,0xb200242200330e26,0x3660e36221126556,0x4760df760df0060e,0x1e600666b2d55004,0x425532d0e520e511,0x6b6b550e42d8cf2d,0x110441066062d31f,0x404024e033454504,0xe8447cf84004040,0xe083438480e4ebf4,0x9cf0808080804080,0x1e84884acf8452f4,0x6bcf20611dc1771,0xf87f6336031300a6,0x21122e0202662264,0x21e08334811771df,0x10887f8b91df81e,0x4640051151001001,0xe012120e6241e026,0x40041140e20e1421,0xe4a6f200b21df49,0x128844d91dfe91df,0x1420024420282012,0x1e0833441140e20e,0x1001060010104482,0x660e023553005115,0x82e03cf001100e1,0xe05b4e011960df2e,0xa1df81d1f15a1df1,0x1043e01e818816,0x60e0265540021121,0x77aa7d40dfdba0b6,0x404aa1baa3397313,0x1e6a2a8b26670700,0x60dfdb71711515a,0x7004040e6a662112,0x8b2a0e6066060670,0x17166151565c6aa2,0x6211266560df5c7,0xe66b600603630,0x360303077880dfdb,0xdb11b1a3db662263,0x1a173db121a1a173,0x1b11b7101d16f11b,0x2332be1550505101,0x121274ff50df06ba,0x1f5661212dc03312,0x2e111f11ff50df51,0x56611f3311f1313,0x5aa112332be15505,0xb70dfb70df0a5060,0x5a1e6a6612127171,0x2260e169e10a5060,0x50305336550df0e6,0x1212717133663303,0x15e0636116133163,0x5e05e12e633602fe,0xf11f05051e604fe1,0xe16b9e12d1df1111,0xdf30f30f1162260,0x2312161a3d1df537,0x6e10b16124d1df5,0xf13fdb1e604fe15e,0xfdb7b47b43af3b1d,0xcdb7113f17db7113,0x3b3b11b11bdb13fc,0xc3ccdb1793b3b0e9,0x7a7113fdb0505a95,0xea6b0ea12127a1,0x173713305053152a,0x16b312126b6b3373,0x4336b116b1a6b133,0x3173711e31515334,0x1f315154b90df337,0x22e0464dcf10010,0x2010e020e0300101,0x4f210101d0030017,0x89945f66ecf1551b,0x997b94c9f9488cb9,0xb97b71917971997b,0x93b9ca1df4411b11,0x7b4d80dffcf2afdb,0xdb714bab2afab7b4,0x11b11bdb2af710c1,0x80e9339133b131db,0xe7b43b483b7b7b0e,0x17b13b7b83b7b3b0,0xa1df11b11b77b717,0xecf871284497b99,0x80df97b99ea1df90,0xf943bfbf3b5b1dfb,0xb9731df97b49391d,0x1b7971719193b993,0xb1e93b91911b11b9,0x247171e7ffd1df93,0x6da1df10b1dcf31,0x61ecfc4f0071710e,0x32e024e06ea1df1,0x80f08030302023e,0xf4a0df1e380f2320,0x80f6680f61b1df80,0x4fe1eb6e54e1511,0x8111e01001eb88eb,0x80e18b18b0e180e1,0x180e162f83e180e1,0x847b848d9f411b3e,0xb5e18b5e18d0f47b,0x3f5b1df3b1df5e18,0x77f511b0e18108f9,0xb88487cf8491f885,0xe18118b0e1280e17,0x141840872f88fcf9,0xf34fcc90c9fcfeb4,0xcb4cb43af7d1df97,0x3f3af11b11b98fdb,0xfdbf7f3b3bdb13f1,0x7f93b3b9dbcc99e4,0xc3b6f3af13fccdb9,0xcdb44f91cc995c0,0x1204043af8d1df3b,0x9db0cccccdb13f12,0x1b3b3bdbdb5c34f9,0xdf850df1b19d1df1,0xc6fa2fcb9b1dfe51,0x8af05fab1dfb9fcb,0x37f71f3b3b0cf1cf,0x1850df1b111b111b,0x111b111b570df11b,0x3b4bccab8b1df97f,0xf3bcb1df3b97f0e1,0x8850dfad1dfe1f86,0x9fcccc6cf81f2cf8,0x1b11570df11cc111,0xe2fcc11b1850dfcc,0x9cc9cc97f1139393,0xbb1df11933955f4b,0xf51df0e1df3bcc3b,0xdb319b1df4481df0,0xb1df30c144f4b191,0x3121204043bd1dfb,0x7b1df133133cc35c,0xfcc5c335c115c1db,0x31e1df34335c5cf9,0x4121232334414143,0xaf102133e5f3431,0x1c1df2c1df433494,0xe0101022e1df2044,0xf5f20e01010e2320,0x7af994c1df133100,0x1d5c1df6c1df1d33,0x80e94861df94881d,0x1b91b97b0e9cbcb9,0x99191944991911b1,0xb98c1df9ab1df14b,0x6fdbd80dfcd1df93,0xb2af2afabcb4cb4d,0x131db4b4b11b11bd,0xcdbdb1db9339133b,0xb899dbbb1df1e4f0,0xb43b40e83b3e1df3,0x1b11b0e7b3b3bcb3,0x3b3b93b93c1df881,0x13b13b15c1df3b1d,0x4c1dff2f3b02844,0x99ac1df816c1df90,0x1dfe6f93bdd1df3b,0x9cb49491df943b18,0x11b91b93b99831df,0xf3b2e93b0e91911b,0x3b19191ab1e9cb1d,0x12db304043ed1df9,0xbdb1db1db330c312,0x34e1df381e31313d,0x1232e7f34404041e,0xc10af0c0e310c12,0x308323230c9c1df1,0x20223028200e383,0x1dfd4f80e212122e,0x3e38ac1df1814c,0x20200225e1df2002,0x2e21e02022020320,0x1df80f1e380f2e23,0x2e11e380f80f88dc,0x38e1242423231e10,0x13100332e01e3de1,0x11e84e1308030e01,0xe103e1882e18131e,0x9f2428cf420e3244,0xd1dfde12d1df8e12,0x118008008321f34,0x1100f80080080808,0x1a3f15d1df0e13e8,0xd3f2e818816d1df8,0x1242424241e102e1,0x1df04131e8be188e,0x43411015f14f400e,0x1df5e147f9cf33f3,0x1f888d1df0e1315d,0x9d1dfad1df11311f,0xf848961df411b0e1,0xe1df84f6f183e19a,0xf18ee100f1843f43,0x125fa1fdd1df7d1d,0x61df411b1e19d1df,0xf88181108040ebfa,0xf157f8848acf8453,0xe16d1df87e100f00,0xf1135f338d1df182,0x8cd1df1881e1ad1d,0x8048d61df33e3f8,0x88ec8833063f36f4,0xf1f4f18d1df88181,0x2003880e30e8cd1d,0x1e01e22e010015e0,0xf1e01e6018f062e2,0x5511334e1df3fd1d,0x60301e63360e322,0x5e1df20e0553633,0x1e37e03066e202ee,0xe02e1df01e302fe0,0x1e30301e83e1df81,0x1e080]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ s34_d_6_1)
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 s34_l_6_1)
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 355 = s34_d_6.length := by decide +kernel
def s34_d_7:=[[w109,w0,w2,w5,w1],[w20,w43,w3,w2,w1,w4],[w20,w25,w0,w2,w1,w4],[w20,w17,w0,w3,w2,w1,w4],[w20,w33,w0,w3,w2,w1,w4],[w20,w18,w0,w3,w2,w4],[w20,w16,w0,w3,w2,w1,w4],[w20,w0,w3,w52,w2,w1,w4],[w20,w0,w3,w2,w9,w1,w4],[w20,w0,w3,w2,w5,w1,w4],[w20,w0,w2,w5,w1,w4],[w20,w3,w2,w9,w1,w4],[w136,w0,w3,w2,w1,w4],[w302,w0,w3,w2,w4],[w216,w0,w3,w2,w9,w1,w4],[w57,w0,w2,w5,w1,w4],[w26,w43,w0,w3,w2,w1,w4],[w26,w25,w0,w2,w1,w4],[w26,w49,w0,w3,w2,w1,w4],[w26,w0,w3,w52,w2,w1,w4],[w26,w0,w3,w2,w9,w1,w4],[w26,w0,w3,w2,w5,w1,w4],[w26,w0,w2,w5,w1,w4],[w304,w0,w3,w2,w1,w4],[w219,w0,w3,w2,w1,w4],[w221,w0,w3,w2,w1,w4],[w310,w0,w3,w2,w1,w4],[w43,w16,w3,w2,w1,w4],[w43,w23,w3,w2,w1,w4],[w43,w0,w3,w2,w10,w1,w4],[w43,w0,w3,w9,w1,w4],[w43,w3,w2,w1,w39,w4],[w25,w18,w0,w2,w1,w4],[w25,w16,w0,w2,w1,w4],[w25,w8,w0,w2,w1,w4],[w25,w23,w0,w2,w1,w4],[w25,w0,w2,w10,w1,w4],[w25,w0,w2,w1,w39,w4],[w157,w0,w3,w2,w1,w4],[w222,w0,w3,w2,w10,w1,w4],[w222,w0,w3,w2,w1,w4],[w54,w17,w0,w3,w1,w4],[w54,w18,w0,w3,w2,w1,w4],[w54,w16,w0,w3,w2,w1,w4],[w54,w8,w0,w3,w2,w1,w4],[w54,w23,w0,w3,w2,w1,w4],[w54,w0,w3,w2,w10,w1,w4],[w223,w0,w3,w2,w1,w4],[w158,w0,w3,w2,w1,w4],[w17,w18,w0,w3,w2,w1,w4],[w17,w8,w0,w3,w2,w1,w4],[w17,w0,w3,w2,w1,w39,w4],[w17,w0,w3,w9,w1,w4],[w17,w0,w3,w5,w1,w4],[w17,w0,w5,w1,w4],[w49,w16,w3,w2,w1,w4],[w49,w23,w3,w2,w1,w4],[w49,w0,w3,w2,w10,w1,w4],[w227,w0,w3,w2,w10,w1,w4],[w41,w18,w0,w3,w2,w1,w4],[w41,w16,w0,w3,w2,w1,w4],[w41,w8,w0,w3,w2,w1,w4],[w41,w23,w0,w3,w2,w1,w4],[w41,w0,w3,w2,w10,w1,w4],[w33,w18,w0,w3,w2,w1,w4],[w33,w8,w0,w3,w2,w1,w4],[w33,w0,w3,w2,w1,w39,w4],[w32,w0,w3,w2,w1,w4],[w32,w0,w2,w5,w1,w4],[w100,w0,w3,w2,w10,w1,w4],[w100,w0,w3,w2,w1,w4],[w18,w16,w3,w2,w1,w4],[w18,w8,w0,w3,w2,w1,w4],[w18,w8,w0,w3,w2,w4],[w18,w23,w3,w2,w1,w4],[w18,w0,w3,w2,w5,w1,w4],[w18,w0,w3,w2,w10,w1,w4],[w18,w0,w3,w2,w1,w4],[w18,w0,w2,w5,w1,w4],[w101,w0,w3,w2,w1,w4],[w232,w0,w3,w2,w1,w4],[w232,w3,w2,w1,w4],[w233,w0,w3,w2,w1,w4],[w233,w3,w2,w1,w4],[w16,w8,w0,w3,w2,w1,w4],[w16,w8,w3,w2,w1,w4],[w16,w22,w0,w3,w2,w1,w4],[w16,w22,w0,w3,w2,w4],[w16,w23,w0,w3,w2,w1],[w16,w0,w3,w2,w5,w1,w4],[w16,w0,w3,w2,w1,w48,w4],[w16,w0,w3,w2,w1,w178,w4],[w16,w0,w3,w2,w1,w151,w4],[w16,w0,w3,w2,w48,w4],[w16,w0,w2,w5,w1,w4],[w16,w3,w52,w2,w1,w4],[w16,w3,w2,w9,w1,w4],[w37,w8,w0,w3,w2,w1,w4],[w37,w0,w3,w2,w1,w4],[w242,w0,w3,w2,w1,w4],[w143,w0,w3,w2,w1,w4],[w245,w0,w3,w2,w1,w4],[w191,w0,w3,w2,w1,w4],[w36,w0,w3,w2,w1,w4],[w36,w0,w2,w5,w1,w4],[w111,w0,w3,w2,w10,w1,w4],[w111,w0,w3,w2,w1,w4],[w8,w23,w3,w2,w1,w4],[w8,w0,w3,w171,w2,w1,w4],[w8,w0,w3,w52,w2,w1,w4],[w8,w0,w3,w2,w44,w1,w4],[w8,w0,w3,w2,w9,w1,w4],[w8,w0,w3,w2,w5,w1,w4],[w8,w0,w3,w2,w10,w1,w4],[w8,w0,w3,w2,w1,w4],[w8,w0,w3,w2,w39,w4],[w8,w0,w2,w5,w1,w4],[w90,w0,w3,w2,w1,w4],[w22,w0,w3,w2,w1,w4],[w22,w0,w3,w2,w4],[w169,w0,w3,w2,w1,w4],[w169,w3,w2,w1,w4],[w102,w0,w3,w2,w1,w4],[w102,w3,w2,w1,w4],[w23,w0,w3,w2,w5,w1,w4],[w23,w0,w3,w2,w1,w178,w4],[w23,w0,w3,w2,w1,w151,w4],[w23,w0,w2,w5,w1,w4],[w23,w3,w52,w2,w1,w4],[w23,w3,w2,w9,w1,w4],[w0,w63,w3,w2,w1,w4],[w0,w82,w3,w2,w1,w4],[w0,w255,w3,w2,w1,w4],[w0,w64,w3,w2,w1,w4],[w0,w256,w3,w2,w1,w4],[w0,w257,w3,w2,w1,w4],[w0,w112,w3,w2,w1,w4],[w0,w3,w170,w2,w1,w4],[w0,w3,w202,w2,w1,w4],[w0,w3,w264,w2,w1,w4],[w0,w3,w91,w2,w1,w4],[w0,w3,w91,w2,w4],[w0,w3,w268,w2,w1,w4],[w0,w3,w52,w2,w10,w1,w4],[w0,w3,w204,w2,w1,w4],[w0,w3,w2,w270,w1,w4],[w0,w3,w2,w205,w1,w4],[w0,w3,w2,w383,w1,w4],[w0,w3,w2,w113,w1,w4],[w0,w3,w2,w106,w1,w4],[w0,w3,w2,w147,w1,w4],[w0,w3,w2,w271,w1,w4],[w0,w3,w2,w128,w1,w4],[w0,w3,w2,w274,w1,w4],[w0,w3,w2,w275,w1,w4],[w0,w3,w2,w107,w9,w1,w4],[w0,w3,w2,w107,w1,w4],[w0,w3,w2,w44,w1,w4],[w0,w3,w2,w66,w1,w4],[w0,w3,w2,w281,w1,w4],[w0,w3,w2,w9,w10,w1,w4],[w0,w3,w2,w13,w1,w4],[w0,w3,w2,w7,w1],[w0,w3,w2,w7,w1,w4],[w0,w3,w2,w5,w10,w1,w4],[w0,w3,w2,w5,w1,w39,w4],[w0,w3,w2,w1,w56,w4],[w0,w3,w2,w1,w70,w4],[w0,w3,w2,w1,w405,w4],[w0,w3,w2,w1,w289,w4],[w0,w3,w2,w1,w290,w4],[w0,w3,w2,w1,w409,w4],[w0,w3,w2,w48,w4],[w0,w3,w9,w5,w1,w4],[w0,w2,w13,w5,w1,w4],[w0,w2,w7,w5,w1],[w0,w2,w7,w5,w1,w4],[w0,w2,w5,w10,w1,w4],[w0,w2,w5,w1,w39,w4],[w0,w9,w5,w1,w4],[w3,w2,w9,w1,w39,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 355) (nx := s34_x_6) (decHints s34_P 10640 [0xb11babab4babab4b,0x4bab4b7ab7ab1b1a,0xf70df1b1c0f11bab,0x51f41f50f61f7117,0x5171711b11b790f1,0x24e510e512e55b1e,0x4e533e564f2e5255,0xd1e3ad321e321e53,0xf2e323232324ad4a,0x3310331b3103190d,0xe30e0221313223c,0x310f31e0a6f0e34b,0x230210f010f03030,0x3201c01c31e03303,0x1532a0df2e323232,0x1fb31135354b4b31,0x3225b230e132131b,0x3e36044050050b36,0x60f362291f3e50df,0x3ad33fd3bd3220e3,0x5eb447756332620e,0xbb140e7414477454,0xb449b644001b114,0x433f2445005b21df,0x440081f0b40e3442,0x10f40b0044270df,0x1df0500e6040400b,0xe06ce05e52e05026,0xfb051e24e024e058,0x5650025251e0fb05,0xf0b0033002024e06,0xe0253e0550e05071,0x1156c05100105660,0x552e05006565002,0x20241e020e050e,0x6060603300d0f23f,0x3c0521151001056,0x50e055052e065650,0x55e0a1f2005053e0,0x3436306060303620,0xe13211377377311,0xf431151135355b23,0x24ce1df393005e1d,0x3050503b1f3024,0x303300e210f30203,0x34bd30040c410f0e,0x64453f63f42e343f,0x133223c3380f340b,0x10e35b23213902df,0x4b0e30e2ef1df313,0x2f3a1f22602df0e3,0x431e233242432323,0x2332323210f33242,0x83f93f1e373f3fd3,0x10380f1e3441f0c4,0x3c3c332253251053,0xf30312df353350e0,0x33e0323032f3b1,0x32320e5270df0603,0x630303360f32332,0x5757511e5361e306,0xe500e5251510e51,0x2f3e52b0e500e59b,0xf44af0b2e50b5e55,0xb40b4c1f980df42,0xb0b662e0b4640b4,0x3207702b0030b1e6,0x602021e02b32b323,0x27070710f0770060,0xc135e12e03038b26,0x100e10116363113,0x129e1d1f1106030e,0x2320e36316163e13,0x737231e123ca1df3,0x502df0e34b0e30e1,0xc3f3711733172f13,0x731b3f0c0c62f1e3,0x37a0f13133113113,0x3112e317710e71e1,0x5203055311322322,0xb33fc0e321121341,0xd66dc2e36eb5c5ce,0xddc1e363550dfdc4,0xe310e31b31362e34,0x2313132394f30300,0xdd3ddebddebec2e3,0xf5e3eb4b4beb2e3,0x7734bbe390f4b4b9,0x15005776b003006b,0xbebdbdc662112177,0x6b336b35c82f366e,0xb46fcd5c69b65c5c,0x6dcdd5ccddceb66e,0x6363177150056dc,0x2112cc1df66b0030,0xc65c3e6eb6623f66,0x4f6b63e3f6366dd5,0x530e623f2e633630,0x32112131b1500303,0xe39d1df63113111e,0x662e36336550df60,0x35c66eb3324f314f,0x9b0e692f661e3636,0x3773113400360e36,0x13111e3211211377,0xddab0e34e1df5c31,0x65c6dc314fdd5c5c,0x4b4bab4e3dd3eb33,0xfab5c1e3ab3eb3ab,0xe390e3ab9b6ab6a2,0x1313230a1df32320,0xe3df1df31310e323,0x5c05f0e324f33ab2,0xab4b4bab1e3f3f5c,0x5fab1e3ab6e3dd33,0x114b3e3abab4b4b1,0x61e19b61e13cae10,0x60031e09e1fd1df,0x136361e1201fe11e,0xad1df1e12b3ce101,0xe15e05e1611bd1df,0x15111e602fe1f1f1,0x16d1df0e160e12ae,0x4fe1b2f5e53559e,0xdf0e13be15113a3a,0x4fe16e56e12112d1,0x4c52200e2dc664d0,0x652252252b2f51e0,0x22022022010e0102,0x202200e50e2038f3,0xd5e24d0607d07d02,0x55d3e55b1e54d664,0x560e59b1df2e562e,0xe535524e510e512e,0xd4dc42d20e8c4222,0xd4b2628c2dc24642,0x6ebdbdbeb33dc664,0xa2a210b120b21a16,0x4d11f69b64d4da33,0x3450df450df5d1df,0x50df52f50df05366,0x141fcfc4d4d3305f,0x113660e36612124,0x1e0104e126e176e1,0x1e602fe11e05005,0x526f2e252351e052,0x103030220220252,0x3e2280df060010,0x2074f21e30e53e2,0x1be027e010e0102,0xf0e04b0e03c00201,0x21e012f037e020d5,0x10e0103ac385f5e,0xb20010c4f1ce027e,0x2fa4f1e0b4f31e05,0xe084f0021e08c00d,0x90f4b4b90f5e24b7,0x6c001b1c101b6c10,0x6c0303c6c3c6c00,0x11c13c220e36c06c,0xc4b20ff0f1c0e022,0x302032b5fa5f4b1,0xf01c0c5f1c000e30,0x3c2f3c23c2323284,0x1c101bac1030e20f,0xab9d8c9d009d001b,0xe4beb04b09d09d0,0xcf0f1c2211c18c22,0xc020e095fac31c3a,0x2f01c0c5f1c08c28,0x28c28c2000e4b001,0xb90f4b4b90f4b24b,0xec1ebab0eecebece,0xbec33eb1bec1eb1b,0x48f3fcfc3eb4b4be,0xe0fc1f22f022ff0f,0x4b4b90f85f33c2f0,0x2e31fc231fc2390f,0x330e4b2e31e4b34b,0x27e010e012e023e0,0x5b0201e28e030e0,0x30301e296f010e01,0xe1004b0e001f01e,0xe12ae15b0e150e10,0xe172e120e120e120,0xe12020e2f2020204,0xe5f125e1217ae171,0xdba671df66ae3f66,0xe34baa2330baeba,0x3a10b1fcfca0b0ba,0x3a0b0e3aa0ba31a1,0x3114bae150e100e1,0x16d0b0b6da33a5e1,0x3e12b1e13a3a04fe,0xe13ce160e15b8e16,0xb0b6d6b336b1e133,0x310130b30b5e16d0,0x3530e02500215132,0xb122363a0e230a30,0xb2323220e122121,0x26b333e2a50df6b2,0x1013a6b1e232a30e,0xb2f56b002121323,0xd0e20b04c4c05002,0x2112121b1226d666,0x7d28c2f5fa22330e,0xe20b0e20b1e26b22,0xe521010e31516d0,0xa223304305530303,0x30e1a21a1b10e363,0x40f40f6ba0ba2232,0x323a336b6b233233,0x161363151a36b332,0x4405606b0556b553,0xf0e66d6d220b0b0,0xb1b10b0bfa1df6d3,0xf70f22a33a211211,0x20b0b26b6b8c8c70,0x3a6d8c0b20b28c8c,0x610e31a10e3a3a36,0x2a0e360e3a332321,0x123aa11b133a320b,0xa2e3a0b2e313321a,0xe12be150e100e13,0x20206e120e120e12,0x12ae196f4e102020,0x50e100e11e31e121,0xe120e13ae15b0e1,0xf1e31e132e130e13,0x6e171e1f2f0b0bd4,0x11e31e131135e17,0xe0250021214b24b1,0x7c7c01bf5580df0,0x22121b11e2a33a26,0xdf6262fb2211216,0x258f2630e262e2a5,0xb15122626b0e268f,0x54b102f14bc81df4,0x55ed0d91df0ed0e,0xfaed32b3eda66044,0xf211b1b13322f81d,0xfbfb225b23c0e188,0xf40f9affb8af69b6,0xfbfb23323c366340,0xf40f3c3cd6f3c98f,0x50050e62626b6b40,0x21211e32601d1d0,0xe261e24b24b1010,0x1212206f2b8f1e23,0x262121215b22321b,0xe129b622e6f62232,0x164e123e19bbe154,0xe1626266260f6626,0x10111e6167e1f6fc,0xe15b3e1bbce1bb3e,0xb8f98f64e18b18b0,0x8b3e1ab99ab58fbd,0x18b0e14b0e18b0e1,0xb1ab99ab167e1a8f,0x1bb14bf1f16c1df4,0x8f0e5b4b14b1bb0e,0x8ffd06fd6fc6f117,0xa0f1c8fab4b4bab6,0x4bab1ab4b1aafab1,0x5e04c004c7e0ab4b,0x4c0059e010e01006,0xcd7d2627d27d28e0,0x501055bb5005cd66,0x50550558b1df056,0xe510e055600597f,0x49d05d41e05e5150,0xcdcf60df40404040,0xdc66cdcd66cd70fd,0x73dbec1df366ebeb,0x33a0a070b700b07a,0x505eb66ebcd66dba,0x2127171ecdbcdcd0,0x66adc66dc5cdc661,0x3afc1df30ba571df,0x48c1df0baebaa1aa,0xba0b7a7aecdba40b,0xaa9a0b1ea1b0ba0,0xa2e0101707bb0a0e,0x6a002a2bf20309f0,0x10bb1007001006b6,0x31e03006b0904031,0xa2b6b0e03007c06b,0x7371df04c0e02ba,0xf200b2e04c090e07,0xe64c4c0024c451d,0x101001007bf03f4c,0x40cafa002b30031,0xb004c91e06b7d0e,0x10e0bb447574c0e0,0x335540e91df04510,0x6b4640e024091df2,0x3113bb140e74133,0xb4033033446b4940,0x57a2b46b30306c46,0x405545547476447,0x6400240b1df24456,0x34311317714403f4,0x4906b4470f4400a3,0xf66a49d0b0409d40,0xa73a0d1df0e3471d,0xaa2ba1a1767bbaa7,0x4048c1df0ba69b6,0x7bba17a71ecdba2b,0x2ba13130b0b32b3a,0x7eb0eb0e03a2b0e3,0xdf206f8f07c5e070,0x612e0a33a27c341,0x6060401b110170e,0xc060b1e0070df61e,0xeb4475700606b007,0x40f91df040e54747,0xb34424191df24455,0x7414400d81dfa432,0x464001b114bb140e,0xb0540df46c1e4fb,0x40406b06c4fb404,0x1d1d1df2061e00e6,0xeb3e07070b330b2,0x1e00b0280df2e0eb,0x70010bb010b001d,0xe10606041011b006,0x1e1001010070e02,0xe02c1df0e030e05,0x1e1013e0160e06,0x1011017115e0d8f,0x6121221212701001,0xb100e15b2000e12e,0x1df220322072722b,0x24c1df2204b2203c,0x70e1270011faf101,0x10202202017f21,0x1717c6f121221212,0xeaf7177127f37f77,0xdf3eb6db0e6f3f88,0xaf66fba65a6363d1,0xe0fe8f0ba606060,0xa1e6a66a20b2a00b,0x201010e012e011e0,0x200fe0600fbfb00,0x9e02b1e01e65e28e,0xe02ce060e0fb2e02,0x65e28e020063e030,0x560602022e03001e,0x500656525251e030,0xb61e22e0200e52e0,0x51e06ce075002b62,0xe052e054e05e52e0,0x5d000e61e24e023,0xe5260ab1df2006,0x2562500560066066,0x57f47f1e06353652,0x260606b00b0212f0,0x110e02e62626b20b,0x1e02110110700700,0x40781df7c011011,0xc2e0223e0fb1df09,0x23e047f35e019f7,0x8f2007c0807c0302,0x41df541df7ca33a5,0xeb6db6337c667c64,0x9ba6060364d1df3,0xe69b0e62b65a506,0x50605336890df0af,0x5f59f6632b3600ba,0x2ba20b2a2ba00b08,0x11e0362b0e32b6a,0xe0500201010e012e,0x6037e024e060e060,0x32b32b5e28e023e0,0x122022101220220,0x4b2203c22881df21,0x200200221c1df220,0xe200e202029f226f,0x6e20e0202057f230,0xf49f7c33641df68f,0x538359f7c51f8839,0x6167676165506065,0xb636060e52616162,0x5565565656565662,0x7f67f3bfc7f65656,0x6a0b0ba1a0df95fc,0x11e07e6a0b0ba1e,0x30e0201010e012e,0x26e060e060e0501,0x60e030e02b0e020e,0x2b5e28e071e060e0,0x2b0302022e032b3,0x707b60df0770606,0x2b8b262323270707,0xe100111e02e132b3,0x60e050e030e0501,0x1e120111e01160e,0x60e060e030e02b0e,0x101010110121100,0x132b32b12121212,0x160602b030211010,0x612b131126f126f1,0x2b32b121212128b1,0x2b3002024e00b503,0x25252e0550fba00,0x50e05051e065650,0xe0b660e02500551e,0x3202306c0e06c00,0xe5fb6b302b389f0b,0xf79f504c54c69f00,0x56650e02b2f5c51d,0x284f099f4bf06b6,0x6b20b2fb0606b00b,0x30b00b1e60bfb262,0xe0ccf0b1e02024e0,0x5001e26e0fb06b61,0x65e0fb6b020e00e6,0xbccf001e61e22e02,0xfb060020e02be02,0x64e027e01e61e25e,0xfe075001e24e0200,0x50057e05e52e0500,0x110e01e24e023e0,0x211010e011070070,0x581df4c0110111e0,0xf5a1df00ee1df300,0xe04c0020e0406a1d,0x91e04bf04c93e021,0xb0804c04c02022e0,0xc0b0b551dfab200a,0xb66ab6651dfab4c4,0xccf0b4e02024e0a,0x89f0b020e060fb0b,0x26e0265e0fb0b3e0,0x1010010054e6005e,0x1e0dcf0b00330031,0xe040da1df0b1e077,0x95e05bf0b000b7d0,0x2f20b20b00b1e04c,0x121b1220b660b00f,0xa1df0b22330e2112,0x1df0b21101120209,0xb520b227d20b2ea,0x220b0e2020506bf,0xb220b20b0e24c00b,0xbe00b660b68bf0b0,0x600fbccf0020e02,0x20067e089f0027e,0x5b2002201e65e28e,0x10122022f1f10012,0x20802df30e204cf2,0x2ab22ba1dfecf0e,0x4c22020022cbf20,0x4b0e200e202099f2,0xb3f4ca9fab6e20e0,0xb880eab889bfab4c,0xe0bb3e01012e010a,0xe021e069e022e069,0x1e65e2068e0abf0,0xe05b5e024e010e01,0xf20e063e0412df30,0xbf066e20201fe0cb,0xb00e5652e6067e0b,0x202f6b204405fb06,0x9f2e5fba6b32b360,0xe5650d5c9f53d5b,0xb3e50b50d53d1e56,0xb3d3d6ba5f361df6,0x655fb6a6a8af6b6,0x7421df76b13d5506,0x26b165f16b20d16b,0xe50efb6b30b36606,0x5655656565656561,0x5f3d861dfd9f0d65,0x63dfb6b0b0b6b0db,0x6fb6b0b0b6bfbfb6,0xe677f0b9affb6fb,0x1503e7100e70b6fb,0x5b25515fe1df11e5,0x10171df0e530e5,0xb0550707700bb0e5,0x5055f8f050550558,0x7070707eb0770eb0,0xeb661b8b1b8b1b70,0x101e7100e7eb66eb,0xb0e50010251510e5,0x700271df0e560e5b,0xf050550558b05070,0x710f0770050509,0x8b1b8b1b70707007,0xfdc471df8b1b8b1b,0x17577552e1dc3a0d,0x55119b15155bb15,0xe5f61df0e530e5,0x50e151515515b0e5,0xb14b114b2e51bf4e,0x1212124141414114,0x175752e14b664b12,0x30e500e5051e1551,0x1551071df0e560e5,0x313111e533e51e15,0x2121212414131311,0x1551513e72e11e31,0xe530e50e011bb15,0x61df0e560e5a61df,0xe101551707701d,0x711050519f050550,0x2717171711960df1,0xdc8ddc1cf1212121,0x11bb1281df1220e1,0x1df47275b2d60df2,0xf961df343181df87,0x1df4b44b8dfbf4eb,0x1df13cf12e61dfc6,0x70e171d60df21148,0x1242429f2420cf42,0xd60df212127960df,0x177177171778f121,0xdba0ba05f8d8d2cf,0xe60663add1df3eba,0xf65a50ba677f0ba0,0xb0ba40b4a48f981d,0x11e5a66a0ba0e6a0,0x55251510e5157575,0x9f4060dfde5fb556,0xb40b4a4f0f060dfe,0xfb66fba0b0ba464f,0x5d3e52b1e50b1e6a,0x60e562e5cb1df2e5,0x3e530e532e56c6e5,0x470df5cf4760dffb,0xb464fb40b46b4c5f,0x60bfb66fb6b0b0b6,0x10e0775500e50b1e,0xe5b9f595001b58b5,0x40df56c40500e541,0x6c45569f50523f05,0x42b6f4246c406ca0,0xf464e81df1e036ca,0x5100105950df950d,0xe0656500211510f0,0xe020e05050e056c3,0x2b3006ca0020241,0xe5158b1355660606,0x9f531f5252252111,0x30500e531e540f5c,0x91df3c479f0e5353,0x5540f40f404043cb,0x291df023a88f3caa,0x130531f31f02f66,0x656500305211510,0xf2005050031e050e,0x606030a62055e087,0x1477477411433660,0x1145455b240e1421,0xf49400831df44115,0x3c30036c424244d9,0xf40330d8f4050545,0x36c00e26c3c0204b,0xf3c0046c46c46c30,0x442b343391dfa498,0x2c4fb644491df6cf,0xed1df3ebadba332c,0x60605659baa5a53a,0xdf77f0ba69b6aa2b,0x50ba0533780df780,0xfbcf0b0b6332b05a,0xb6a20b22ba4040c2,0x75100e5362b0e362,0x50e0251510e51075,0x56c0e050fb0e560e,0x5055005530030505,0x30023c03c40fb0,0x2bfb262323240404,0x1e52e050362b2b3,0xe052e01e5261df05,0xe3061e01e2ee02a,0x4b02df1b91df3c22,0x414871df45b23c21,0x4b2ce9f40e20bf41,0x232861df361df4b4,0x420cf43c33c2287f,0x25cf4220e32217f2,0x232326c3c3c99f24,0x8cf7cfd6f3c23c3c,0xf2c49cfacf4c3f33,0x11e530e2c3bcf461,0xe5251510e5157575,0x5fb0e500e500e530,0xe535532e5560df2e,0xf560df0a1df43fb5,0x2e3464fb4332b394,0x5a362b2b32bfb36,0x7a71a1df1050b1e,0xe0221a13a1df221,0x21e0fb6b2b6365a,0x60071f0b00fba02,0x2a4f0ecf5a1df006,0x60cafa00dcf0b00,0x5fa229a1df0b22fb,0xfb0b1e6fbafb262f,0x1df2a1df071f00fb,0x6fb228f4a1df2072,0xf0060602021e0fb6,0x602d2f0ba1df6a1d,0x1e7100e7fb262fb0,0x1030e5251510e510,0x7070dbf0e560e500,0x5530558b0557070,0xbf0550b0552b0553,0x7070070076c07705,0x32b32b8b30b2e370,0xb52b535358b51e7,0xb30b2e39e7061df5,0x1175752e132b32b8,0x500e530e5051e155,0x8b511f51df0e560e,0x530e5351e1551155,0x16bf0e50b0e52b0e,0x24141413113c13c1,0x8b132b32b1212121,0xf50b52b535311515,0xb13113c13c11e51d,0xb131313138b10b12,0x774774110e432b32,0x45455b240e142114,0x3bf33464411511,0xf9f8c025d445d424,0x9047f40545640504,0xd49d0e29d8c02004,0x1dfabab00484ab49,0x442b1dfab440b41b,0x334311317710e466,0x6447757745450b,0x40505450b4470f44,0x20e400b09d404906,0x43b1df0b400d4f24,0x1211b1b10b0b4664,0x511650b50b330b21,0xc8cdc70f2260b611,0x260b05050b50b0bd,0xb240408c8c20b0b,0x40b660b220b8c0b2,0x14d02df188224b4b,0xdf41414fbf45b282,0x267f83438e9f4731,0x4828c2eb1df8c82e,0x7f2425cf425d45d2,0x9d8c8c224b44b225,0xfab4b28ab28c28c2,0x845b1dfab462f4fc,0x554150ab88ab4ab,0x51e0656525656641,0x460404029d05d405,0x1df660e2f2602640,0xf200e606606607b,0x56102e626270f27,0x53650e6225562551,0xb1df8cf9f8c1e063,0xf05d006008c28c0e,0x8c20e5606070f070,0xbb1df0e626628c2,0x60052e600e606606,0x6006060602023e05,0x16162210767610e0,0x1df1e06636365622,0xb02d5f01c1dffb,0x26226b20b260606b,0x5e027e01e60af662,0x102012e012e06003,0xe060e030e050e010,0xb32b5e28e021e050,0x3001e101001e132,0xe01e150111e0115e,0x60e060e050e030,0x1201010101101211,0x1e11e361212212,0x62e0d91df001e101,0x1e150111e0111e0,0x60e030e05c1df0e,0x16c1df20110050e,0x1212120101010101,0xe91df002ae01e612,0xe010102012e016e0,0x60e0601050e0bb0,0xae01e65e279e071e,0x12e062e0f91df002,0x1df0e010102012e0,0x1050e060e030e07c,0xeb5a1e65e28e0700,0xb8b8b1b1e70a5eb0,0xba81f0b0bd81dfa1,0xb2a12e717eb0b0be,0xa30b1a0e721b1a1e,0xba8e7eb1e7bbeb2b,0xbebaeb1b0b1ba1b0,0x95d40df1e7eb0ba0,0xb8b8b1b0d40df590,0x3f903f6b0b0b6b1,0x3e710e7177bf03f9,0x21b18b1921b8e7dd,0x1b0e7bb930b391eb,0xb1b1b91b1b8b1b0b,0xb03f998c1df0b8,0xe012e097fee014e,0x70020101de071e01,0xb8ba921df0e060e0,0x6ba6ba8b1b8b1ba1,0xe010e0103fe014e0,0xe030e020101de071,0xb8b1b8b1b700baf0,0xd6cd6cd8b1b661b1,0x3f005a70e07046fc,0x23f006ca02021052,0xbf0607b1df600d0f,0x76c077077107710a,0x277076c077007700,0xc1dfa0e0221a18b2,0xb8b22621df6b1e6a,0xc1dfa8b2628ba228,0xf06c1e004f6b1e6b,0x7070060602020d0,0x1df28b8b27070707,0xe08b262521df669c,0x6060202105600561,0x77107710e060060,0x770770707079d077,0x36ac1df622161622,0x6228b28b20e06636,0xe6eb2e6dc1df6622,0x71ecdb6db6605051,0xc1dfa63e5f636671,0xdfa60600b0b6060a,0xdc1df0e62b363bc1,0x623f66121269b0e6,0x4b5a18b8b123f1e,0x3f81dfa31130a54b,0xb114b0b0b4ba91f3,0x3114b14b117a1174,0x1231e1234b10b1a1,0x1135b4b2ba33230e,0x14b3a34ba1313113,0x5252502e152e152e,0x9fe1902df1e1252,0x30e130e122e13113,0x318b8b11e31130e1,0x6d1e303530353311,0x3116d6d0b0bfa1df,0x131317311730e131,0x3112311238b110b1,0xe13e323113113131,0xd1e302e156e13e30,0x31130bfe16d0b0b6,0x20e130e130e122e1,0x2e102e100e11e311,0x11e08b1df3e02e10,0x11b00fe15b9e171e,0xe11b0e130e11b2e,0xdff80dfec1df116,0x1df02e156e182ff8,0x70df0b1df2bf3309,0x171e1451dfd70dfd,0xb1e175e171e15b9e,0x11b0e120e1bb6e11,0xd70df30d1df1160e,0x2e152e11b1e17113,0xdf33f1d1df191df0,0x171e1eb4b4beb341,0x1b8e171174e15b9e,0xe1bb0e130e11b2e1,0x5211eb4b4beb1120,0x2552025522112511,0x1df523552255025b,0x720e12121122529b,0x228b18b1a1317211,0x1212112112112211,0x3a3a75f0e260e21e,0xb103e15126f109e1,0x20ab1df20322022,0x120e126e1208fe12,0x634d1df1120e120e,0x5025522121515213,0x2112552552525025,0xb18b17211720e121,0x112211228b116118,0xe230e21121121212,0x665d1df4d0e154f0,0x202e15106e14d4d,0x7fe1c4f4e1020202,0xe120e120e122e120,0xe10114d664d1120,0x6030e03100332e0,0x131202fe1a02df11,0x6160e130e11e6113,0xa301132110011661,0x300a003535b3c005,0xbb1df60033212df,0xb0e13c13c11bbf06,0xb161a113117a1178,0x2112112112211228,0xd1dfa0e1f6f1213c,0x130e63a18f6b1e67,0x5102e12b154e154e,0xdf252cb1df523532,0x6fe1b02df1e1c51,0x20e13c2e13c2e13c,0xdf1160e1cd1df0e1,0x1121001331f3ed1,0x6006060600560056,0xc02df8c0f1df1100,0xb1761176118c18c1,0x2211226116118b18,0x1df6112112121211,0x2f2e60e16636367d,0x52502e152e152e19,0xfe1d02df1e125252,0x130e18d1df2e160a,0x50df1e61120e160e,0xdf506050e363664,0xc3f1df6633052f37,0xdb66ebfcfc112dff,0xe612126fc1b11b1,0x610b0b61617d1dfa,0x7713660e34e633a1,0x8f03e1df5a31131,0xfa43f33391dfa0a5,0x711551df6b6b1b1d,0x73111e70e1a60df1,0x7a60df177310e717,0x1311311231123771,0xe1a8f131c60df31,0x34f6b6a66b2e1dfa,0xf11b00f10e713a3a,0xf971dfb7f1b11f1d,0x91dfd21df56f7e1d,0x11441df53f9e1df4,0xf17ab1771100f17,0x1b11b11b11b77170,0x5fa3fbe1df0e1df1,0xf1df11b00f10e712,0x9095a71dfb7f1b12,0xfae1df6cf0e21df5,0xb92b1dfab541df63,0xf1711651dfabab9a,0xf1774b111e70e100,0xb4b110e711771700,0x11b1121b1121b77a,0xf111b1b111b1b11b,0x93f7f392e1df1e1d,0xab98e1dfab0e135f,0xecdbdbeca2fabab9,0x46db61cffc3f1df,0xc10e3ececeb3eb04,0xec7db710c17db71e,0xebebab4b4babdb33,0x2e1dfadbabab1212,0x33a1a10b0bdb10b1,0x9b6ab68e1dfabdba,0xe024e03990e399ab,0x10130302026e033,0x2001d08070010170,0x1df01d1e3b8f2101,0x1df1d1010e01016e,0x31d661d69e1dfae,0xdf656565090de1df,0xb2b532b5364f5312,0x3655655065506552,0xa6fe7f602dfce1df,0x10b70b10b2b332b3,0xb21df0b60b60b70b,0x363310b2310b22e3,0x361e2b332b2b0b3,0xe00e53362b2b332b,0x302b2b074f26021,0xe06006005600562b,0x201f0702dfde1df0,0x600761076102b030,0x2162216223232600,0xb2b332b2be6f6266,0x28e0332b332b532,0x15e023e065e00b0,0xe010201e23e010e,0xb01e652e09b01e21,0x38b8b31e70050e02,0xb590950b2b332b,0x1e70b0b993b1df0b,0xe710e712e72b77ec,0x393310b231922e35,0xb132b2b332b2b0b3,0x18b8b10e7332b332,0xb50b2b332b3113,0xc118bf2e0b00b50b,0x170b112b1311fc1f,0x12b30b110b1170b1,0x3113112311232b13,0x2b232b2b332b2b11,0x10b330b8e1332b33,0xb05fe11e0b02e15,0xb22e19b2e10b5e1,0x1e01120e12b130b3,0x2b2b038f2412df02,0xfee1df006062b030,0x602b0302b4f0802d,0xdf2623232e60df0,0xe10101e132b32be6,0xb1f1e03e101102,0x8b5e1bb5e11e0f9f,0xe18b0e180e18b0e1,0xdf7e10f1df7e1bb0,0x3f1df2e11f1df2f1,0xdf31e02df1314f88,0x1df871df771dfc60,0x72c21df86fe1f2bf,0xdf73f338cf7cf711,0x123a9fccccfcf641,0x31137a60df0e1231,0x37c8f131c60df311,0xcc8f1df4f1df0e17,0x771144f55f4bcc4b,0x19f1dfaf1df77113,0x11b3cc3cf1df7177,0xb71dfb7f1b1f02df,0x71717daf66f002df,0x9f83f202df9cf27f,0xf100f11b1b7f1b3,0xf1df7ab711b11b70,0x1df745fe4f402df5,0xb1012df11b71719f,0xf929fbfc71dfb7f1,0xcf37f71717207f76,0xdfab49f93f302dfa,0x1b9bfabab9ab95b1,0xb00f1121b115bab2,0x1b1b11b11b700f1b,0xfab111b1b11b7fab,0x8f1df6f1df74b7aa,0xdf70e17af93f4f39,0xab4b0e7117171af1,0xbab9ab9102dfab11,0xc3fc112dffc315fa,0x981dfeafdbdb2cff,0xf2e8f42f0c20ce9f,0xcab4b4bab59f33bc,0x2e31fc2310c230ee,0xdf7f1dfab4b34bab,0xdf1dbd3f0c1db8f1,0x4b102dfabdb33cf1,0xe4b2e30e4babab4b,0x22512df2002330,0xe2020223220202,0x2e21220103e21e02,0x2010ff1df21e306f,0xf88202df302df12,0x702df21e32321d5,0xdf3cf5b5b0204b22,0x2df087ffaf011481,0xeb1df8032fa1f51,0x2dfbb0e1bb1cbf08,0x181c02df81d1f1a0,0x2df172f1e02dff1f,0x2df1c0f81f02df01,0x512df20e024f8811,0x1e2023e01001ae0,0x212df30062e23e02,0x601e3037e05b5e0,30]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_7 : 181 = s34_d_7.length := by decide +kernel
def s34_d_8:=[[w20,w0,w3,w2,w1,w4],[w26,w0,w3,w2,w1,w4],[w43,w0,w3,w2,w1,w4],[w25,w0,w2,w1,w4],[w54,w0,w3,w2,w1,w4],[w17,w0,w3,w2,w1,w4],[w49,w0,w3,w2,w1,w4],[w41,w0,w3,w2,w1,w4],[w33,w0,w3,w2,w1,w4],[w18,w0,w3,w2,w1,w4],[w16,w0,w3,w2,w1,w4],[w8,w0,w3,w2,w1,w4],[w23,w0,w3,w2,w1,w4],[w0,w3,w52,w2,w1,w4],[w0,w3,w2,w9,w1,w4],[w0,w3,w2,w5,w1,w4],[w0,w3,w2,w10,w1,w4],[w0,w3,w2,w1,w39,w4],[w0,w3,w2,w1,w178,w4],[w0,w3,w2,w1,w151,w4],[w0,w2,w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 181) (nx := s34_x_7) (decHints s34_P 1475 [0x7572b2b5521df2b5,0x2b5441df32b5bb2b,0x59b2b2b52b2b35b3,0x510f560f59bf2b2b,0xb32b5351f591f71f,0x1f3fd50b52bbd2b2,0x10f2b361f10fd0f8,0xc0f0b0b10f2b2b33,0x2b2b32b50f30b2e3,0xb3faf2b2b33e60df,0x2b7372b2b3baf2b2,0xb32b3641df32b3bb,0x93fa1fdd9b1e2b35,0x2b332b373fb1f3dd,0x83fddc1f32f31e9b,0x9b2e31e9b2b332b3,0xb59b0e2b32b2b9b3,0xf1bb17171bb15b5,0xbf22b12b2d1f15ba,0x169f29b19b2a3f13,0xb5b2a0f15b511521,0x2e4f5251f5b3f255,0x8b115b15b11f7f25,0x21212128b18b18b1,0xb1ebb73f4d4df4f1,0x72f1e5b5ebb5bbb5,0xf90fd3fc3f61ff3f,0xf90fe3f5e5b62f90,0x1731df3d1f183f90,0xb17171bb178f342f,0x304f15b5b32b2b1b,0x8b8b1541df39b19b,0x15f92f3314f31131,0x115b15b11a2f6d6d,0x2b15b38b18b18b13,0x4f82f1315b32b5b3,0x831df4ba3f136d32,0x7171bb19af4b52f1,0x2b4b04f15b9b1bb1,0xb10e5b341df4b2b1,0xf5b5b186f15b18b8,0x11e9b76f50fe1f08,0x15b15b135f5b25f1,0x15b5b9b19b18b18b,0xe5b9b15b5b82f15b,0x9f01e70bb701e9b0,0xbf0772b0775b0773,0x707019f0779b0771,0x7af5050505057bb0,0x707bb077045f050,0xb1b8b1b8b1b70707,0x793fcdcd34f8b1b8,0x9f3e78af0e70bf0e,0x79b0e7bb775b0e74,0x1b8b8b1b1e709f0e,0x3f02f44f2b2b65f,0x2b4e7bb1e7f1f03f,0x1b8b2b2b1b1e7bb7,0x2b03f2b18f8b1b8b,0xf3e768f0e7e8f0e7,0xf0e72b0e75b0e759,0xb8b1bbb2e7bb77f8,0xbb2fc0f54f28f1b8,0xb7e7bb77bb1e71e9,0x2b05e9b8b1b8b1bb,0x25b0bb07070bb02b,0x12fe0f5b242f067f,0x69b09b675f0521df,0x60df0e0b60df0eaf,0x2fe0f26f02026f2b,0x6085f62bbd2b2b01,0x2c3f0b5f95f096f0,0x2b2b2f06044f02b0,0x62b84f76f26292f2,0xb07070bb09b9b02b,0x5b252f079f25b0b,0xf51df2be5fc4f75f,0xaf921dfa6fd5f2b0,0x45f0f2f009b01f6c,0x2fa4f0f7f2d4f020,0x69b001f696f0fd0d,0x262f0f5fb4f09b9b,0x2f29b060f1f0b6f0,0x9b669b9b262a2f2e,0x6c757a8fbb52b2b5,0xcd1f599fc8f5b5bb,0xe6f5a5f12fe0f5b3,0x6c558fc6f9b59bfb,0xc5aaf3c56c6c5b8f,0xf2b52b621df2b3c3,0xfa4f5fbf6f512fe0,0x2f6c721df06f3cd2,0x65f6c2b2b6c6c3c7,0xf2b2b3c28ffbfb6c,0x421df08ffbfb3c14,0xbb59b9b52b0efb2b,0xf56bf65b5bb67576,0x62b52b6e6f55b6a3,0xf527f659b01f648f,0x6f56e4f537f6567a,0x69b59b9b685f656f,0xd3f9d17fdaf8c01f,0x669b02f9d07f9d8c,0x669b15f8cd8f8c9b,0x70707bb09b669b9b,0x60f0b8f02027bb0,0x770770f2f06027f6,0xe707bb070707bb0,0xf29f0e7005f7705b,0x7f77043f2b0e7047,0x628b28b2709b7705,0x10011a1f662bf8b2,0x5b05b0a0f15b5b21,0x91f71f77f0aaf5b,0x61df11d4f06037f6,0x1bb15b15b1d9f5b0,0xb1618b18b171bb17,0x215b21212a0f5b18,0x53f2b189f4bf86f1,0x9b69b15bf642f12b,0x7bb1b1f667bf52f1,0x5b1061df15bbb11e,0x6f64f7717188f75b,0xbabdaf95f81fa9f0,0x71bb5b715b71b4fa,0xbb177bb177bb1771,0x5b15b75b177bb177,0x1df725f15b15b5b1,0x651df0e712b77145,0xf719b9b0e71551df,0x4f2bfec32fabab8b,0xd6ffcf4f7bffcec3,0x38f33f0bbbf0be6f,0xb84f2b2b421df75f,0xe3fecb9f8bfec1e9,0x55fbb0b70bbbecfc,0xfc1e9b18f2b2bec7,0x46f5b0be51df0b5b,0x4e9b24f2b2bfc04f,0x21e02b2b0e9b2e2b,0x621df2b0b3f277f0,0x62ba5f02b02b32b,0x302f3f0c9fa9f006,0x60702b070bb02b0,0x2b02b05b2323254f,0x30e2b3e1f26256f2,0x9b2b2b0abf2b32b,0xb332b38b8b31e72b,0x2e7c21df7b21df72,0x6f0b0b07fc5f7f0f,0xe38e72b0e7bb1e7b,0x8b30b366f2e75b71,0xc51df732b32b72b7,0x11318b8b1779b0e7,0x2bd21df2b2b332b3,0xc2f2b2b12b1e21df,0x1e2f0b0bd8f94f2b,0x1bb12b13115b15b1,0xb5b38b10b1712b17,0x13132b5b12b12b32,0xb1cbf2b32b30e2b3,0xbd9f5b5b2b19b2b2,0x721df74f7798f0e5,0xabab17fb5fd0fc9f,0x35f6e5bbb5b5bf5f,0x1df361df763f7dbf,0xababb9f741fab726,0xc1f]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
def s34_x_8 := toC16 s34_d_8
theorem s34_n_8 : 21 = s34_d_8.length := rfl
def s34_d_9:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_9 : LevelN true s34_T 9 s34_d_9 := levelStep_fast (nl := 21) (nx := s34_x_8) (decHints s34_P 42 [0x1f53f5bbbfd43fbb,0xf81f41f83f91f5b6,0x1f63f5bd0f9b9b33,0xfbb93fbb5b50fbbb,0xa1f5b71fbb9bbb60,0x73fbd5b9b5bc0f5b,0x51f9b9b]) s34_cfg s34_l_8 s34_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 10 := lowSearch s34_B s34_l_9 (by decide +kernel)

def s35_T : Nat := 2013390096563240864
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3689348814741910323,7,[3,2,0,4],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s35_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s35_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (6148914691236517205,5,[2,3,4,1],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (5787213827046133840,4,[3,4,1],false) := mkSlice (w := 4) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (3689292520605548544,4,[2,3,0],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (6148820867675914240,3,[2,3,1],false) := mkSlice (w := 16) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s35_B s9_B s9_L (by decide +kernel)
def s35_Z : List SliceD := [(3689348814741910323,7,[3,2,0,4],false),(14757395258967641292,7,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,5,[2,3,4,1],false),(3472328296227680304,5,[0,3,4],false),(2459565876494606882,4,[2,3,4],false),(18374966859414961920,4,[4,2,1,0],true),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(5787213827046133840,4,[3,4,1],false),(13889313184910721216,4,[0,3,4],false),(3689292520605548544,4,[2,3,0],false),(14757170082422194176,4,[0,2,3],false),(6148820867675914240,3,[2,3,1],false),(18374686483949813760,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(2,[]),(7,[]),(5,[]),(3,[]),(10,[]),(15,[]),(8,[]),(0,[]),(14,[]),(1,[]),(9,[]),(12,[]),(5,[(0,1,2)]),(6,[(0,0,2)]),(5,[(3,1,2)]),(13,[]),(6,[(0,1,2)]),(2,[(0,2,3)]),(3,[(0,2,3)]),(2,[(3,2,3)]),(11,[]),(5,[(3,0,1)]),(5,[(3,0,2)]),(5,[(2,1,2)]),(3,[(3,0,3)]),(6,[(0,0,1)]),(8,[(2,0,1)]),(10,[(3,0,1)]),(0,[(0,0,3)]),(10,[(2,0,1)]),(2,[(2,2,3)]),(2,[(1,2,3)]),(3,[(3,2,3)]),(9,[(0,0,2)]),(0,[(3,0,3),(3,4,2)]),(1,[(0,1,3),(3,4,2)]),(5,[(0,1,2),(3,0,2)]),(3,[(3,0,3),(3,4,2)]),(0,[(3,0,3)]),(6,[(3,1,2)]),(8,[(0,0,2)]),(10,[(0,0,1)]),(14,[(2,0,1)]),(1,[(0,1,2),(3,4,3)]),(0,[(0,0,2)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(5,[(1,1,2)]),(0,[(3,0,3),(1,4,2)]),(2,[(1,2,3),(0,2,3)]),(5,[(3,0,2),(3,3,1)]),(0,[(0,2,3),(3,4,0),(3,5,1)]),(1,[(0,2,3)]),(1,[(3,2,3)]),(9,[(0,1,2)]),(9,[(2,0,1)]),(0,[(2,2,0),(3,4,3)]),(1,[(0,1,2),(0,4,3)]),(1,[(3,2,3),(1,4,0)]),(5,[(1,1,2),(0,1,2)]),(1,[(0,1,3)]),(0,[(0,2,3),(3,4,0)]),(0,[(3,0,3),(0,0,3)]),(1,[(0,1,3),(1,4,2)]),(1,[(0,2,3),(0,1,3)]),(1,[(3,2,3),(3,4,1)]),(5,[(3,0,1),(3,3,2)]),(0,[(0,2,3)]),(0,[(3,0,2)]),(3,[(3,0,2)]),(6,[(3,0,2)]),(0,[(0,0,3),(0,2,4)]),(0,[(0,2,0),(3,4,3)]),(1,[(3,2,3),(0,2,3)]),(2,[(3,2,3),(1,4,0)]),(5,[(0,1,2),(3,0,1)]),(5,[(2,1,2),(0,1,2)]),(5,[(3,1,2),(0,1,2)]),(3,[(0,0,3)]),(3,[(2,2,3)]),(10,[(1,0,1)]),(0,[(0,0,3),(0,0,2)]),(1,[(2,1,2),(0,1,2)]),(1,[(2,1,2),(0,1,3)]),(1,[(3,2,3),(3,4,0)]),(2,[(2,2,3),(3,2,3)]),(2,[(3,2,3),(0,2,3)]),(1,[(0,1,3),(1,4,2),(0,2,3)]),(1,[(2,1,2),(0,1,3),(3,5,2)]),(0,[(2,0,2)]),(0,[(3,2,3)]),(0,[(0,0,3),(2,0,2)]),(0,[(0,0,3),(3,2,4)]),(0,[(0,1,0),(0,4,3)]),(0,[(0,1,0),(3,4,3)]),(0,[(0,1,3),(3,4,0)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,0,3),(2,0,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(3,2,0),(3,4,3)]),(0,[(3,2,3),(3,4,0)]),(1,[(0,1,3),(2,4,2)]),(1,[(0,2,3),(2,1,4)]),(2,[(2,2,3),(0,2,3)]),(5,[(2,1,2),(3,0,2)]),(5,[(3,0,1),(0,3,2)]),(0,[(0,2,0),(3,4,3),(0,0,3)]),(0,[(3,0,3),(1,4,2),(0,5,1)]),(0,[(3,2,0),(3,4,3),(0,0,3)]),(0,[(0,0,1)]),(0,[(0,1,3)]),(9,[(0,0,1)]),(9,[(3,0,2)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,0,3),(0,1,4)]),(0,[(0,0,3),(3,2,3)]),(0,[(0,1,3),(0,4,0)]),(0,[(0,1,3),(1,4,0)]),(0,[(0,1,3),(2,4,0)]),(0,[(3,0,3),(0,0,1)]),(0,[(3,2,0),(3,4,1)]),(1,[(0,1,2),(1,0,4)]),(1,[(0,1,3),(1,0,4)]),(1,[(2,1,2),(3,4,3)]),(5,[(3,1,2),(1,3,0)]),(5,[(3,1,2),(3,0,1)]),(5,[(3,1,2),(3,3,0)]),(9,[(0,0,2),(3,3,1)]),(9,[(0,1,2),(2,0,3)]),(0,[(0,0,3),(3,2,4),(3,5,1)]),(0,[(0,1,0),(0,4,3),(3,4,3)]),(0,[(0,1,0),(0,4,3),(3,5,0)]),(0,[(0,1,0),(3,4,3),(0,0,3)]),(0,[(0,1,3),(0,4,0),(1,4,0)]),(0,[(0,1,3),(1,4,0),(0,0,3)]),(0,[(0,1,3),(3,4,0),(0,0,3)]),(0,[(3,2,0),(3,4,1),(0,0,3)]),(0,[(3,2,0),(3,4,1),(0,5,3)]),(0,[(3,2,0),(3,4,1),(3,0,3)]),(0,[(3,2,0),(3,4,1),(3,5,3)]),(2,[(0,3,2),(1,3,2),(3,4,5)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[7,10,11,13,14,21,22,25,27,28],[3,6,18,26,29])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [128,1024,2048,8192,16384,2097152,4194304,33554432,134217728,268435456]
def s35_QM : List Nat := [8,64,262144,67108864,536870912]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 144 144 31 10 5 32 36319351833633 1125899906842623 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,7,3,6,4,2,8,5,10,14,12,16,15,13,17],[18,20,25,23,11,22,27,26,28,29,36,31,24,37,35,9],[43,45,156,38,152,19,21,39,52,59,145,147,30,33,41,44],[65,144,148,149,153,40,46,48,49,50,51,53,68,146,150,155],[34,47,57,58,60,61,151,154,164,179,205,54,55,56,62,63],[64,66,67,78,166,170,175,177,182,197,210,42,69,70,73,74],[75,76,77,79,89,157,158,171,178,180,181,183,186,190,192,193],[199,202,209,215,217,81,83,84,85,86,87,88,90,103,107,159],[161,162,165,167,172,173,174,176,185,187,189,191,194,195,200,201],[204,206,207,208,213,214,218,219,220,227,32,71,72,80,82,91],[92,93,94,95,96,97,98,99,100,101,102,104,105,106,108,109],[110,160,163,168,169,184,188,196,198,203,211,212,216,221,223,225],[226,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],[126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141],[142,143,222,224]]
def s35_d_4:=[[w35,w78,w16,w0,w3],[w35,w239,w0,w3,w4],[w35,w22,w0,w3,w34],[w118,w16,w27,w3,w1],[w118,w79,w0,w3,w4],[w118,w164,w0,w3,w1],[w78,w320,w0,w3,w4],[w319,w0,w3,w2,w4],[w16,w27,w3,w1,w131],[w27,w0,w3,w10,w116],[w27,w3,w272,w1,w4],[w165,w0,w3,w1,w131],[w192,w90,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 24 [0xadc0c52b2227f7b4,0xfa26af81fa72f72f,0x8c62b0aa0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 13 = s35_d_4.length := rfl
def s35_d_5:=[[w155,w78,w0,w3,w2,w4],[w155,w27,w0,w3,w1,w4],[w35,w78,w0,w3,w34,w4],[w35,w78,w0,w3,w4],[w35,w18,w27,w3,w1,w4],[w35,w16,w27,w3,w1,w4],[w35,w16,w0,w3,w34,w1],[w35,w79,w0,w3,w1,w4],[w35,w79,w0,w3,w4],[w35,w164,w0,w3,w1,w4],[w35,w27,w253,w3,w1,w4],[w35,w165,w0,w3,w1,w4],[w35,w55,w0,w3,w1,w4],[w35,w22,w0,w3,w2,w4],[w118,w16,w0,w3,w2,w1],[w118,w27,w0,w3,w1,w4],[w26,w311,w82,w3,w1,w4],[w26,w79,w0,w3,w2,w4],[w26,w192,w0,w3,w1,w4],[w26,w192,w82,w3,w1,w4],[w26,w55,w0,w3,w1,w4],[w78,w16,w0,w3,w2,w1],[w78,w0,w3,w105,w2,w4],[w78,w0,w3,w34,w2,w10],[w317,w0,w3,w2,w1,w4],[w318,w0,w3,w2,w1,w4],[w159,w0,w3,w105,w2,w1],[w159,w0,w3,w2,w10,w1],[w329,w0,w3,w2,w1,w4],[w60,w0,w3,w127,w1,w4],[w331,w0,w3,w2,w1,w4],[w18,w27,w3,w34,w1,w4],[w101,w247,w0,w3,w1,w4],[w16,w27,w3,w34,w1],[w16,w27,w3,w2,w10,w1],[w16,w0,w3,w105,w2,w1],[w16,w0,w3,w2,w1,w131],[w236,w3,w2,w1,w4],[w37,w0,w3,w2,w10,w1],[w338,w0,w3,w2,w1,w4],[w239,w0,w3,w2,w1,w4],[w79,w55,w0,w3,w1,w4],[w79,w0,w3,w2,w10,w4],[w240,w55,w0,w3,w1,w4],[w240,w0,w3,w2,w1,w4],[w164,w0,w3,w2,w10,w1],[w27,w0,w3,w34,w10,w1],[w27,w0,w3,w1,w131,w4],[w27,w0,w3,w1,w116,w4],[w27,w63,w3,w2,w1,w4],[w27,w3,w34,w280,w1,w4],[w165,w0,w3,w2,w10,w1],[w246,w55,w0,w3,w1,w4],[w246,w0,w3,w2,w1,w4],[w247,w0,w3,w1,w4],[w55,w0,w3,w21,w1,w4],[w55,w0,w3,w34,w1,w4],[w55,w0,w3,w10,w1,w4],[w347,w0,w3,w10,w1,w4],[w348,w0,w3,w2,w1,w4],[w349,w0,w3,w2,w1,w4],[w90,w82,w3,w2,w1,w4],[w90,w3,w127,w2,w1,w4],[w22,w0,w3,w21,w2,w4],[w22,w0,w3,w34,w2],[w22,w0,w3,w34,w2,w1],[w0,w63,w3,w2,w10,w1],[w0,w364,w3,w34,w2,w4],[w0,w365,w3,w21,w2,w1],[w0,w3,w105,w2,w116,w4],[w0,w3,w21,w2,w48,w4],[w0,w3,w127,w2,w10,w1],[w0,w3,w381,w2,w1,w4],[w0,w3,w382,w2,w1,w4],[w0,w3,w269,w34,w1,w4],[w0,w3,w34,w2,w10,w116],[w0,w3,w34,w2,w1,w70],[w0,w3,w34,w2,w402,w4],[w0,w3,w2,w272,w1,w4],[w0,w3,w2,w10,w116],[w360,w3,w34,w2,w1,w4],[w82,w3,w21,w2,w1,w4],[w82,w3,w127,w2,w1,w4],[w82,w3,w2,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 13) (nx := s35_x_4) (decHints s35_P 757 [0x2f3f1b1b22c0cb0f,0xf227b14f7b51b0e0,0x7b14f7b14f442230,0xc00504227b27b6d2,0xf65583b249db4d59,0xb8b46d2db441c420,0x1c8b4668bdb44db8,0xf00500b4ddb1c4d,0xb0028b400b1cfc4,0xf70f4ddc0c65502,0xe02a9f0d8caa2712,0xd5b00b4a0da8d7d0,0xc0eb79f3b3b77193,0xb7c3d47f5b00b7,0xd4af00b403d47f5b,0xc0c27f7b7b87713,0xfd9f2c2c0aa6d99f,0x3b3bf3f281f81f17,0x77017f1af81f81f3,0xb16f63077021e2b0,0xfc9f6c6c0aa98f2e,0x3b3bf3f282f82f04,0xb2282f6c204fe9f0,0xb1beb0e10f007706,0x7701b1b11beb11,0xbc0f50cdcdc70fdc,0xdb00f4692b002b42,0xe95594900fdb00f,0x83b3b3e41e92b665,0xb3c2b3c2b3c2b428,0x5b5b775b213ba3c2,0xaa8c5c7718c1aa0d,0x7228c19c8c1340f,0x2030e03004040077,0xf72137f9093b4320,0x705c34f900770237,0x48b0b0fc5c34f007,0x775c72f13b3bdb8b,0xc16f4d40b07d972f,0x5c34f96007705afc,0x8c8c775c8c193bcc,0xaa55a2ba2283b98d,0xdd4d6a09c0a9d6,0xb0eb0e060200269d,0x5b8c3b9692b50b00,0x2b3afcc2b00b400e,0xfdb0e2b10f07700,0xb00f1e400fdb0e40,0xb055dbdb00fccdbd,0x8b80558b8b0b0408,0xb0b02af2b2b0b040,0x7005b5b0b0b9f5b5,0x7700910feb10f07,0xfb090b0eb62f69f0,0x7fb7fb33d47cfb77,0x90dc0c055389feb,0xdc2bbe9bbbb0b00b,0xb3c2b3c2b2b2e92b,0x558990c0e2b0c0e2,0x2b3c0e2b92b9dc96,0x3b57f57f320f0c3c,0xb00c0dc25b0e03b,0xb0eb010f1e2b0b0,0xfdf9f5d5d1ebb0b0,0xb0b00b0b0f2a0f2a,0x382f04f3b3b35bbb,0x2b7070030ebb7070,0xa0f022b00552b20e,0x3bfd0af92fa0f92f,0xb00b00552b2b002,0x2b70702bc0f20e2b,0xa0f92f92fa0f602b,0xe33b33b1e22efd9d,0xb020e2b0b00b0322,0x62f0b00b03bb0b00,0x1e221f5b21f4e5b3,0x322e35b35b]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 84 = s35_d_5.length := rfl
def s35_d_6:=[[w20,w18,w3,w2,w1,w4],[w20,w16,w3,w2,w1,w4],[w155,w0,w3,w34,w2,w1,w4],[w155,w0,w3,w2,w1,w4],[w35,w18,w0,w3,w2,w1,w4],[w35,w16,w0,w3,w2,w1,w4],[w35,w27,w0,w3,w1,w4],[w35,w0,w253,w3,w2,w1,w4],[w35,w0,w3,w21,w1,w4],[w35,w0,w3,w34,w1,w4],[w118,w0,w3,w2,w1,w4],[w26,w60,w0,w3,w2,w1,w4],[w26,w18,w0,w3,w2,w1,w4],[w26,w27,w0,w3,w2,w1,w4],[w26,w8,w0,w3,w2,w1,w4],[w26,w90,w0,w3,w2,w1,w4],[w26,w90,w3,w2,w1,w4],[w26,w0,w82,w3,w2,w1,w4],[w26,w0,w3,w21,w2,w1,w4],[w26,w0,w3,w127,w2,w1,w4],[w26,w0,w3,w2,w10,w1],[w26,w82,w3,w2,w1,w4],[w78,w0,w3,w34,w2,w1,w4],[w78,w0,w3,w2,w1,w4],[w159,w0,w3,w21,w2,w1,w4],[w159,w0,w3,w2,w1,w4],[w229,w0,w3,w21,w2,w1,w4],[w330,w0,w3,w34,w2,w1,w4],[w60,w0,w3,w2,w10,w1,w4],[w100,w0,w3,w2,w10,w1,w4],[w18,w27,w3,w2,w1,w4],[w18,w0,w3,w21,w2,w1,w4],[w18,w0,w3,w34,w2,w1,w4],[w18,w0,w3,w2,w10,w1,w4],[w101,w0,w3,w2,w1,w4],[w16,w27,w3,w2,w1,w4],[w16,w0,w3,w21,w2,w1,w4],[w16,w0,w3,w34,w2,w1],[w16,w0,w3,w2,w10,w1],[w37,w0,w3,w2,w1,w4],[w79,w0,w3,w2,w1,w4],[w164,w0,w3,w2,w1,w4],[w27,w0,w3,w34,w1,w4],[w27,w0,w3,w2,w10,w1,w4],[w165,w0,w3,w2,w1,w4],[w55,w0,w3,w2,w1,w4],[w55,w0,w3,w1,w4],[w111,w0,w3,w2,w10,w1,w4],[w8,w0,w3,w2,w10,w1,w4],[w8,w3,w2,w1,w39,w4],[w90,w3,w2,w1,w4],[w22,w0,w3,w2,w1,w4],[w22,w0,w3,w2,w4],[w23,w3,w2,w1,w39,w4],[w0,w63,w3,w2,w1,w4],[w0,w3,w105,w21,w2,w1,w4],[w0,w3,w105,w34,w2,w1,w4],[w0,w3,w105,w2,w10,w1,w4],[w0,w3,w105,w2,w1,w4],[w0,w3,w21,w2,w278,w1,w4],[w0,w3,w21,w2,w10,w1,w4],[w0,w3,w21,w2,w1,w39,w4],[w0,w3,w127,w2,w1,w4],[w0,w3,w269,w2,w1,w4],[w0,w3,w34,w2,w280,w1,w4],[w0,w3,w34,w2,w10,w1],[w0,w3,w34,w2,w1,w39,w4],[w0,w3,w34,w2,w1,w116,w4],[w0,w3,w2,w1,w131,w4],[w0,w3,w2,w1,w56],[w0,w3,w2,w1,w56,w4],[w0,w3,w2,w1,w48,w4],[w0,w3,w2,w1,w404,w4],[w0,w3,w2,w1,w70,w4],[w0,w3,w2,w1,w406,w4],[w0,w3,w2,w1,w116,w4],[w0,w3,w2,w48,w4],[w82,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 84) (nx := s35_x_5) (decHints s35_P 2784 [0x410e0110e0f2f01,0x402014e011cb210,0x3243202030e03004,0x410e0110e026f01,0x4010924e0118810,0x4720020020e02004,0xa524b548af91e21e,0x9f24f1b24f1ba6b,0xe0316d321b21bbc,0xb3001e3773003113,0xfc1beb24f1b20e31,0xe31e22e31b33e1b,0xc65abab503700142,0x90438b70f7d8b447,0xbab5e2f802700103,0x48d1c4a2f340f65a,0xc30f470f221c70f4,0x5db040e0c0f40e07,0x40e546605ffc6600,0x40e5459d49cb0f0e,0xddb5db0e58d47d0e,0xf8b4030b01034d4,0x70f6467c5abab53c,0xf566066553e3438b,0xf55c3f5530e454c3,0xe625252e3535cdc3,0x20e5220e54423220,0x4d3f520e826620e8,0xf55d3f5530f21e45,0x520e520e5255cdd3,0x1e2660d220f0e20e,0x2001e27720021001,0xa5c07fa26638668a,0x2a07f3eab2f2a44f,0x1003408e2a2a2e2a,0x3b4b4b3ba4f60770,0x3b03701091e1beb8,0x6fc6fd0f1b3b4b4b,0x770101355f133d3c,0x1b54f33b94b96fc0,0x37010cb1b1bbc1b,0x93b6fb6f93b94b99,0x94b99fb3733f0f10,0xf0f33fbfb9e3f93b,0x343fbfb1e3771e30,0xbfb9e3f92393365f,0x2e3fb3fbe3febebf,0xb01f0f0320e31e2,0x3bed90f90fed5b03,0x8f33d1b64f3b4b4b,0xb4b3b6b2d53ab344,0x5f58f31bbc19f4b3,0x83f6b3361b371f36,0x31bbcd6f4b3b4b3b,0x83f3a3b5e3e5f5b3,0x1f52f52f51f33083,0x1e252f51f52f51f5,0x1f0f3382e351f33b,0x2f3001e30b0b3003,0xfede5f20e358f36,0xfed67f77fed90f9,0xe22e3ed33d90fed9,0x8686354b4b520e31,0x2cf5fa6f2c7b2c7b,0x4f20f6d91f7b7b2c,0x72c772c007b10018,0x1f8850f6628007b7,0xc7b0c2c7b6836a9,0xba6f7b7b74f50f0c,0x7b22c20e7bf5f0e7,0xf7b27b20e7b2c2c,0x550f50f0d27b27b5,0xc1b6c1b66b85abab,0xf26c6b1b1bbc96f6,0x6c001b10016b6ba1,0x61b663001b776c77,0x6c1baa1f661b336b,0xb96f1b1b6beb1beb,0xc1b21b21e1bbc0e1,0x26c6b1b26b21b1b6,0xbab51e6bc2f1b1b2,0x408b08f6b453f15a,0x4b58b8b4bb0b00b0,0x401c4f7f28f9154b,0xb3b2b2b42b0b00b0,0x1aa85b40403b4b4,0xb4b4b3b1ea70705b,0x76f76ff1f9163fa3,0x1025b25b0b020220,0x43f010e0662e0500,0x40012132e0110e0,0x1f7d47070707040e,0x53f610105abab54b,0xb8b4bb7070108b44,0xe1f07af054b4b548,0xbb1f108b482b35f6,0x4b3b2b2b42b70702,0xf1f8101045fa3b4b,0x5b7020221066f66f,0x41f0e10021cb25b2,0xf0e6440041f3e700,0x73e1083011d7f4c4,0x1e41120e1214141f,0x241fcb1e7272741f,0x50010cbcb447cb27,0x110e010993e062e0,0xe04000e181122e0,0x8d47700770070704,0xabab59d2f44c1f94,0x101c475fa5f90905,0xf6b1c1c4bb707044,0x92b9552b0e8e0f88,0xf992b96641616155,0x12b11c3b3e485f73,0xc72b42b44c1f4414,0x2e42b43b73c72b73,0x74fe0f883c2b3c2b,0xb95b9a3b5b8830f4,0x93391312125f5ba3,0xd2fd8f3b5b95b3b9,0xf5b5c5b22121215b,0xb3b721f727275b21,0xfe0f21f5b23b25b5,0xe70090e1002188b2,0x1009339046640093,0x40e121124142f75e,0x742f27242f42f71e,0xe9d1f440e727279,0xe08b3e7008b1001,0xf8803f1100d4f664,0x8b3e47118b72e1e7,0xe47978b0e78b0e7,0x9100154f13f9cb0f,0x903f0660e093e700,0x47111c74e10e9393,0xe790e7971c71c3e,0x440e5669f4f449d4,0x540e8442080800e5,0x1f404015f00e5445,0x5002f50c1f90e4b,0x590e502f502f502f,0xb9923f66fc33f90e,0xf813f203f1213b94,0xa7070acd2f01aaf4,0x7094e023f44f690e,0x1661a7f3392e0709,0xb040e041e01c3e0,0x25f4940f490900b0,0x12e0700b700b4e09,0x8b3e0b7f88e1f166,0xb00b00b41e046e0,0x35f47c453f0b00b0,0x7c440e00b3e04cc4,0x5e0e4fccccc7fd4f,0x45f0b2e00bce029f,0xcb03b94b9d0fcccc,0x72232f21232f9d1f,0x13b94b99232f232f,0x20210b3f9d1f8010,0xe011092b3f2b3f70,0x30e0404021f2f010,0x20030e0bd0030e0,0x2fe120230104432,0xfb370e3fbfb775e4,0x2e4334771e2fb0e7,0x7091e022e0392932,0x3100b4f6690e0709,0x23e09f6f1e090018,0xb21e00b00b02009,0xc75f90200b0b1e0,0x92e02e973f0ca2f,0xe090e05e9009090e,0xb1e095e090f6f4,0x85f990e090e00b0e,0xe0cb012101101e9,0x20e03b002020404,0x2e080010420e021e,0x43fe6f1e0e6f0e02,0xb700b1e0200200,0x133194f66e1f0e07,0xe00b0200b00b0e0,0x5cbf1febcb0b0e02,0xac86fecaecaab5ab,0x4b5a1f6b27b281ea,0xeaace8fecaeca4b5,0xb4b3b91f95f1b231,0xa2aec22aacc8f4b3,0xceca6b22c2f50f62,0xc70a0e0f6b0101a5,0xea86faa7ec70a07e,0x20eaeca2a21eaac0,0xba1f7b91f226ba2a,0xb0404439f6b6b221,0xbbbab5ab54bb0b00,0xca8f4b3b4b3b461b,0xf8686a2a2aab525a,0x3bb4bb70706b26c2,0xbeb71f1b434ab335,0xf701b0a4f1b01011,0x1b1b771f701b0771,0x1b31e1bbc0e1bd6f,0x36336b221b71f1b3,0x83f1b6b331b66a63,0xb2e040048e00e6b,0x40e040e070b1e07,0xf6116000b0200b03,0x49f4b5f3397f8893,0x2b0b00b02b15f044,0x686812b2b4b54b54,0xba23f5b5ba5c61fa,0x1faa3b61faa3b2b2,0xa5aaca3bab8fa3b6,0x23b2aa3b61f52525,0xf3c5f636268861fa,0x2b8822622684f338,0xf22b4b52542b7070,0xd8d5f6b5f87f0093,0x55d22df8f5ddd5dd,0x8627b395f2dd4b52,0xa05fa5c59fa86c5f,0x323a22eae2f20101,0x2a7270200e202022,0x2862682a626a2e2a,0x402fe10e32a3f236,0xf370e380f80f775e,0x334771e280f0e780,0x10102e13929322e4,0x2232380f271e41e,0x80f277270200e202,0x2081e464647273e2,0xe011392292320280,0xb31e0331e00b00ba,0xf2020731e0331e00,0x30063618f36f33a5,0x36e1833113392332,0x72e31e42130100e1,0xe27370300e303073,0x8323211426060341,0x1e020300b00b8e03,0xf20e020e0721e022,0x3318182d5f62693,0x7372e31e40104e10,0x41e27370300e3030,0xddd0830321163643,0x1336f2d33fdd5d5,0x305d3dd2e31e2d01,0x32d1e27370300e30,0x660e338f20e36368,0xb0e00b05fe06833,0x90e020e090e030e0,0xe039239292299339,0xe030e00b0e00b07f,0x348f0b0e020e00b0,0x23e5f2cb22cb62f3,971]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 78 = s35_d_6.length := rfl
def s35_d_7:=[[w20,w0,w3,w2,w1,w4],[w35,w0,w3,w2,w1,w4],[w26,w0,w3,w2,w1,w4],[w60,w0,w3,w2,w1,w4],[w18,w0,w3,w2,w1,w4],[w16,w0,w3,w2,w1,w4],[w27,w0,w3,w2,w1,w4],[w8,w0,w3,w2,w1,w4],[w23,w0,w3,w2,w1,w4],[w0,w3,w21,w2,w1,w4],[w0,w3,w34,w2,w1,w4],[w0,w3,w2,w10,w1,w4],[w0,w3,w2,w1,w39,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 78) (nx := s35_x_6) (decHints s35_P 1062 [0x1e19b70e10100e1,0xe10e040e160e1501,0x101095fa5f1e1881,0x16d1e01101011010,0xe400e40fc0101,0x7722f3003322f22f,0xe4334477202222f0,0x4030b0f133929323,0x9b5339b5cd550331,0x3820d31e69c65055,0xf65545cd0e508f28,0xd4247d433441e630,0x350e31e5cd655e68,0x9c6cd0e520e5cd55,0x3f2a3f321e69d4e6,0x328f074f54f133a,0x4b503315f167f44f,0xad3b9b7339b711f,0x365f77f6361b0d35,0x11f4bad3b8d0f0e8,0x1b1ba2fad3b11f4b,0xd3b1e87c33b2f40f,0x3b11f1bbc3bbc1ba,0x4bad33b0e3adad3b,0x2e81b3364f5e811f,0x40e053e01e83d0f,0x40e010050e09b0e,0x57e040e080e040e,0xe064e042e040663e,0xb0e00b0e00b0e060,0xf06f94f5e60b0e00,0xe09b0e053e040f06,0xf1e0661e050e09b0,0xf0e080e010023ff4,0xf046f4e046f0e0d7,0x41e0cb1e06d7e0b4,0xb0e00b0e00b0e0,0x47d4b1f0b0e00b0e,0x7ccbcbc1f4cb4c4f,0xe09b0e09b0e053e0,0xf1e0b7f0e060e050,0xc7f25f1e0d5f83,0xf056f4e056f0e01,0x40e0884e0fc5e0e,0xe00b0e00b0e00b0e,0x48d4e2f0b81e0881,0xe11e8d1f2e8f2f8,0x50101e19b50e1010,0x1a7f0e118f0e10e0,0x1010110d4f0e180e,0x1011001166005510,0xe600e0f01011b4f0,0x50755075501e6000,0x3f6630f1e6755075,0xe1a2f99e4f1e61,0x150101e19b70e101,0xe180e10e040e160e,0xd71010100e1003f0,0x1143f00401011b,0xe400e4001126f01,0x77bdbd0077bdbd00,0x933f7e4779077bd0,0xb70e10100e1b2f1e,0x40e160e150101e19,0x11e0d2f0e1b5f0e1,0x101112f71010100e,0x1180e011e1f0140,0x7712f00e400e40e,0x8008812f8007712f,0x4560f0e55e81e41e,0xe60a1f140e7f1455,0xf46b4b1f44f0f441,0xe5059b60f1e505e2,0x55e668f6569b60f1,0x6b0e560f2e560f2e,0xf53f1e69c660f0e5,0xe697f87f86b86b63,0x64f1e6b55f3e69c1,0x85f14554531f0e5,0x1f41e613f60c2f14,0x1e505f2f2e8c4f4f,0x69b31f1e5059b31f,0xe531f0e55e678f65,0xf68682e582e531f0,0xd20fc5ff7f63f35,0x682e69d4e684f91f,0x1f4b1d3b1e873f86,0xfaae4f1d3b01f4b0,0x3f0a4f1202105f94,0x1d3bd1f2e8c1f223,0x1d03b01faac3baca,0x1f74b52029b2725,0x23b0e21d1d3b3b9b,0xf5e81d8a801f4b1d,0x55f6ac0f26263f45,0x4e8d0f5e873f8a22,0xe1f5e043fbe0d0f,0xb0e030e00b0e044e,0xe050e09b0e050e00,0x3f0f0b0e020e09b0,0x424f1f62e075f043,0x80e093f03232010,0]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 13 = s35_d_7.length := rfl
def s35_d_8:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 13) (nx := s35_x_7) (decHints s35_P 54 [0xf4c59b4c9b4c4c5,0x9c7d6d7cb0f0d663,0x4c59b51e64c58d88,0x884c59b4c4c59b4c,0x6c0f6fc69d9b4c85,0x20f8840f68]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 504120214527344298
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s36_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s36_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_13 : SliceProp true s36_R s36_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s36_B s7_B s7_L (by decide +kernel)
def s36_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(3472328296227680304,4,[0,3,4],false),(1229782938247303441,4,[2,3,4],false),(4919131752989213764,4,[3,4,2],false),(1080880403494997760,4,[0,1,4],false),(1085086035472220160,4,[0,1,3],false),(18374686483949813760,4,[0,1,2],false),(6124988953138320640,3,[1,2,4],false),(6148820867675914240,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_13
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(5,[]),(11,[]),(0,[]),(2,[]),(3,[]),(6,[]),(7,[]),(8,[]),(9,[]),(12,[]),(13,[]),(0,[(0,2,3)]),(10,[]),(0,[(3,0,2)]),(0,[(3,0,3)]),(1,[(0,2,3)]),(0,[(0,2,3),(3,0,2)]),(0,[(0,2,3),(3,0,3)]),(0,[(3,0,2),(0,4,3)]),(0,[(3,0,2),(3,4,3)]),(0,[(3,0,3),(3,4,2)]),(2,[(0,2,3)]),(3,[(0,2,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26],[0,2,4,6,8,16,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864]
def s36_QM : List Nat := [1,4,16,64,256,65536,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 25 25 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,9,12,11,10,13,15,16],[17,27,21,22,14,18,19,20,25,26,28,29,23,24,30,31]]
def s36_d_6:=[[w100,w18,w0,w3,w2,w1,w4],[w100,w16,w0,w3,w2,w1,w4],[w100,w0,w3,w2,w1,w4],[w18,w0,w3,w2,w10,w4],[w16,w0,w3,w2,w10,w1],[w22,w0,w3,w2,w1,w4],[w0,w63,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 116 [0x6522a20b210b2a23,0x1cbcb20b2a477456,0x20200b0e32030301,0x10103311abab5b2,0xbbbb5b22020a0e12,0x2a47745665033033,0x100e20e8ba20110,0x110477456650b21,0xe20e7b20b]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 7 = s36_d_6.length := rfl
def s36_d_7:=[[w18,w0,w3,w2,w1,w4],[w16,w0,w3,w2,w1,w4],[w0,w3,w2,w10,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 7) (nx := s36_x_6) (decHints s36_P 159 [0xb41b58696958010,0x326bdb0e041b73b7,0xb984e018e04c0b32,0xb1e192281e193b83,0x580301e1fb13b221,0x4a74b7a49b586969,0xfe03ca12126beb,0x922894b84b980e03,0xe30c2e34b229b1e3,0xb2b2b1b1c5b2c5b1,0x3fb2e16b200e2021,0xe2521b1e2b1b0c2e,0xe172e2421e31e162,0x1136e1311e31]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_x_7 := toC16 s36_d_7
theorem s36_n_7 : 3 = s36_d_7.length := rfl
def s36_d_8:=[[w0,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_8 : LevelN true s36_T 8 s36_d_8 := levelStep_fast (nl := 3) (nx := s36_x_7) (decHints s36_P 38 [0x30db01040405060,0x114633561153e4eb,0x1316b43344]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 9 := lowSearch s36_B s36_l_8 (by decide +kernel)

def stop_T : Nat := 6340222752849700864
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,2,18),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[5,2,1,3,4],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[5,3,1,4,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,3,5,4,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,9,[5,2,1,4,0],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,9,[5,1,3,4,0],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,2,1,3,0],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (868082074056920076,7,[5,3,4,0],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13889313184910721216,7,[5,3,4,0],false) := mkSlice (w := 6) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,7,[4,3,0,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,7,[5,2,4,0],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297641735351828480,7,[5,2,1,3],false) := mkSlice (w := 17) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2459565876494606882,7,[2,3,5,4],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12249977906276641280,6,[2,5,1,4],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1080880403494997760,6,[5,1,4,0],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374686483949813760,6,[2,5,1,0],false) := mkSlice (w := 24) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085086035472220160,6,[5,1,3,0],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,6,[2,1,0,4],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (71777214294589695,5,[4,5,2,1,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689348813882916864,5,[3,2,4,0],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4042322160,5,[3,4,0,1],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462598732840960,5,[1,2,3,0],false) := mkSlice (w := 48) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2863311530,5,[2,3,1,4],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3458817291183992832,5,[0,4,5],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (47851476196393130,4,[4,5,2,1],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71776119077928960,4,[5,2,1,0],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (16711935,4,[4,2,1,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (578721382704613384,4,[5,3,4],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (864704322795998208,4,[5,4,0],false) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (202116108,4,[3,4,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (868082073854803968,4,[3,4,0],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3472328295419215872,4,[3,4,0],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2449995581255328256,4,[2,5,4],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,3,5],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12249790989299875840,4,[2,5,1],false) := mkSlice (w := 25) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3674937296789962752,4,[2,5,0],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (2459565875921944576,4,[3,2,4],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (251662080,4,[1,0,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (4026593280,4,[0,4,1],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (12297641732488560640,4,[1,2,3],false) := mkSlice (w := 49) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3689292519746568192,4,[2,3,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1085086035219578880,4,[1,3,0],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (16711680,3,[2,1,0],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (47850746051952640,3,[5,2,1],false) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (4278190080,3,[2,1,0],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[5,2,1,3,4],false),(1085102592571150095,9,[5,3,1,4,0],false),(3689348814741910323,9,[2,3,5,4,0],false),(18374966859414961920,9,[5,2,1,4,0],false),(17361641481138401520,9,[5,1,3,4,0],false),(18446462603027742720,8,[5,2,1,3,0],false),(868082074056920076,7,[5,3,4,0],false),(13889313184910721216,7,[5,3,4,0],false),(3472328296227680304,7,[4,3,0,5],false),(3674993371882992384,7,[5,2,4,0],false),(12297641735351828480,7,[5,2,1,3],false),(2459565876494606882,7,[2,3,5,4],false),(12249977906276641280,6,[2,5,1,4],false),(1080880403494997760,6,[5,1,4,0],false),(18374686483949813760,6,[2,5,1,0],false),(1085086035472220160,6,[5,1,3,0],false),(4278255360,6,[2,1,0,4],false),(71777214294589695,5,[4,5,2,1,0],false),(12297829379609722880,5,[1,2,3,4],false),(3689348813882916864,5,[3,2,4,0],false),(4042322160,5,[3,4,0,1],false),(18446462598732840960,5,[1,2,3,0],false),(2863311530,5,[2,3,1,4],false),(3458817291183992832,5,[0,4,5],false),(47851476196393130,4,[4,5,2,1],false),(71776119077928960,4,[5,2,1,0],false),(16711935,4,[4,2,1,0],false),(578721382704613384,4,[5,3,4],false),(864704322795998208,4,[5,4,0],false),(202116108,4,[3,4,0],false),(868082073854803968,4,[3,4,0],false),(3472328295419215872,4,[3,4,0],false),(2449995581255328256,4,[2,5,4],false),(2459528347070365696,4,[2,3,5],false),(12249790989299875840,4,[2,5,1],false),(3674937296789962752,4,[2,5,0],false),(2459565875921944576,4,[3,2,4],false),(251662080,4,[1,0,4],false),(4026593280,4,[0,4,1],false),(12297641732488560640,4,[1,2,3],false),(3689292519746568192,4,[2,3,0],false),(1085086035219578880,4,[1,3,0],false),(16711680,3,[2,1,0],false),(47850746051952640,3,[5,2,1],false),(4278190080,3,[2,1,0],false)]
set_option maxHeartbeats 0 in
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(14,[]),(9,[]),(16,[]),(29,[]),(6,[]),(30,[]),(35,[]),(20,[]),(15,[]),(18,[]),(5,[]),(21,[]),(28,[]),(40,[]),(10,[]),(2,[]),(36,[]),(3,[]),(17,[]),(38,[]),(37,[]),(25,[]),(33,[]),(9,[(3,0,2)]),(11,[]),(24,[]),(13,[]),(1,[]),(4,[]),(23,[]),(39,[]),(10,[(0,0,3)]),(3,[(3,0,3)]),(31,[]),(0,[]),(7,[]),(22,[]),(41,[]),(6,[(0,1,2)]),(26,[]),(27,[]),(10,[(1,1,2)]),(6,[(2,1,2)]),(9,[(0,0,2)]),(12,[]),(10,[(0,0,3),(1,1,2)]),(43,[]),(8,[]),(2,[(3,2,3)]),(4,[(2,3,0),(3,5,2)]),(32,[]),(0,[(2,4,0),(3,5,3)]),(1,[(2,3,0),(3,5,1)]),(10,[(2,1,2)]),(29,[(2,0,1)]),(2,[(2,3,2),(3,5,1)]),(39,[(1,0,1)]),(2,[(0,2,3)]),(10,[(0,0,3),(2,1,2)]),(40,[(0,1,2)]),(34,[]),(0,[(0,0,3)]),(0,[(3,0,3)]),(1,[(3,0,3)]),(0,[(0,3,0),(3,5,4)]),(1,[(0,0,3)]),(4,[(0,2,0),(3,5,3)]),(4,[(3,0,3)]),(0,[(3,0,4),(0,0,3)]),(4,[(0,0,2)]),(4,[(0,2,3)]),(11,[(0,1,2)]),(15,[(0,0,2)]),(0,[(3,0,4)]),(4,[(2,2,3)]),(4,[(3,0,3),(0,0,2)]),(2,[(1,2,3)]),(4,[(0,0,3)]),(33,[(0,1,2)]),(4,[(3,0,2)]),(1,[(0,1,0),(3,5,3)]),(0,[(0,0,4)]),(4,[(2,0,3)]),(0,[(1,2,1),(0,3,0),(3,6,4)]),(10,[(1,2,1),(0,3,0),(1,2,5)]),(1,[(0,0,1)]),(2,[(2,2,3)]),(4,[(1,0,3)]),(0,[(3,2,1),(0,3,0),(3,6,4)]),(1,[(0,1,3)]),(1,[(3,0,1)]),(10,[(3,2,3)]),(1,[(3,0,3),(0,0,1)]),(10,[(0,3,0),(1,2,4)]),(42,[]),(0,[(0,3,4)]),(0,[(0,3,4),(2,5,0)]),(9,[(2,2,0),(2,3,4)]),(4,[(0,2,0),(3,5,3),(3,6,2)]),(0,[(0,0,3),(1,1,2)]),(0,[(2,4,0),(3,5,3),(1,2,6)]),(0,[(0,0,3),(2,1,2)]),(0,[(1,2,1),(2,4,0),(3,6,3)]),(4,[(2,2,3),(0,2,0),(3,6,3)]),(35,[(0,1,2)]),(0,[(0,3,4),(0,5,0)]),(4,[(0,2,3),(2,5,0)]),(4,[(2,2,3),(0,0,2)]),(2,[(2,3,2),(3,5,1),(0,4,6)]),(4,[(0,2,3),(2,5,0),(3,6,2)]),(10,[(2,0,2)]),(0,[(1,2,0),(0,3,5)]),(4,[(3,0,3),(0,2,3)]),(0,[(0,3,0),(1,2,5),(0,6,4)]),(0,[(3,2,1),(2,4,0),(3,6,3)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(29,[(0,0,1)]),(0,[(0,3,0),(1,2,5)]),(0,[(0,3,4),(1,1,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(2,3,0),(3,5,4)]),(0,[(3,0,3),(1,1,2)]),(4,[(1,3,0),(0,2,5)]),(0,[(0,3,0),(3,5,4),(2,6,2)]),(0,[(1,2,1),(0,3,0),(1,2,6)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(29,[(0,0,2)]),(0,[(0,3,4),(1,5,0)]),(0,[(0,3,4),(2,1,2)]),(0,[(1,2,0),(0,4,5)]),(0,[(3,0,3),(2,1,2)]),(0,[(3,2,0),(3,5,4)]),(0,[(3,2,4),(1,5,0)]),(1,[(0,1,3),(2,5,0)]),(4,[(3,3,0),(3,5,4)]),(0,[(0,3,0),(1,2,5),(3,5,4)]),(0,[(1,2,1),(1,2,0),(0,4,6)]),(0,[(1,2,1),(3,2,4),(1,6,0)]),(0,[(3,0,4),(0,0,3),(1,1,2)]),(0,[(3,2,0),(3,5,4),(3,6,3)]),(0,[(3,2,3)]),(0,[(3,2,4)]),(0,[(0,0,3),(3,2,4)]),(0,[(0,0,4),(0,0,3)]),(0,[(0,0,4),(1,1,2)]),(0,[(0,3,4),(3,5,0)]),(0,[(0,4,0),(2,3,5)]),(0,[(1,0,2),(0,0,3)]),(0,[(1,0,2),(0,3,4)]),(0,[(1,1,2),(3,2,4)]),(0,[(2,4,0),(1,5,3)]),(0,[(3,0,3),(0,0,3)]),(0,[(3,0,3),(0,0,4)]),(0,[(3,0,3),(3,0,4)]),(0,[(3,0,4),(1,1,2)]),(2,[(3,3,2),(3,5,4)]),(0,[(0,0,3),(1,1,2),(3,2,4)]),(0,[(1,0,2),(0,0,3),(1,1,2)]),(0,[(1,0,2),(0,3,4),(1,1,2)]),(0,[(1,2,1),(0,3,4),(0,6,0)]),(0,[(3,0,4),(0,0,3),(2,1,2)]),(16,[(0,1,3)]),(0,[(0,0,3),(3,2,3)]),(0,[(0,0,4),(2,1,2)]),(0,[(0,3,4),(2,0,2)]),(0,[(3,0,4),(2,1,2)]),(0,[(3,2,4),(3,5,3)]),(1,[(0,1,3),(0,5,0)]),(0,[(0,3,0),(1,2,5),(2,4,0)]),(0,[(1,2,1),(0,3,4),(2,6,0)]),(0,[(3,2,1),(0,3,4),(0,6,0)]),(0,[(3,2,4),(0,3,0),(3,6,4)]),(38,[(0,1,2)]),(0,[(0,3,4),(3,2,5)]),(0,[(3,0,3),(3,2,4)]),(0,[(3,0,4),(0,0,4)]),(0,[(3,2,0),(3,5,3)]),(0,[(3,2,4),(3,5,0)]),(1,[(2,3,0),(1,5,1)]),(2,[(1,2,3),(0,2,3)]),(9,[(3,0,2),(0,0,2)]),(0,[(0,0,4),(0,0,3),(1,1,2)]),(0,[(0,0,4),(0,0,3),(2,1,2)]),(0,[(1,2,0),(0,3,4),(0,6,5)]),(0,[(1,2,1),(0,3,4),(3,6,0)]),(0,[(3,0,3),(1,1,2),(3,2,4)]),(0,[(3,2,0),(3,5,4),(0,3,4)]),(0,[(3,2,1),(0,3,4),(2,6,0)]),(0,[(3,2,1),(0,3,4),(3,6,0)]),(0,[(3,2,4),(1,5,0),(0,3,0)]),(0,[(3,2,4),(1,5,0),(0,3,6)]),(44,[]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(2,1,3)]),(9,[(2,0,2)]),(16,[(3,1,3)]),(29,[(0,1,2)]),(29,[(1,0,1)]),(30,[(0,0,2)]),(32,[(0,1,2)]),(35,[(3,1,2)]),(0,[(0,0,4),(3,2,3)]),(0,[(3,0,4),(3,2,3)]),(1,[(0,3,0),(2,1,5)]),(1,[(1,3,0),(0,1,5)]),(1,[(2,1,0),(3,5,3)]),(1,[(2,1,3),(0,0,1)]),(1,[(3,0,1),(0,0,1)]),(1,[(3,0,3),(0,0,3)]),(1,[(3,0,3),(0,1,3)]),(1,[(3,3,0),(3,5,4)]),(2,[(2,3,2),(3,5,4)]),(2,[(3,2,3),(0,2,3)]),(2,[(3,3,2),(3,5,0)]),(2,[(3,3,2),(3,5,1)]),(4,[(0,2,0),(1,5,3)]),(4,[(0,3,0),(2,2,5)]),(9,[(3,2,0),(3,4,3)]),(0,[(1,2,0),(0,3,4),(3,6,0)]),(0,[(1,2,0),(0,3,5),(3,6,4)]),(0,[(1,2,1),(0,4,0),(2,3,6)]),(0,[(1,2,1),(2,3,0),(3,6,4)]),(0,[(2,4,0),(3,5,3),(3,2,6)]),(0,[(3,0,3),(0,0,4),(1,1,2)]),(0,[(3,0,4),(0,0,3),(3,2,3)]),(0,[(3,2,4),(3,5,3),(0,3,0)]),(1,[(0,1,0),(3,5,3),(3,6,1)]),(1,[(0,1,3),(2,5,0),(3,6,1)]),(2,[(2,3,2),(3,5,1),(0,6,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[11,13,21,22,29,30,45,46,52,54,55,56,57,60],[5,9,12,14,23,25,31,38,48,59,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2048,8192,2097152,4194304,536870912,1073741824,35184372088832,70368744177664,4503599627370496,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [32,512,4096,16384,8388608,33554432,2147483648,274877906944,281474976710656,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 233 233 2047 14 11 2048 (ofL [36046397799139329,1126449931223104,8392706]) (ofL [1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,4,1,3,6,7,2,14,5,17,12,10,13,15,9,32],[24,20,11,21,42,31,33,39,30,23,25,38,34,8,19,22],[44,26,46,43,29,50,57,18,55,52,53,54,56,59,49,60],[16,47,58,85,41,62,63,65,98,28,67,70,71,64,68,69],[72,76,94,81,66,80,73,78,239,246,247,35,250,84,238,244],[252,262,290,89,92,240,242,74,233,248,249,253,289,292,37,86],[90,97,99,234,237,241,256,257,258,264,265,75,77,82,91,93],[100,101,235,236,243,251,254,261,267,275,291,294,295,102,103,104],[245,263,268,269,270,271,278,283,285,288,296,302,322,324,27,83],[88,96,106,107,109,110,255,266,279,282,284,287,293,298,321,40],[79,111,112,113,114,115,137,259,260,272,273,276,280,297,299,317],[323,327,329,330,334,87,108,116,117,118,119,120,121,122,123,124],[125,126,142,153,277,286,300,303,304,311,312,319,332,127,128,129],[130,131,132,133,134,135,136,138,139,140,141,274,281,306,308,309],[310,313,314,316,320,328,331,333,335,337,338,341,399,411,95,143],[144,145,146,147,148,149,150,151,152,154,155,156,157,159,160,161],[162,163,301,305,315,318,325,326,336,339,340]]
def stop_d_4:=[[w15,w231,w62,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5:=[[w180,w8,w5,w12,w42,w4],[w180,w80,w5,w12,w1,w4],[w14,w8,w125,w5,w12,w4],[w152,w15,w125,w5,w1,w6],[w152,w15,w62,w5,w1,w6],[w181,w15,w0,w5,w1,w6],[w299,w15,w0,w5,w1,w6],[w153,w62,w5,w1,w4,w6],[w154,w50,w5,w11,w4,w6],[w154,w50,w5,w1,w4,w6],[w182,w80,w5,w1,w4,w6],[w15,w231,w62,w3,w2,w6],[w15,w80,w62,w5,w1,w6],[w15,w80,w0,w5,w1,w6],[w15,w50,w5,w11,w4,w6],[w15,w62,w23,w5,w1,w6],[w15,w62,w5,w11,w4,w6],[w15,w0,w5,w11,w42,w6],[w15,w0,w5,w1,w407,w6],[w235,w50,w5,w11,w4,w6],[w8,w80,w5,w12,w4,w6],[w8,w50,w5,w11,w4,w6],[w167,w125,w5,w1,w4,w6],[w80,w50,w5,w11,w4,w6],[w125,w195,w5,w12,w1,w4],[w50,w5,w10,w11,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 32 [0x60df6330df4d4d96,0x8d1d1f1d1f441549,0xd415dc4664d9ddc4,0xdc194]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 26 = stop_d_5.length := rfl
def stop_d_6:=[[w180,w0,w5,w12,w1,w42,w4],[w214,w0,w5,w11,w4],[w14,w8,w0,w5,w12,w45,w4],[w14,w125,w0,w5,w12,w1,w4],[w14,w81,w5,w12,w1,w4],[w14,w0,w5,w12,w1,w42,w4],[w14,w0,w5,w12,w1,w53],[w152,w87,w15,w0,w5,w1,w6],[w152,w15,w0,w5,w1,w45,w6],[w40,w15,w62,w3,w2,w6],[w181,w15,w0,w3,w2,w1,w6],[w181,w0,w5,w12,w1,w4,w6],[w87,w153,w0,w5,w1,w4,w6],[w87,w15,w23,w0,w5,w1,w6],[w87,w15,w0,w5,w11,w4,w6],[w87,w167,w0,w5,w1,w4,w6],[w300,w15,w0,w3,w2,w6],[w153,w0,w3,w2,w1,w42,w6],[w153,w0,w5,w1,w45,w4,w6],[w154,w0,w5,w11,w67,w4,w6],[w154,w0,w5,w1,w67,w4,w6],[w182,w0,w5,w1,w42,w4,w6],[w182,w0,w5,w1,w4,w58],[w15,w80,w62,w3,w2,w1,w6],[w15,w80,w0,w3,w2,w1,w6],[w15,w125,w0,w5,w1,w4,w6],[w15,w50,w3,w2,w11,w4,w6],[w15,w62,w0,w5,w1,w4,w6],[w15,w62,w3,w2,w11,w4,w6],[w15,w62,w5,w1,w4,w6],[w15,w23,w0,w5,w1,w45,w6],[w15,w0,w3,w2,w11,w42,w6],[w15,w0,w5,w11,w45,w4,w6],[w15,w0,w5,w11,w67,w4,w6],[w15,w0,w5,w1,w42,w4,w6],[w15,w0,w5,w1,w42,w6],[w15,w0,w5,w1,w53,w6],[w119,w359,w0,w5,w1,w4],[w235,w50,w3,w2,w11,w4,w6],[w251,w0,w5,w11,w67,w4,w6],[w251,w0,w5,w1,w67,w4,w6],[w8,w0,w5,w12,w42,w4,w6],[w8,w0,w5,w12,w4,w58],[w8,w0,w5,w11,w67,w4,w6],[w167,w0,w3,w2,w1,w42,w6],[w167,w0,w5,w1,w45,w4,w6],[w80,w50,w3,w2,w11,w4,w6],[w80,w0,w5,w12,w1,w4,w6],[w50,w0,w5,w11,w1,w4,w6],[w50,w0,w5,w11,w4,w6],[w50,w3,w2,w10,w11,w4,w6],[w50,w5,w11,w1,w4,w6],[w50,w5,w11,w4,w6],[w195,w0,w3,w2,w12,w1,w42],[w195,w0,w5,w12,w1,w45,w4],[w81,w5,w11,w1,w4,w6],[w81,w5,w11,w4,w6],[w81,w5,w96,w4,w6],[w0,w5,w10,w11,w67,w4,w6],[w0,w5,w11,w1,w42,w4,w6],[w0,w5,w11,w42,w4,w6],[w0,w5,w11,w4,w58],[w0,w5,w286,w4,w6],[w0,w5,w1,w42,w117,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 26) (nx := stop_x_5) (decHints stop_P 627 [0xe07082fd1f0bc0df,0xe41e51e93e49e046,0x65ac0df330df1e57,0x1b960dfc2f073f90,0x1b1b010109073f90,0x7003e199190e10e0,0x510109050055771,0x3e1991911001b5,0x1a3f592f1d0f7717,0xd56f119c0df4d83f,0xedc8b8b1b1b6d6d4,0xf0131f8d09931f23,0x8d15e1fe0f4bca1,0x714bcdd9511f5f1f,0x574c556f56f11522,0xc5577dcdc1b51b1b,0x1009a2f40100157d,0xc00118d93f909b1f,0x19bc9cc0df1e1bcb,0xdf3c354f6d41f4e,0xfe0f4b5f950e0f8c,0xa1f50dc6df0f9483,0x92fe1fe0f4dd9d9d,0xdd9d9d4ddcf1f6d4,0x144f1f1b1b4d41e1,0xd4ddd3e192f54f5e,0x1f05e0f8d90e14dd,0x511ff0f4011f4021,0x1e111f5571177104,0xc7fa0df3e131fe0f,0xbc111e0755711bcb,0xdf1ebc5e1773e17,0x6ddc494771e1bc96,0xd109995f9dc0951f,0x68d6d1f02f9d749d,0x9f00550049f49f55,0x549f1e595549f994,0x5b3f9dc06651b58b,0xf4d6ddc9b5f10914,0x82f02f93f9d0e0b2,0x3f9b1f9dd00e0f8d,0x8d8d001e49dd9b,0x4d98d9a2f995f1e4,0x44dc16cd2f115e49,0x41499dd95f999ddd,0x2f144111b1b17e41,0x95f95f7e4dd4d4dd,0x2fe451f4d4db2f99,0x10e414f0f4d4ddc0,0x944c2f96570f51e4,0xb1b10e04e414145e,0xe93e43e01e71e011,0x71e0407e41e01e71,0x1e73e1b3e47e01e,0x1b01e1b1e07e492e,0x4471500550d2f5e0,0x4411f7005e48d8d,0x7e41e01e51e93e40,0x1b3e47e01e51e040,0x407e492e075573e,0x156e01b01b551b1e,0xe55e1718d8d58d1,0x5151e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 64 = stop_d_6.length := rfl
def stop_d_7:=[[w75,w14,w0,w5,w12,w1,w4],[w75,w0,w5,w11,w1,w4,w6],[w75,w0,w5,w11,w4,w6],[w75,w0,w5,w96,w4,w6],[w214,w0,w3,w2,w11,w4],[w30,w0,w5,w1,w4,w58],[w14,w19,w0,w3,w12,w11,w4],[w14,w19,w0,w84,w12,w1,w4],[w14,w33,w0,w5,w12,w1,w4],[w14,w81,w3,w2,w12,w1,w4],[w14,w81,w5,w1,w4,w6],[w14,w0,w3,w2,w12,w177,w4],[w14,w0,w3,w2,w12,w1,w42],[w14,w0,w3,w2,w12,w1,w42,w4],[w14,w0,w3,w2,w12,w1,w53],[w14,w0,w3,w173,w1,w6],[w14,w0,w3,w5,w12,w11,w4],[w14,w0,w5,w12,w1,w45,w4],[w14,w0,w5,w12,w1,w4,w28],[w14,w0,w5,w1,w53,w6],[w14,w0,w5,w1,w4,w58],[w40,w87,w15,w0,w3,w2,w6],[w40,w217,w0,w3,w2,w6],[w40,w15,w19,w0,w3,w12,w6],[w40,w15,w19,w0,w3,w6],[w40,w15,w0,w3,w261,w2,w6],[w40,w15,w0,w3,w2,w45,w6],[w40,w15,w0,w3,w5,w12,w6],[w40,w15,w0,w3,w5,w6],[w40,w0,w5,w12,w45,w4,w6],[w135,w19,w0,w3,w1,w6],[w135,w0,w3,w2,w11,w6],[w135,w0,w3,w5,w1,w6],[w87,w15,w0,w3,w2,w11,w4,w6],[w87,w15,w0,w5,w1,w4,w6],[w15,w19,w0,w3,w12,w11,w4,w6],[w15,w19,w0,w3,w11,w4,w6],[w15,w33,w0,w3,w2,w11,w6],[w15,w33,w0,w5,w1,w4,w6],[w15,w62,w3,w2,w1,w4,w6],[w15,w0,w112,w3,w2,w6],[w15,w0,w3,w2,w399,w1,w6],[w15,w0,w3,w2,w11,w45,w4,w6],[w15,w0,w3,w2,w11,w67,w4,w6],[w15,w0,w3,w2,w177,w4,w6],[w15,w0,w3,w2,w1,w42,w4,w6],[w15,w0,w3,w2,w1,w42,w6],[w15,w0,w3,w2,w1,w53,w6],[w15,w0,w3,w5,w12,w11,w4,w6],[w15,w0,w3,w5,w11,w4,w6],[w15,w0,w5,w1,w45,w4,w6],[w15,w0,w5,w1,w4,w6,w28],[w119,w0,w5,w1,w4,w28],[w322,w145,w2,w1,w4,w6],[w19,w145,w3,w1,w4,w6],[w19,w0,w3,w86,w11,w4,w6],[w19,w0,w3,w10,w11,w4,w6],[w19,w0,w3,w12,w11,w4,w6],[w19,w0,w3,w12,w4,w108],[w19,w0,w3,w11,w4,w6],[w19,w0,w84,w11,w1,w4,w6],[w19,w0,w84,w11,w4,w6],[w19,w0,w84,w96,w4,w6],[w120,w0,w104,w3,w2,w10,w6],[w120,w0,w3,w2,w10,w4,w6],[w33,w0,w5,w10,w1,w31,w6],[w33,w0,w5,w11,w1,w4,w6],[w33,w0,w5,w11,w4,w6],[w343,w145,w2,w1,w4,w6],[w351,w3,w173,w1,w4,w6],[w145,w3,w5,w1,w4,w6],[w50,w3,w2,w11,w1,w4,w6],[w50,w3,w2,w11,w4,w6],[w126,w5,w1,w4,w6,w28],[w358,w3,w2,w95,w1,w4,w6],[w81,w3,w2,w11,w1,w4,w6],[w81,w3,w2,w11,w4,w6],[w81,w3,w2,w96,w4,w6],[w0,w3,w199,w2,w11,w4],[w0,w3,w375,w2,w11,w4,w6],[w0,w3,w2,w10,w11,w67,w4,w6],[w0,w3,w2,w11,w95,w4,w6],[w0,w3,w2,w11,w1,w42,w4,w6],[w0,w3,w2,w11,w42,w4,w6],[w0,w3,w2,w11,w4,w58],[w0,w3,w2,w286,w4,w6],[w0,w3,w2,w1,w42,w117,w6],[w0,w3,w5,w86,w11,w4,w6],[w0,w3,w5,w10,w11,w4,w6],[w0,w3,w5,w12,w11,w4,w6],[w0,w3,w5,w12,w4,w108],[w0,w3,w5,w11,w4,w6],[w0,w173,w1,w4,w6,w28],[w0,w5,w150,w1,w53,w4,w6],[w0,w5,w10,w1,w53,w4,w6],[w0,w5,w12,w1,w42,w4,w6],[w0,w5,w12,w1,w53,w4,w6],[w0,w5,w12,w1,w4,w58],[w0,w5,w11,w1,w67,w4,w6],[w0,w5,w11,w1,w4,w6,w28],[w0,w5,w11,w67,w4,w6],[w0,w5,w11,w4,w6,w28],[w0,w5,w115,w1,w4,w6,w28],[w0,w5,w1,w288,w4,w6],[w0,w5,w1,w45,w4,w117,w6],[w0,w5,w1,w31,w4,w58],[w0,w5,w1,w53,w6,w51],[w0,w5,w1,w4,w291,w6],[w0,w5,w1,w4,w28,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 64) (nx := stop_x_6) (decHints stop_P 3879 [0x5101092f90e0600,0xb505101090d0f70e,0x3e199190e10e01,0x65040e4f90e07715,0x14145e94450072e0,0x1e71e015510e04e4,0x65b0042e012f9ae0,0x71e93e404f0e0700,0x1e71e0407e41e01e,0xf1b0042e071f9ee0,0xb1b3e40e05c70014,0x492e075571b1b551,0x6e01b01e51e0407e,0xe0b3e404de04ce05,0x46e082f40e01e51,0x13e092e01e57e41e,0x5e54411443e052e0,0x14414414141e090,0x41e064e01e51e04,0x440470650552e090,0x90011e53e01e911,0xe10110e01b50510e,0x606077153e099191,0xe140e6414117c46,0x7c1911001e151e15,0x1e00b05515003e15,0x10e01b1b01010dd,0x92f100b0b10b0e1,0x90e0aa1a005e14e,0x1b1e040e010e090e,0x10012fe4f1e071f,0xe01e71e94411440e,0xe040144144141492,0xb0076e092f01e71,0x1010e025051010e0,0x3e13e00b0b10b0e,0x5141141a8f422150,0xbe170f1122441b54,0xe574a0df17b0df4,0xb07a01520131f20,0xe12e01b5051010e0,0x4e0d0f100b0b10b0,0xe1411e4aa1a005e1,0x556b7e1711413e47,0x5b0090140efe16b,0x90e407065055040e,0xe40e0140e040401e,0x45141106f41e5004,0x3f191e16066040e6,0x1151e06e183f6b7,0x51010901131f177,0x919110060010e066,0x7701150e04e100e,0xe042e094e0d0f070,0x11443e083e05c1b0,0x141492e01e71e944,0xf01e71e040144144,0x4f58e092e076e0d0,0x5e54411443e01000,0x4014414414141e0,0xf7f1fdc77e01e51e,0xab6cdcdc55117c0d,0xb8b74cb1f70fdc6c,0x6f225ba0e528b6b6,0x1b51b1b574c556f5,0x51baa7dc5577dcdc,0xa5a51ba5aa2e5a5a,0x551e1b51b1b51e1b,0x51ea3e1b51b1b5aa,0xaa55a551b1b51b1b,0x5112d7116b71ea1b,0x1e8b76b70e50e757,0x7578b8b2d2d8b8b7,0x57575758b771e575,0xd8b0c0c8b7572e57,0xb0c8b770e57751e2,0x757750c3e70c70c8,0x232774c77557551e,0x1b0e54c576d4c113,0x6c4c4c6d6d71b51b,0x7575dc0e74c76ddc,0x2723358b6b6b8b5b,0xc72721177337dc32,0xf8b8b27251b1b74,0x8b352e3776cdc6c7,0x25353223736b8b6b,0x5756b771177c76b7,0x7c770e56b6bdc1e7,0x6b776b6b7c7c0e6b,0x6b5b75750e756b75,0x75575756b775572e,0xc757544f75775755,0x4f6b6b44f57751e7,0x6b44f7c577577554,0x557550c3e77c7c6b,0x4476b78d2e744f77,0x6b70407667011770,0x72e6b76bdc8d8d0e,0xe6776676b776676b,0x70e01001e71e1772,0x1e10101e11e0755,0x1e01e0bde095595e,0xb3e4045e033223e4,0xe75e01e400fe01e0,0x5e075573e1011e01,0x7e013e095593e101,0x5e2f5c3fab6e01e1,0x6f0e10517f0f5742,0x51174fd3f2e161fd,0x41e1e1f9d9d54f11,0x1fe0f5e144f0f557,0x5651175b75b3e1a,0x92d41c1c48b0e78b,0x700578b5504402d9,0x550e72d0c778b70c,0x9930e030e75758b,0x2274b70e2440074c,0xc4b73550e355378b,0x1a5a54c0e7dc74b0,0x1e17c997c100562e,0x1516006114476650,0x53e157c1e151152e,0x2e1dd9d9d4d1171e,0xf1b1b4d41e1dd16d,0xfb2f0e1dd3e144c3,0xdd8e16d1161f1158,0xc4c6d11b1f4ddd4d,0x11225e13573754c6,0x4b08fe122de15775,0xe14b224c3e21e14c,0x42e22e133114b4c0,0xe2f33dcf2f042060,0xfabc6f0420504522,0xb0bab522e2f77c5,0x2a5201e101104c,0x9e1aab0e171000e1,0xf2104550e122a23c,0xc0e198f11f77a2d3,0x21012e2f51b57114,0x93fc2f0e17b0df11,0xc5e13314c1174f11,0x1abab22a7a4a0df3,0x20e02a55a1170e,0x171184f11aab0e17,0x6540221ea3c5e133,0x6b0e76b5b17f2f05,0x44f0f40077c997c,0x576b5572f4472f,0xf0c777c7c72f7c77,0xf70e72f75752e7c5,0x99a3f0e75756b772,0x544f2f66701e1b4f,0x2f1160061161e100,0x6b76b5e1a2f64f1d,0xc99bc5e174fd3f17,0x61100766701e1b,0xbc7bc11600106656,0x184f17110e76b6e1,0x2fe194f15e50ffe,0x2fe153e152e13e5,0xd30df32f32f5532f,0x1e500fe132f32f55,0x5e50afe1d30df1e1,0x76b2e151e11e5de1,0x92d98b8b78b48b4,0xb5570e578b1e5404,0x552d0c71c45450c8,0xe560e0675540409,0x1e4045b661e50057,0x575578e04e94011,0xe40401e40751e066,0xfe09075571e95e07,0x401e42e050755700,0x571e91e042e05e40,0x45e0755700fe075,0x519e05e9402e4141,0x1e43e01e71e015,0xe91e042e05e40e04,0x47e01e700fe01e71,0x42e05e40e04001e,0x75571b1b551b1b1e,0x6e01b01e5be092e0,0x6f1b1b1e31b1b335,0xb772e31b1b2c0df4,0x33531b31b1b531b1,0x5322302302033b3b,0x50559553c1b1b6c,0xb351b3c551b35335,0x53b59b0e30050e31,0x7f570e5676565505,0xe7f5e7feb7eb79be,0x60646557e7f7e7f5,0x1445455676565005,0x504001e46141656,0x149557c97c97c0e4,0x560061661005e414,0xe475e475e40041e,0xc5e40004f04040e0,0xae4004755797c97,0x4000e40047557440,0x10e51ae510e51e14,0xf17e51132f32f115,0x5115115151132f32,0x1155111e511e51e1,0xeb9b1e6b1eb2e19b,0xe16bbe19bee19beb,0x8e11e6b8e1b6f9b0,0x6fe159e15e57e15,0xd0e4dd2e151e11e5,0x5f4499dd95f999dd,0x6c414141dd6c0e4f,0xb1b18e41414e495f,0x4dd4d4dc4f144111,0x9d63f63f7e463f2e,0x5e4a4f4d4dd5f0e9,0xdc0cfe495f2e4d4f,0x1e410e414c6f4d4d,0x2e175576b556b3e1,0xe17ae11e508fe1bc,0x3c2b6c2b3c116c54,0xc3c3b0c3b4e52525,0x5252255aa0c50c53,0x405e0b0e40a0e525,0x100443e0145e0e4f,0xa1e01aa10e05e414,0xe05e0b3e4047e01e,0x7e47e046e012f44,0xb3e404be01ea1e04,0x40e00b2e05e0b1b0,0x1e07e45e046e071f,0xe300e456e01b01ea,0x1e5956f946f3e43,0x404404403300330,0x33001e344e340404,0xb4c0b6d471e35e4,0x434332e404076d44,0x13000e300322301e,0xf3f6cc4f4e343441,0xb0e40525200a505,0xe033e4110046e03e,0x522f1e0a22a00665,0x4770a0a150202471,0x770f0b70f0b70f0e,0x1e43030474416f44,0xb5705201b025e411,0x1e044200244e2f51,0x44e01e51e0b3e404,0x407e47e046e004f,0xb0b3e404be01e51e,0xe00b2e00b552e0b1,0x7e47e046e014f40,0x556e01b0a55a1e04,0x17150e70f570f0e1,0x59e1331e1511f4f1,0x5223e10e51b5570e,0x97c90e6b7c715112,0xe7dc407046b406b7,0x70e6b46b46b75750,0x6b5570e576b5576b,0xc59557c7ca5f7c5,0xa5f5571e5f3f4040,0x677a5f50ea5f454,0xb661e500570e560e,0x44004004e90e405,0x6e45b1e040e0142e,0x751e0660575570e0,0x75571e93e4042e0,0x43e045e040043e09,0x6e05075571e0407e,0x43e075571e93e404,0x407e45e045e0400,0x556b3e15e075571e,0xe1bc1171e175576b,0xe179e15111e508f,0xbc9bc9bccbcb4e17,0xb70ecb1cb1cb7bc7,0x710e1b550e7cb7c,0x1b0e71b577551507,0xc955bccbcb77570e,0xb3b5cb151cb5bc7b,0xb0e5087557cb5cb3,0x5575575515050511,0x1b3f9d0e1756651b,0x1d1f141f17f5c0af,0xf511050165c614ae,0xb75c1174fd3f11f4,0x160503e151b75c71,0xbc5cbc1bc90e131f,0x16761009e1717bc7,0x71184f7117511656,0x10010051b0e71b7,0xb5f7e1d0f0701605,0xfe1500115e5e3f51,0xe152e10e0110001,0x4416006111e013e5,0xf95b907f902f9f6f,0x7e41410e4f5f41a,0x3f0044100115512e,0x404422f40045b77f,0x4e4141406e94450,0xe76056e016610e04,0xf9e6f3e40e075e01,0x8d2e4d4f4e5f4951,0x440003fe4004977,0x4140014c5f77dc0e,0x4482f040e03e416f,0x92e01e71e94e400,0xe71e042e0407e41e,0x9444e072e05b6e01,0x2e41414090959955,0x2e052e061160e040,0xe10e05050051e055,0x71e11e5151e11e53,0xe162e11e507fe1,0xd58d0e152e101011,0x59e1719558d58d18,0x5611f4f511560645,0x16050661158e1016,0x11e5171e11e53e,0x13e5153e100ee1,0x4114411e01e10e01,0xe092e0901e795594,0x2e04014414414141,0xb2e052e057571e04,0x1b8c8c1e012e0701,0x7557eb555c8ceb1b,0x58c71b551b5e7bc7,0xc71b3b71b3b71b75,0x71b551b551b771b8,0x57501b5875757575,0x905e53e450507757,0x1e51e042e07e45e0,0xbe056e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 109 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w75,w14,w0,w3,w2,w12,w1,w4],[w75,w14,w0,w5,w1,w4,w6],[w75,w0,w3,w2,w11,w1,w4,w6],[w75,w0,w3,w2,w11,w4,w6],[w75,w0,w3,w2,w96,w4,w6],[w296,w0,w3,w2,w1,w4,w6],[w76,w19,w0,w3,w10,w1,w4,w6],[w76,w19,w0,w3,w1,w4,w6],[w76,w0,w3,w2,w10,w11,w4,w6],[w76,w0,w3,w2,w11,w4,w6],[w76,w0,w3,w5,w10,w1,w4,w6],[w76,w0,w3,w5,w1,w4,w6],[w215,w97,w0,w3,w2,w1,w4],[w215,w0,w3,w2,w1,w4,w6],[w30,w14,w19,w0,w3,w1,w4],[w30,w14,w0,w3,w2,w12,w4],[w30,w14,w0,w3,w2,w11,w4],[w30,w14,w0,w3,w5,w1,w4],[w30,w97,w0,w3,w2,w1,w4],[w30,w19,w0,w3,w12,w4,w6],[w30,w19,w0,w3,w1,w31,w4],[w30,w33,w0,w5,w1,w4,w6],[w30,w0,w3,w2,w285,w4,w6],[w30,w0,w3,w2,w11,w4,w6],[w30,w0,w3,w2,w95,w4,w6],[w30,w0,w3,w2,w115,w4,w6],[w30,w0,w3,w2,w1,w410,w6],[w30,w0,w3,w2,w1,w4,w58],[w30,w0,w3,w2,w1,w411,w6],[w30,w0,w3,w5,w12,w4,w6],[w30,w0,w3,w5,w1,w31,w4],[w30,w0,w5,w1,w4,w6,w28],[w14,w77,w19,w0,w3,w1,w6],[w14,w77,w0,w3,w2,w11,w6],[w14,w77,w0,w3,w5,w1,w6],[w14,w135,w0,w3,w2,w1,w6],[w14,w15,w0,w3,w2,w11,w4,w6],[w14,w19,w0,w3,w10,w1,w4,w6],[w14,w19,w0,w3,w12,w1,w4],[w14,w19,w0,w3,w12,w1,w4,w6],[w14,w19,w0,w3,w11,w1,w4,w6],[w14,w19,w0,w3,w11,w4,w6],[w14,w19,w0,w3,w1,w31,w6],[w14,w19,w0,w3,w96,w4,w6],[w14,w19,w0,w84,w1,w4,w6],[w14,w41,w0,w3,w2,w12,w4],[w14,w33,w0,w3,w2,w12,w1,w4],[w14,w33,w0,w5,w1,w4,w6],[w14,w81,w3,w2,w1,w4,w6],[w14,w0,w3,w84,w2,w12,w1,w4],[w14,w0,w3,w199,w2,w1,w4],[w14,w0,w3,w2,w86,w11,w4,w6],[w14,w0,w3,w2,w10,w11,w4,w6],[w14,w0,w3,w2,w12,w11,w4],[w14,w0,w3,w2,w12,w11,w4,w6],[w14,w0,w3,w2,w12,w1,w45,w4],[w14,w0,w3,w2,w12,w1,w4,w28],[w14,w0,w3,w2,w11,w31,w6],[w14,w0,w3,w2,w11,w4,w6],[w14,w0,w3,w2,w95,w1,w4,w6],[w14,w0,w3,w2,w177,w1,w4,w6],[w14,w0,w3,w2,w177,w4,w6],[w14,w0,w3,w2,w1,w53,w6],[w14,w0,w3,w2,w1,w4,w58],[w14,w0,w3,w5,w10,w1,w4,w6],[w14,w0,w3,w5,w12,w1,w4],[w14,w0,w3,w5,w12,w1,w4,w6],[w14,w0,w3,w5,w11,w1,w4,w6],[w14,w0,w3,w5,w11,w4,w6],[w14,w0,w3,w5,w1,w31,w6],[w14,w0,w3,w5,w96,w4,w6],[w14,w0,w5,w1,w4,w6,w28],[w97,w0,w3,w2,w12,w1,w4],[w97,w0,w3,w2,w176,w1,w4],[w97,w0,w3,w2,w176,w4],[w97,w0,w3,w2,w401,w4],[w297,w0,w3,w2,w95,w1,w4,w6],[w40,w15,w0,w3,w2,w12,w6],[w40,w15,w0,w3,w2,w6],[w40,w19,w0,w3,w12,w4,w6],[w40,w0,w104,w3,w2,w1,w6],[w40,w0,w3,w2,w12,w45,w4,w6],[w40,w0,w3,w2,w95,w4,w6],[w40,w0,w3,w5,w12,w4,w6],[w40,w0,w5,w1,w4,w6,w28],[w298,w0,w3,w2,w1,w4,w6],[w134,w19,w0,w3,w1,w4,w6],[w134,w41,w0,w3,w2,w4,w6],[w134,w0,w3,w2,w10,w4,w6],[w134,w0,w3,w5,w1,w4,w6],[w77,w0,w5,w1,w4,w6,w28],[w135,w0,w3,w2,w1,w6],[w87,w15,w0,w3,w2,w1,w4,w6],[w217,w0,w3,w2,w1,w4,w6],[w15,w19,w0,w3,w12,w1,w4,w6],[w15,w19,w0,w3,w1,w4,w6],[w15,w33,w0,w3,w2,w1,w4,w6],[w15,w33,w0,w3,w2,w1,w6],[w15,w0,w3,w261,w2,w1,w4,w6],[w15,w0,w3,w2,w12,w11,w4,w6],[w15,w0,w3,w2,w11,w4,w6],[w15,w0,w3,w2,w1,w45,w4,w6],[w15,w0,w3,w2,w1,w4,w6,w28],[w15,w0,w3,w2,w1,w179,w6],[w15,w0,w3,w5,w12,w1,w4,w6],[w15,w0,w3,w5,w1,w4,w6],[w303,w0,w3,w2,w1,w4,w6],[w119,w19,w0,w3,w1,w4,w6],[w119,w0,w3,w2,w1,w4,w28],[w119,w0,w3,w5,w1,w4,w6],[w325,w3,w2,w1,w4,w6],[w19,w126,w3,w1,w4,w6],[w19,w0,w3,w86,w10,w1,w4,w6],[w19,w0,w3,w86,w1,w4,w6],[w19,w0,w3,w10,w1,w31,w4,w6],[w19,w0,w3,w210,w1,w4,w6],[w19,w0,w3,w12,w1,w31,w4],[w19,w0,w3,w12,w1,w4,w117,w6],[w19,w0,w3,w12,w1,w4,w6,w51],[w19,w0,w3,w11,w1,w4,w6],[w19,w0,w3,w11,w4,w6],[w19,w0,w3,w115,w1,w4,w6],[w19,w0,w3,w1,w31,w6,w51],[w19,w0,w3,w1,w212,w4,w6],[w19,w0,w3,w1,w4,w213,w6],[w19,w0,w3,w1,w4,w6,w108],[w19,w0,w3,w1,w4,w6,w133],[w228,w0,w3,w2,w11,w1,w4,w6],[w228,w0,w3,w2,w11,w4,w6],[w41,w126,w3,w2,w1,w4,w6],[w41,w0,w3,w2,w11,w4,w6],[w41,w0,w3,w2,w115,w4,w6],[w120,w0,w104,w3,w2,w1,w4,w6],[w120,w0,w104,w3,w2,w4,w6],[w120,w0,w3,w2,w1,w4,w6],[w120,w0,w3,w2,w4,w6],[w33,w0,w3,w2,w10,w1,w31,w6],[w33,w0,w3,w2,w11,w1,w4,w6],[w33,w0,w3,w2,w11,w4,w6],[w33,w0,w5,w10,w1,w4,w6],[w33,w0,w5,w12,w1,w4,w6],[w33,w0,w5,w1,w31,w4,w6],[w110,w0,w3,w2,w11,w4,w6],[w110,w0,w3,w2,w1,w4,w133],[w328,w0,w3,w2,w1,w4,w6],[w145,w3,w2,w1,w4,w6],[w126,w3,w2,w1,w4,w6,w28],[w126,w3,w5,w1,w4,w6],[w0,w259,w3,w2,w10,w1,w4,w6],[w0,w259,w3,w2,w1,w4,w6],[w0,w260,w3,w2,w10,w4,w6],[w0,w112,w3,w2,w10,w4,w6],[w0,w112,w3,w2,w12,w4,w6],[w0,w104,w3,w2,w10,w1,w4,w6],[w0,w104,w3,w2,w10,w1,w6],[w0,w104,w3,w2,w408,w4,w6],[w0,w3,w84,w2,w11,w1,w4,w6],[w0,w3,w84,w2,w11,w4,w6],[w0,w3,w84,w2,w96,w4,w6],[w0,w3,w2,w86,w11,w4,w6],[w0,w3,w2,w150,w10,w1,w4,w6],[w0,w3,w2,w150,w95,w1,w4,w6],[w0,w3,w2,w150,w1,w53,w4,w6],[w0,w3,w2,w150,w1,w4,w6],[w0,w3,w2,w10,w11,w4,w6],[w0,w3,w2,w10,w1,w53,w4,w6],[w0,w3,w2,w12,w11,w4,w6],[w0,w3,w2,w12,w1,w42,w4,w6],[w0,w3,w2,w12,w1,w53,w4,w6],[w0,w3,w2,w12,w1,w4,w58],[w0,w3,w2,w12,w4,w6,w108],[w0,w3,w2,w12,w4,w108],[w0,w3,w2,w176,w1,w4,w6],[w0,w3,w2,w176,w4,w6],[w0,w3,w2,w11,w1,w67,w4,w6],[w0,w3,w2,w11,w1,w4,w6,w28],[w0,w3,w2,w11,w67,w4,w6],[w0,w3,w2,w11,w31,w4,w6],[w0,w3,w2,w11,w4,w6],[w0,w3,w2,w11,w4,w6,w108],[w0,w3,w2,w11,w4,w6,w28],[w0,w3,w2,w400,w1,w4,w6],[w0,w3,w2,w95,w1,w4,w6,w51],[w0,w3,w2,w115,w1,w4,w6,w28],[w0,w3,w2,w1,w288,w4,w6],[w0,w3,w2,w1,w45,w4,w117,w6],[w0,w3,w2,w1,w31,w4,w58],[w0,w3,w2,w1,w53,w6,w51],[w0,w3,w2,w1,w4,w291,w6],[w0,w3,w2,w1,w4,w6,w412],[w0,w3,w2,w1,w4,w28,w133],[w0,w3,w173,w1,w4,w6],[w0,w3,w5,w86,w10,w1,w4,w6],[w0,w3,w5,w86,w1,w4,w6],[w0,w3,w5,w10,w1,w31,w4,w6],[w0,w3,w5,w210,w1,w4,w6],[w0,w3,w5,w12,w1,w31,w4],[w0,w3,w5,w12,w1,w4,w117,w6],[w0,w3,w5,w12,w1,w4,w6,w51],[w0,w3,w5,w11,w1,w4,w6],[w0,w3,w5,w11,w4,w6],[w0,w3,w5,w115,w1,w4,w6],[w0,w3,w5,w1,w31,w6,w51],[w0,w3,w5,w1,w212,w4,w6],[w0,w3,w5,w1,w4,w213,w6],[w0,w3,w5,w1,w4,w6,w108],[w0,w3,w5,w1,w4,w6,w133],[w0,w5,w10,w1,w4,w6,w28],[w0,w5,w12,w1,w45,w4,w6],[w0,w5,w12,w1,w4,w6,w28],[w0,w5,w1,w31,w4,w293,w6],[w0,w5,w1,w31,w4,w6,w28],[w0,w5,w1,w53,w4,w6],[w0,w5,w1,w4,w6,w58],[w0,w5,w1,w4,w6,w28,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 109) (nx := stop_x_7) (decHints stop_P 15606 [0xb1f0b004b0b00600,0xc0022005101010e0,0xb1e00b0f0fa041f4,0x1010e01b50510105,0xe0d1f100b0b10b0e,0xe060e0aa15005e14,0x51f75e042e093f94,0xe090e090e002f0e0,0xe083f1b1e040e010,0x1440e010073f82f1,0x41492e01e71e9441,0x1e71e0401441441,0x4b0b0e076e0d1f,0xe06504040e03af0b,0x500a01d3c1e0221,0x45e082f405e0b0e4,0xe05e414100443e01,0xb7e01ea1e015510,0xe043e04af0b1e04b,0x47f0e0a0065b0040,0x44e05e0b3e4041e0,0x407e47e046e073f,0xd20df0bbe01ea1e,0x40e043e05af0b1e,0x44e05ca00acf1b0,0xb550e0b551b0b3e4,0x6e083f40e00b2e00,0x1e51e0407e47e04,0xb0e00b0e056e01b,0x20e010010e048e0,0xe5114411044e060e,0x4104fe00b01e50b2,0xe01e51e041141141,0x7eb73b7db3b1e054,0x576655cb576eb0df,0x450c558b5712f571,0x955eb0df0c71c45,0xe04e500573e5404,0x2e090e090e010e04,0x70022f5b0062e08,0x42e05e40401e40e,0x500fe0755795591e,0xa5a756ca6ca5e01e,0xe23230e23230ca0c,0x770b223c6c0c6c70,0xc0c3c3c224554020,0x231e20023a0c20,0xb0e00b0e03c3e2,0xe0300220040e048e,0xe00b222e0b3e4044,0x31e04044223e406f,0x6ca0df7eb75e0a22,0x5715785f1b1b7655,0xfca0df0e56b5736f,0xc5955ca0df85f85,0x45485f5570e54040,0x71e5785f585f585f,0xe090e090e04e5005,0x70025f5b0040e018,0x755795593e4044e0,0x407e45e046e043e0,0xb0e00bbe01e51e0,0x20e0120010e048e0,0x20048e00b2e020e0,0x5e21144111e026e0,0xb0e00b0e09e2be0,0x20e0120010e048e0,0x2114411044e020e0,0xe23e0201fe00b05e,0x2e01e21e0401e212,0x92e043e065e0202,0x95e043e050e05b8e,0xe40401e473e068e0,0x55e0755795591e05,0x38e036e061e01e,0x18e00b6e020e02,0x3114411041e03002,0x111e3be00b220b1e,0x3e04b1e032234122,0x20e04b4e04be00b,0xe030020048e00b6e,0xe00b222e0b3e4041,0x61e0a22344223e4b,0x50e05b004be093e0,0x60e047e060e096e0,0x95593e4041e073e0,0x1e58e46e04007557,0xe00b0e00b5e022e0,0xe020e020010e048,0xe020e048e00b2e02,0x5e2114411041e026,0xe012e05e213e2ce0,0x1e13e0700665e092,0x1e11e012e07e1010,0x601e100fe0101e7,0x8b701708b42e010,0x500e50e150e05077,0x15176b18b1917505,0x11071518b117118b,0x55710e78b19558b0,0x1101010010010107,0x404411e01e561765,0xcb0df440eb44011,0x4054406164410114,0xe14174144166074,0x31f04010e01e64,0x175571e644110e41,0x41441e61400cb0df,0x1e6012e614004114,0x113e6ab2e4140071,0x641e66e235e21144,0xb11e20b2e2114411,0xe21e67e23e610e4a,0x232e21411411e212,0xe038e030e030e07e,0x321e031e0221e030,0x4e0b3e4044e031e0,0x223e406fe0300b22,0x23e032231e03044,0x260e03ae036e030,0xb114411047e033e,0x1413e0401fe0307e,0x1ea1e0304114114,0xe038e036e030063e,0x23e4048e024e0220,0xe206fe0301e20b2e,0x3e01e21e0301e242,0xe00b0e00b4e02002,0xe0a0e010010e048,0x7e0b114411044e0a,0x1411414106fe00b0,0x1b2e01ea1e04041,0x52e019e00b6e0a0,0xe5114411041e025e,0x46e031f44e00b05,0xe04041141141417e,0xb4e060023e01e51,0x20010e048e00b0e0,0x44114e020e020e01,0xfe00b03e20b2e211,0x2e24212e23e0201,0xe020022e01e21e04,0x7e0700660018e096,0x13e0101e77e101,0x107e1064e015e01,0x6b72e0100601e11e,0x6b4017050e050770,0x11707505500e50e1,0xb6b9116b6b03e0df,0x1755710e76b19556,0x16700710010106b7,0x116b11516b710170,0x561765117516b717,0xe010e090e093e01e,0x8e070e070e060040,0xe0901e71e6441144,0x401441441e61e092,0x6062e01e61e042e0,0xf10064e072e074e0,0xe01009e105fe064,0x1e10101e10101e1,0x2f33e01ae095595e,0xe020048e00b2e0e,0xe320e0300332332,0x42e030323244332,0x1e400fe01e0b3e4,0xe01ce0f2f13e032e,0xe1f5e10e01003e16,0x5593e1012e0101e1,0x12e01e17e013e09,0x8e00b0e00b0e023e,0x2f31e0321e010e04,0x144111e01e0b0e0e,0x11042e032e032231,0x22300fe032231144,0xbaaba0e21e032e03,0xe30e20ca0ca7a7aa,0x40440ab0b0bab220,0x34c0022332241c1c,0x7abaaabab0cab74b,0xa23a0ca0c11a77a7,0xeb71e3b322324ca2,0x50506655cb5760d7,0xf570e65515106066,0xb53b15153b0e5712,0x10eb70d59550d0e3,0xb0e5150e0515e510,0x1db0db401e571e53,0xa1f0606cf9096cf0,0x60665b500e565b00,0x60f11c191e1d0f5b,0xb115111c111c115b,0x6cf99101101c1518,0x552d95b556cf5b91,0x101101101001009,0x757555b515510e01,0xe010e0909010105,0x71f8b0066005106,0x919911004e101001,0x770171519e010019,0x4040101010113e0,0x505b0e016f0e0909,0x1040071e05b51e06,0x19e0905e9402e414,0x5b1e72e05b05b755,0x40e041e054e0d0f0,0xe004f2e090e090e0,0xe40e070065b001d2,0xe91e042e05e40401,0xf01e7be092e01e71,0xe06105fe076e0d0,0x1e012e05e10101e1,0x1e1be012e01e11e9,0xe040e041e012e010,0x62e014f2e090e090,0x1e40e070022f5b00,0x5b91e042e05e4040,0x5be092e075579955,0xe041e056e05b01e,0x1e060e090e090e01,0x4f16f1e014f1b,0x410e040041410e01,0x1e91e042e0414141,0x1f01e7be092e01e7,0x116066410076e0a,0x10066404e0df4044,0xe10e30e211011060,0x5b0e133e10e25b2,0xe100e15b011e211e,0xe109226d1319133,0xb035b10011000e10,0x11221131e1311025,0x4b43660663011e23,0x1512143e21166416,0xe2331151131e1225,0x24b12b0e15007212,0x122101011a2f1192,0xe2002120e1202012,0x166006481001e211,0x11409b440eb4401,0x37f4460660e40441,0x17414414400e1b8f,0x4010e0414140e14,0x59b44110e410002f,0x414eb10401755795,0x1e51400411441441,0x151400e1400a2f1,0x2e082e00b0e00b0e,0x1e010e040e07d0df,0x4af3af1e05af1b,0x5e0b114411044e01,0x46e093f40e00b2e0,0x4041141141417e0,0x900a6e0b1f01ea1e,0xb505101061e05b00,0x10b1101101010e01,0x13e010a1f12e099,0x220030e020e0101,0xaa15003e13020110,0x343010100eb40440,0x3e8f34300e301040,0x1e3434330411500e,0x33001e51e3114411,0x1030304104103300,0xe3230e03e344e310,0x7aaba6ca1e341412,0x722333e28ba6ba7a,0xaaba3ab0b38b8bab,0x341c3a3a73040773,0x230e2a322a3a8b11,0xaba6ca3322323323,0xe20200ca0ca5a75,0xab70e230e2323020,0xabaab20b22abab0c,0xb1c2245527402077,0xe20e023a0c20c3b3,0xe2322bb4e20e0231,0xe05b04b0b00b4b01,0x5e2b0f404b0f05b0,0xb0b4404b444b00e3,0xb4c0b34b0b0b3444,0xb22ab0b4b4b0b4,0x300400d0f40f1f4,0x3441c43402014014,0x4b422444c141c14,0xb04c1e234c1e230e,0x2202204042e00b00,0xb30b0b30e40e030,0x41134439e030030b,0x2202a2230030034,0xba0df4302030323e,0x40e635341166416,0x390e15b332620266,0x10b11ba0df3ba0df,0x1310e303301111f1,0x52e03e1311315b33,0x4fe0f1731e023233,0x1061e00b0122125,0x21e060030e066053,0xb000b30b30b0e10,0x10130e033e0a3f10,0x35001000e1311300,0xf0f0a23e03a3503,0x30048e00b2e02020,0xe0b3e4044e04b300,0x1e402fe032e01e31,0x301e31e030341e3,0x8e00b0e00b1e032e,0x44e0300220040e04,0xb2e00b222e0b3e40,0x4044223e402fe00,0xb0026e04b0a2231e,0x251e01042e00b00,0x307af3006600261e,0x6e03032e0b1140e0,0xa0e0311314141004,0x33e03a32e0203a22,0x1e01042e00b00b00,0xe01b51e023c1e025,0xe0b1140e0101d3c1,0x1414141419e00b05,0x2e0204ca22a0e041,0x1e054e041f04c1ea,0x10e048e00b0e00b,0x1004b1d1e021b1e,0xe05e0b114411044e,0x1411414102fe00b2,0xe041f01ea1e04041,0x1b0e01ae00b3e0a6,0x4411048e0284e05c,0xf40e00b2e05e0b11,0x41141417e046e051,0xf0f01ea1e040411,0x5ce081e00b3e0a7e,0x1041e025e010047f,0xe00b2e05e511441,0x141417e046e002f4,0x501e51e04041141,0x5756659b7eb7027e,0x6505086f1b1b76cb,0x6f570e6551510606,0x559b9b86f9b1e573,0xe510103b5eb79b59,0x6f586f15186f5572,0x150e0511e5786f58,0x9f9f01e571e570e5,0xd1f00665b0f9f90,0x500e560f40160f06,0xb00e1f1f5b60665b,0x91160f60f0f9f115,0xf9f5b91f9f99160f,0x60f5b19557c95b55,0x1011015b0011f100,0x1160f1a2f1015b01,0xf15b5160f6b160f,0x5510e0160f5160f6,0x90905757555b51,0x6005101010010e06,0x1e10e01015f6b006,0x410010100199199,0xe105b00a3f0e014e,0xe077017151001006,0xb009090101010113,0x6504040082f0e05,0x90e40e071e05b51e,0xe046e0440040905e,0xb75510e04e414141,0xf1f05b1e72e05b05,0xd0e090e091e054e0,0x40e042e073f2e01,0x93e4044e070065b0,0x40040092e01e71e,0xe71e0407e45e045e,0x5e01de076e0f1f01,0x1e11e93e1014e061,0xe18e013e010012e0,0x12e0101e11e0107,0x3f2e060e090e091e,0x25f5b0040e042e08,0x555b93e4044e0700,0x2e040092e0755799,0x1e0407e45e042e04,0xe091e056e05b01e5,0x661e040e010e090,0x63e010097f19f1e,0xe71e94411440082e,0x4414141e09092e01,0x1e71e042e0401441,0x51f07007ae0a3f0,0x1060e06011014b6e,0x12201e200e21101,0xb6e100e15b022022,0x1105e24b2114b10,0x1202201100110011,0x212e2125e1220220,0x11014b0be20e01e,0xe211011010e01,0x1102202202001e2,0x2e24b2114b10b6e1,0x11001101101e20b,0x1202012002200110,0xe20e01e212e2125e,0x1010e01011014b0d,0x1011024b00e21101,0x101100b22ab7e101,0x211223e102010101,0x2121012e0101012,0x1107e23e10110202,0x5ae2020220220110,0x331df6c5550f0b5,0x155db1b516050e35,0x300355cb55cb1b58,0x53c2b1b1b3c0e1b5,0x1b3b1b3b4e52520e,0xb220e5aa1b51b51b,0x3a0e5a5525521b51,0x21724b6c26c4b20e,0x24b32218b26b1271,0x6c4c4b3324b32332,0x6b6b8b8b7dc4c74c,0x6c4b734b33e28b8b,0xb8b6b6b8b8b74b4b,0x734b3e34b3ab0e38,0x6f0e3b2f8b7d6f6b,0xc344f1e35b3e373c,0xb20e30e23b0f3e30,0x14b24b127272ab2a,0xd2f74babab4b32a2,0x220c44f44f0c7b3f,0x4bab0c4b74bab73a,0x7c3f44f73aa34bab,0xf335baa5b3c2f0c,0x7751757153b0faab,0x22f71f7753e62d75,0x5f3f07750e67705,0x8b60c6db8bdb8b77,0x3e7557db8b8bdb8b,0x5578b2d2d8b1e6db,0x757577be61e72d77,0x5775770e6c2f7b2f,0x151550e366f75775,0x1e74e37311b57155,0x1b6b6b1b1b51b1b5,0xb5a1b51e3eb2e31b,0x23220e33b1b773b1,0x2e371b571b51e373,0x31b1e38c3e351e37,0x373116616770f74e,0x766700211723054,0xf56f31b1bdc6304,0x6b6736cdc6c70f37,0x31e67636333e661f,0x1b6b8b6b8b31bdb3,0x6f7337533661b31b,0x7321e6226722766c,0x51e686a66aba5aa5,0xe6aa0588aa51a5a1,0xb1b6ab1e63050a30,0xb2b1b3c1b1bdb6c1,0xee63aa3a55a2b3c1,0xdb1b1bdb1b1b3e6a,0xaa30ea1b3aa551ba,0x20e626b5fa1ba5a5,0x167667c757753a53,0x5f775b7f757751e6,0xf07750e6770525f1,0x7f7c67c1e6770557,0xb7c7c6b7c7c6b6bb,0x60c661e77c775576,0xb2e670e675e661f6,0x7b7f0e755b7f71e6,0xe6c3f7d6f75753e,0x5bc7759775577577,0x151e6768c71511b7,0x7058071b75170507,0xceb1b1b8c8cfcf0e,0x1b1bbc3e75571e68,0x8c71b7558c71e677,0x3b1b1b3b1b1b771b,0x71e672e673e6761b,0xea0e6571b577575,0x53a3a05aba0ba0b,0xacbaa1a2ca2ca1a,0xa0a052588aa252a5,0x6c1b1b5ab1b1b752,0xab3c5ab53c1b1bab,0x5571b571b52ea55a,0xc51ba55a3e57557,0xa1b0ea551ba0c1b5,0x5aa5ca1b55a5a51e,0x11778b7115a5aa5a,0x51e1058b0e790e7,0x70511776565070e1,0xb5176b18b18b0e10,0xb1171171518b8b18,0x175578b558b51158,0x5115115151515177,0x750e1751170e5751,0x303373e303660e31,0x30e231e22e31302e,0x25e10e20e1ab110e,0x711e310e35c71121,0x2274e11e372277e1,0x11221135c312e311,0xe33b6e32323311e3,0xe751e234e235e21,0x28b8b6b6b8b8b5ab,0x7757751e31e2ab2e,0xc2e2351e31e212e2,0x31e23a1e31e28b22,0xe1056b0e790e77e2,0x70e16b71e177051,0x7511070511776565,0x6b116b6b50e0df11,0x71177175576b550e,0x715171517515156b,0x17516b71516b1751,0x51170e57517116b1,0xc1e1fb92e1750e17,0xe1bcf2e182e12afb,0x17d3e10e06b16160,0x7001175579556b3e,0x1e100be100bc11,0xe1000e105011e511,0xa110110071070e00,0x2c2c1101102b0b0b,0xb112b03002322311,0x33223112c2c1102,0x302064f10f2f1030,0x12003300332231e0,0xe6f58f114bab1105,0xb4f198f4c10e25e1,0x9d58f22115112d5f,0x1e15b14c1e158f9d,0x5b3e144c5f51b574,0x11d3f1158f58f0e1,0x11b3f75b75b8e14c,0xd0df1b0b1b0b0e1b,0x1b11b0511b11b05f,0x252a50a11b2c1b2c,0x525cb1b1b881b1b,0xe1b50e1b5b521b0a,0xbaaabab55ab1b554,0x5a7e51b1b51b1b5a,0xe1b551e1b550e1b5,0xa1b5a51b51b1baa1,0x1e15a5a5a51b5b5f,0x515011081f9981f,0x60e171f8b74f0e67,0x81f2dae165b05b06,0x81f181f81f8b81f1,0x8b78b2e150e178e1,0x80f0e15b3e15b2f7,0xd81f81f11db80fdb,0x1e10581f81f92d92,0x5b84f5b656750705,0x2d161070561e122f,0x118b1515bfd180f1,0x580f1180f110c115,0x5581f2d5b555b511,0x115151517712d81f,0xb5755b5151150e15,0xe1750e17515c2f75,0x2b2b4b3130056632,0xe201e16051e104b,0x1225151200221427,0x115113217212e21e,0x4f114b224b0e1533,0x22122e13e212211a,0x12121272270e20e1,0xb4bea0df31016631,0xb1e101ea0df2b4b2,0x2294f5b27273e105,0x125e10e2ea0df4e1,0xb132e131f6f5b112,0x25bae15b225b7e15,0x4c6d2124e1229e12,0x10151e15b14c4c9d,0xb3e1444c51b5741e,0xe14c6d11ab116d15,0x312271e15b5e14c3,0x1322123313310e21,0xb4b11d2f74c74c3e,0x246b6b404404c0b0,0x4b34b04c00e2333e,0x4b4c34bab38b8b4b,0x3f374f1af4b34c4b,0x72f35b3dc4c1137e,0x322b0f38b8b1130c,0x34c323232232320e,0x4c4b4b34c0e3224b,0xf44c074b4c0bab0b,0xc72f1c4c40c074c5,0xa00e20e30e244c1,0xc4b74b4bab4b733,0x4c4bab4c4bab4bab,0xf73aa3ab4b224bab,0x707f784f0c7e5f72,0xaa5b394f724b274c,0x4b4c10c72f14c35b,0xab0f34b4b226e0df,0x34b24b0e20e3b0fa,0x9f99c9f32a23322a,0xe6301e1604c1e10c,0x20e121200543e3f0,0xc9f0e15b60063326,0x1c4f11c9fc9fab11,0x31310e31e15b1e31,0xc6f70e32323133e1,0x322312212d5fb4f1,0x10ab0b0bab332531,0x300a66301e10071e,0x6200100266560063,0x11ab11abaab0e172,0x310e31e1a3311f5f,0x3aa0e32e1311310e,0x32121217f1a33232,0x14c2bab2b4c4b51,0xaf24b2e23e100e1,0xe24b2e27e15b12e2,0xe2123e1212e27e11,0x2e2339e21e11e212,0x1e1605b21f9921f,0x6b1af0e6705151e1,0xb65b05b0660e115f,0xf6b21f121f7c1e15,0x1c4f2e121f121f21,0x8e15b4e15b0e15b1,0x6f76b76b2e150e17,0x7c21f21f15b3e15d,0x1605b521f21f97c9,0x1e1fdfd0581d3f0e,0xe5f5b6567507fdfd,0x561070561e125f5b,0x7c11fdfd521f115b,0xf5521f7c5b555bfd,0x515fd5b117717c21,0xf151a4f115115b51,0x15b51fd6b15b51f5,0xfd11fd11fd51fdfd,0x515c3f75b5755b51,0xb0e14b0e1750e17,0x3e2025e102e100e1,0xe202203e202e2121,0x1e15e24b27e15b10,0x23e13e212e24e14b,0x218e23e11e212e21,0xfb0df1e1fb99e15e,0x16100e102e10106f,0xe508fe160e101615,0x13e5ce1fb0df1e15,0x2e304e3152e151e,0x7e1515c17e312e36,0xf5e1ed0df11e51e3,0x1e31e1513e31e1d4,0x514e351e35e11e31,0x8fbb0df1e1fb95e1,0x8e1601e180e101c,0x51e160e101615161,0xe1bb0df1e15e57e1,0x3e502fe1d4f5e156,0x4114114152e151e1,0x14111e31e41e3114,0x14115e314141e341,0x3b13b13b100fe341,0x51e13b1513b1519b,0x13b553beb550d511,0x1e52e15151515177,0x8b3b56b13b511751,0xdfeb1e8b1518b3b,0x6562d55da0df8bda,0x58b7570575515155,0x1e511572e571e55b,0x8b11da0df1912fe1,0xe102e12d552d8b55,0x50e15b11700fe100,0x3b15153b5e157575,0x778b9550d3b3b53e,0x565610108b750d8b,0x155616005656115e,0x5677565651150505,0xb13b13b1572e573e,0x515513b511551153,0xd551151e151513b,0x78b11e5eb2e592e5,0x51551105110510d7,0x6500e5655e151515,0x155113e511050511,0xb0e1eb12fe11e50e,0xf1e18b8b559b0df8,0x16ae12d552d19b0d,0x160e16161174e161,0x75561e163e13b50e,0xd12debee15b11575,0x5e1719552d52d52,0x115b5153e151e101,0x5e156050656571e5,0x3e10165b05066115,0x901591991100110,0x55b01015151be090,0x10e0163e0510e05,0x145bac41c4945b0e,0x45b544db1c14db1c,0x40fc041c4541c8b4,0x6f99a6fa6f0440fc,0x5b595a6f5b99a6fa,0x140090099552d99,0x404044004400140,0x5b656518b1e05005,0x7512f5651e068b5b,0x5b51e071f8b5b575,0xc4acac41c4945007,0xc40fc041c4741c41,0x72d9a6f9a6f0440f,0xb040404040900997,0x1f84f77e4f05b005,0x43b43b470075b007,0x45443b514551453b,0xd504404004545454,0xd95e50d592e50,0x404401400140090d,0x6510e5654e040404,0xe51e04e5651e065,0x2e05e10101e15500,0x12e01e195595e01,0x12e012e01e104fe,0xb48b4940e064f010,0x8b71477148b45476,0x408b407048b74754,0x5792e78b79558b04,0x14004040700775,0x1705005040040014,0x757558b5657765,0x51e07151e0170e05,0xb553b8b558b0ffe1,0x109e171e17170e13,0x17100e11e55e100e,0x511610161e171e16,0x42e07e40401e43e1,0x53b95591e042e010,0xee092e09092e03b5,0xf3f05b01e584e06,0x53e062e022f05b3e,0x40401e40e062e010,0x5e51e042e012e05e,0x504fe092e092e090,0xe05062e052e0501e,0x46c40b40e012e062,0x340204332233e03e,0xb93c96c93c0e45b3,0x405b3c014101e495,0x6e41415b2e44c40,0x44c773c100115510,0x42e0df0e40b1e400,0x4f8f42424340e08e,0x1d05b344004b0403,0xd996c993c3e400e4,0xe400e4040049776,0x4041d01d1d004400,0x1441401d44040404,0x4c771b73c44006e4,0xe150e14004140014,0xf217e2125e10e250,0xb2e27e1515e3dd0d,0x38e2125e11e31e2e,0xe21e31e212e2123e,0x25b0e40b0e45e234,0xe2442e065b68e40e,0x343005b040335b41,0x993c3e400e45b05b,0xe4030039226d996c,0x465b0044000e400,0x5b440404044025b,0x4344220e414414,0x32200634c1e2334,0x2e23e40e252e420,0xe45031e033e21e,0x91f31e292e23e4,0x22000e400e4034,0x1204040022022022,0x64e230031e242e2,0xe02031e922001e20,0x92e05e30012c2c11,0xe07993391b1b9009,0x31e0331e01b06b2,0x73031b1b1c331cde,0x301e93e037733f4f,0xe70e31e1c1e020,0x1e91c9093e09094e,0x1c0e01cce01e797,0x1c01e71c708fe030,0x6c0b90b978f3c7e0,0x11b0011b11b0078f,0xe30e011b2c3c2c6b,0x5b0631e060e32320,0x1b6b91b1b08c1b1b,0x39556d92e378f31b,0x3005b1b05b1b0300,0x50303050505b3003,0x551b1b1c2e38c303,0x327f331b00336b1b,0xf3000e31e01e370e,0xc8c08c8c078f9978,0xd030038c7338c1c1,0x8c91c98c8c08c991,0x1c01c0300397778f,0x1d5b08c05b07070,0xc008c31c8c778c8c,0xe253b2252b300338,0x5a0e56a65651e201,0x2b72b72b23b3b2b5,0x60e20205526fe7f5,0xe3b23b2155a5656a,0xe2a1e20202202e21,0x6563311e42254540,0x7243e2424636141,0xb4b0e45334050430,0x7f44929224b2b4b2,0x272014101650443,0x441411e422020424,0x125b1e2004424422,0x20045b0e271e2002,0xe40e270e40b0e424,0x40340e070e47436,0xe470e8f3440047f,0x97272794b94b3e40,0xe40b8f0e404004,0x404b200220044047,0x1e4223e4044040,0x44200494f7272744,0x61e53b2e5cb54200,0xcbcb5cb1e50e65ae,0xeb2e59b5cbeb1b1b,0xb5eb779b9b2e51e6,0xcb51e6cb610e515c,0x51e6561b71bcb1e5,0xf53e651e61545451,0xcf8e12cf2e11e526,0xe10e612e61180e1d,0x6112cf1ebae187f1,0xf1e17c557c1e62cf,0x6169e11e6166e12c,0xe674e6a4f0e150e1,0xe173e1a2f1e16612,0x1e17116180e1616a,0x70e1eb559b7e1faf,0xcfe171175571171,0x1e1575526f561716,0xe0302e151e140e17,0xe030e030e033e030,0x5b2e020e030e020,0xb70b90b93e4041e,0x1e0307e407fe00ba,0x32e039e036e01e3,0x51e33e4041e05b4e,0x103e41e306fe01e,0xe00b0e096e01e31e,0x1e08c31e02c0e018,0x1b09be020e030e02,0x755792e31b1b991b,0x551b1b1c2e30afe0,0x7e01e3731e03071b,0x2c2c115a8f117cf5,0xf11c8f111e35e211,0x31e212e21e35e206,0x55a1e37e171be21e,0x1e12b2e1ab11e30b,0xe31e1a13e31e12af,0x5e1311e33e16e311,0x121a11e320e328e3,0x9b59b119b513320e,0xbeb559b9beb11b6f,0x153b3b11771eb55e,0x12af119b1519b515,0xb6f9b1516b1e90df,0x5117511e52e19b51,0xc1b1b6c576c2b717,0x33b76b3b25529553,0x6322560e327f370e,0xc551b35335050556,0x51e351b351b33c3,0xe0900b0e0352e30e,0x1e31b1b991b1b093,0x30010e02cce07557,0xe304fe067e03008c,0x31e03071b551b1b1,0x1b6cb1e61e35e01e,0xc5953c1b1b6b6b1b,0x33b31e61e3755793,0xe6332322e323224e,0xc3c52c51b0e6304f,0x31b1e371b551b1b2,0x1e61e55e350e30e6,0x21b1bebeb1b1b6eb,0x2e51e21e71e2eb2e,0x3e61e564e265e23b,0x2e20e67661e264e2,0xe271b71b1e21b2db,0x5e0df1b1b755e211,0x270e1eb5e1611e65,0x5e10e20e6171e172,0x1b1161e261101818,0xe6222e616e611010,0x2127e1225e12e611,0x72712110e2f6f711,0x3bf1b1bcb573bf2b,0xb255266f5566f955,0x30202230303b76b3,0x62263327f370e22e,0x15135331e5101055,0x351b36b551b30c2c,0xf72e3754e30e051e,0x1b1b51b1b573bf3b,0xdb0df46f1b1b6b6b,0x1b55e346fdb0df55,0xe33b1b76b3b1b51b,0x3f4f32322e323220,0x51555b1b55b1b51e,0x36b15511b355e315,0xe351e37331b5e3cb,0x1b1b093e09090e05,0x7755973e31b1b99,0x8c3001b0e06bce,0x51b1b1e3be03ee03,0xe0303e31e03071b5,0xb90b90b944044048,0x140016f42e00b90,0x21e040405b1e046e,0x441e0221e0141e02,0x4141020e03003020,0x7aa71e015510e05e,0x93e4004041e047e0,0xf4be00ba0b70b90b,0xe01d4e045e040004,0xe040e020e040e041,0x4b2e05b0e030e020,0xe07aa71e0407e400,0xb1b3e4004041e04b,0x92e00b5571b0b551,0x42e042e014f47e0,0x20e040e041e05b4e,0x25e030e020e040e0,0x1b01e51e0407e400,0x8b74b4b6c4b756e0,0x30b0e38b8b6b6b8b,0x22ab3c6c6c3c334b,0x4f8b79af6b71e36c,0x73c7dc733034303e,0x1c1e38e0df1e3722,0x8b3c18b6b13c3343,0x23b0f1e36b8b228b,0x1e30e232e24b330e,0xb3c1b1b6c5232322,0x232553c553c2b6c2,0x551b3c3b6b3b3e53,0xa05a1b1b51b53c3c,0x55250e6521b51ba5,0x6c4e5a0e53c1b55a,0x1b3c0b6c0b3c0e1b,0xb530300e1b3c3c1b,0x11b1551b4c0e1b51,0xc31b1b0ea2558e1b,0xb51b51baa3350603,0x1ba1ba1b55a3c0e1,0xbab0bab1b1bab7aa,0xccf0c7aab6caaab0,0xba1b5a5cb7101077,0xa1b0c0c1c11c1551,0x1b2550ea1ba1b0ca,0x52ea55150a0a11ba,0xb5c5aa551ea1b1ea,0x1bcb6c1b1b5cb1b1,0xf6c0b6cab0df3c1b,0xab3c553c0b3cab0d,0x5cb1b56caaab6c55,0xe531b0531b05cb1b,0x11b2ccb11b1b55a7,0xe1b0c550c1b2c3c,0xc1baa1b1b0c1b55,0x5605ca23c0e1b0ea,0x3c1b5a5a1b552550,0x4b4b6c4b55a5a5a5,0x4b24b6c4b6c0c4b5,0x1e23c6c6c3c0b2e2,0x2f0c536fa5f53aa3,0x3c56af54200e2021,0x1c2e242355a531e2,0xdf23c3b0ca5f3b3c,0x3b0faab0f31e27e0,0x20202234e202e232,0xab1b1bab55e2bb8e,0xc55ab2baaab0b55,0x532325510105567f,0xb3ba3b50c1c1511e,0x282cba0e5a1b51b6,0x5050511b55252005,0xa55a552aa5252551,0x404b444b0a526625,0x34b30b0e3446b0b4,0x2ab0b4b6c0b4b3c3,0x15f4034b00330b2,0x1403300430071f4,0xe305b0030402014,0x443c146b1433431c,0xe03b0f00336b422,0x31e230e24b31e233,0x4b003322004b04b0,0xc96f196f9d1e15c2,0x6f96f0b96f0b96f5,0x14c3e1aaf1196f19,0x6212401fe130301e,0x109f51105021265c,0xa25c23c11d5fb4f1,0x23e151b75c71b0a7,0x754f1e0f11260502,0xba0b0eab1ab0b1e1,0x101177f11a1aab0,0xfe130301e171,0xa5116562126a6212,0xea2a23c1117fa11,0x2210010051b1ea2,0xe150f0f0a012605,0xc0df510c0df7e10,0x87f0e101500115e5,0x1011501101100e10,0xfe106006010101e,0x50e152e10e011000,0x160061210e02013e,0xb0e30b333e4041e0,0xe00b032e0300b220,0xe0304422441e30ef,0x2002032231e01032,0xb1e022e022e03020,0xb3444b0b4404b444,0xb0b22ab0b34b0b0,0xf4057f400b4b004b,0x1c31e040203040f3,0x34100144b4224434,0xe15b020030e24b22,0x24b2114b10b6e100,0x1014b00111e20b2e,0x2200110011001101,0x100102202201200,0x111e21212e2125e1,0x20207e20e01100,0x22003e20e02019e2,0xb22ab7e100e14b0,0x1011011014b0011,0xe101001011024b01,0x11220e1001e1223,0xe45b24b00112201,0xf95b963f963f963f,0xf444b40b44d8f463,0x3c014105b3c044ba,0x2e0ae41414e4041d,0x2421d43c10011551,0xcf40045b776af3e0,0xe40250402244229,0x400b000b0b332e0b,0x40433e0145e019f,0x30e433441411e030,0x21e036630040040,0x31e03a3a6053e02,0x500200a2023e07af,0xf9963f3e400e41d0,0xb2e48cf463f49963,0x40400497770f4b40,0x4001d000e40caf0e,0x441404004040402e,0x1b7dc0e04400ee41,0x48af414001407f77,0x2f040e0bb31e4242,0x440ab44704004249,0xe30bab0bab446b0b,0x30ba22aba33a30b0,0x4040740740330a0,0x304404203300430,0x343a0e36b46b40a0,0xa1e3a0033a422443,0xe022001e323231e2,0x444b0220e0200e20,0xb0b4b444b0b4404b,0xf4030030b22ab0b4,0x4020404022f4025,0x2441c41c405b005b,0xb2233ac00ac34b42,0xe4041e0200320034,0xb00b2e00b224e0b3,0x223e40afe00b2e00,0xa22342e042e04044,0x3023e022e04b04b0,0x5e0b3e4044e022e0,0x7f40e00b2e00b2e0,0xe01d0e042e046e09,0x3342e042e0407e44,0xa2e05b2e04b2e0aa,0x100e1505b0e022e0,0x5e51c0df5115156e,0x11011011c0df0011,0x1011011021002100,0xe010003fe11e010,0x5211e02161212161,0x14015000e11e013e,0xe00b000b0332e0b1,0x31414181e061e046,0xe052250040010311,0x531b01b3e0606032,0xe030e0363e0331e0,0xb0330b0b550b0e41,0x145e0daf400b000,0x41411e030040430e,0x6336004004034434,0x532023e0605032e0,0x20050323e0331e0,0x15150e11e57e1510,0xe1dcf2e171e11e51,0xffe121012105e152,0x12162e11e5210120,0x151e121010121012,0xf2b1170f370f0e15,0xeaf117395570f570,0x6501e15331313311,0x37e131310e30e101,0x363750e321323231,0x221209f511e36506,0x2230e10202216561,0x6050663352e32313,0xa1e11e53e100e150,0xe101105010b2e51,0x1101101500e10faf,0x1030030100100110,0x113e5153e100de,0x210e0201e10e015,0xb550b114411041e,0xcf44e00b2e00b02e,0x14114141de046e0e,0x5a5a1e012e04041,0xe014e0a01b2e052e,0xeb1b1b5ab1b1b751,0xa55aeb55ab1b1bab,0xb51ea0b0ea0baaba,0x757571b75fcf0c71,0xa053a02e58c8c755,0x1ba1b551ba55a553,0xba2ca1a2ca10ea55,0x5cba1b55a551ea1,0x250a258a5a5a25aa,0x41e025050a2a5a5a,0xe0b50b50b1144110,0x2e00b00b2e00b550,0x1141141410afe00b,0xb01e542e012e0404,0x53e022e08084e01,0x3353e4044e022e0a,0x6e00bf48e00b02e5,0x43342e063e042e04,0x5035351e012e04e,0xb119b52e068e056e,0x59b9beb1105f9b59,0x9b779b1eb55ebeb5,0x515153b811819b11,0xdf1bcf119b1519b,0xb5145f9b1516b19d,0x79b5117511e52e19,0xcfeb0e6b5cf51e1f,0xb566b57c555cf6b5,0x6b0e515155656cb6,0xb1516b1b6b1b6b55,0xb7570576b6b56b56,0x511572e571e55b56,0xb115cf19ae15c11e,0x105e17c557c6b556,0x6fe15c4e1610180e,0x15757550e15b1171,0x6b9559b6b6b9b55e,0x103b56b759b6b77,0x526f2e5656cb7561,0x71b6b56b1516b557,0x656110e576b56b1b,0x1150505155616005,0x72e573e567756565,0x6b116b6b59b110e5,0xe5eb2e592e59b56b,0x1053b5119b776b11,0x1515515515511051,0x155116b51516b115,0xe15516b515516b51,0x10505116500e5655,0x111e50e155113e51,0xb0df6b0e1eb9e15c,0x18b0df1e16b6b558,0x60e1600fe17c557c,0x161170cfe15c1161,0x163e19b50e160e16,0xe155b1157575561e,0x557c57c57c17ceb1,0x50e1511eaf2e1719,0x5ce154e1016500e1,0x6571e5115b5153e1,0x661155e15605065,0x1591991e1065b05,0xe014e04100109009,0x100107e11e060051,0xe0555b0101515100,0xb0e010e0163e0510,0x44acac034f445b05,0x4f34f9934f34fac9,0xc995b59534f5b993,0x400ac5b490099557,0x44001465b008baf1,0x5037f4045b04400,0xac14acac05b5019f,0xc445b544ac6b14ac,0x4ac00ac44ac54aca,0x6b5b5b656516b0e0,0xb5757536f5651e06,0x50075b51e015f6b5,0x944acac034f441d0,0x99777c934f934fac,0x1d0caf40acfc4900,0x7f05b0b8f4041d04,0xcac4ac4ac01d5b09,0xaf4ac00ac44ac74a,0x75b0015fe5f779,0x94448f9b09b44507,0x95e59b592e59b59b,0x14003b5499b009b,0x540450440440140,0x4551448f5050daf0,0x55448f5455448f51,0x6510e5650e040044,0xe51e04e5651e065,0x95593e1011e05500,0x13e013e012e01e1,0x107e14e06b0df7e,0x2e012e01e11e012e,0xdf4471e0f2f01001,0x56b6b9446b6b01e0,0x7755792e76b795,0x400140040406b747,0x7050740045c7001,0x477146b74546b075,0x747006b447546b71,0x757556b56577651,0x1e07151e0170e050,0x75576b556b7e1715,0xe178e171e17170e1,0x510fe1610180e102,0xe171e1617100e11e,0x41e03e1511610161,0x92e0755795593e40,0xae046e040092e090,0x42e0407e40060e08,0xe057f05b01e512e0,0x53e062e025f05b3,0x5e53e4044e062e01,0x6e040092e092e090,0x2e07e49e00bf1e04,0xe052e0501e512e04,0xb0e012e062e05062,0xcf4cfcbcb1b1bcbc,0x5bc1e69bc4cf5954,0x1b4cfcb6b776bbc5,0xb611bcb5151ecb1b,0x6b1bcb55cbcb1e6c,0xb1bcb1b1bcb71bcb,0x5516b1e6761b3b1,0x5cbcbd4f155070bf,0x577e671e6cb501b0,0x10e65cb1b567f757,0xe668f61168f19d6e,0x8f50f68f1e168f11,0x6166e168f1e150f6,0xf0e12e61600fe11e,0xf2e614e6c4f0e1ea,0x61e1aaf16612e661,0x3cf197e111f1e16e,0x11977bc1e63cf611,0x67e1003cf113cf00,0x11001e1005e11e61,0x8e6f5f0e170e10e0,0x1161e00e60e06067,0x60110077f11a3f00,0x17170e11e6b3e10e,0x12fe173e1bc11e71,0xe175e11e711711b,0xfe172e171e160e14,0x117170e196b96b01,0xe100bc0e107011e7,0x7162e1001e10004f,0x10011700111e761,0xe10e070a7f3e10e,0x5cd9f3e811011007,0xbcd9f77d9fbcbc5c,0x77bcbcd9f77d9fbc,0x7f5c77ccf04fe8bc,0x5c7777f5c5c75c76,0xf7ecf0e7676770e8,0xb955e9f881188751,0xf11e9f00e9f1955e,0x818818181e9f00e9,0x11e5180081100118,0xaf11001131f0087f,0x880160061102f00f,0x9075579559441144,0x141492e092e092e0,0x42e042e040144144,0xaf2e052e01e512e0,0xecf073e07062e0d,0x84e067e013e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 215 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w294,w30,w0,w3,w2,w1,w4,w6],[w295,w30,w0,w3,w2,w1,w4,w6],[w75,w14,w0,w3,w2,w1,w4,w6],[w76,w30,w0,w3,w2,w1,w4,w6],[w76,w14,w0,w3,w2,w1,w4,w6],[w76,w0,w3,w2,w10,w1,w4,w6],[w76,w0,w3,w2,w1,w4,w6],[w30,w14,w0,w3,w2,w1,w4],[w30,w14,w0,w3,w2,w1,w4,w6],[w30,w19,w0,w3,w1,w4,w6],[w30,w33,w0,w3,w2,w1,w4,w6],[w30,w0,w3,w2,w12,w4,w6],[w30,w0,w3,w2,w1,w31,w4],[w30,w0,w3,w2,w1,w4,w179,w6],[w30,w0,w3,w2,w1,w4,w6,w28],[w30,w0,w3,w2,w1,w4,w6,w51],[w30,w0,w3,w5,w1,w4,w6],[w14,w77,w0,w3,w2,w1,w6],[w14,w19,w0,w3,w1,w4,w6],[w14,w41,w0,w3,w2,w1,w4,w6],[w14,w33,w0,w3,w2,w1,w4,w6],[w14,w110,w0,w3,w2,w1,w4,w6],[w14,w0,w3,w84,w2,w1,w4,w6],[w14,w0,w3,w2,w10,w1,w4,w6],[w14,w0,w3,w2,w12,w1,w4],[w14,w0,w3,w2,w12,w1,w4,w6],[w14,w0,w3,w2,w11,w1,w4,w6],[w14,w0,w3,w2,w11,w4,w6],[w14,w0,w3,w2,w1,w31,w4,w6],[w14,w0,w3,w2,w1,w31,w6],[w14,w0,w3,w2,w1,w4,w6,w28],[w14,w0,w3,w2,w96,w4,w6],[w14,w0,w3,w5,w1,w4,w6],[w97,w0,w3,w2,w1,w4],[w97,w0,w3,w2,w1,w4,w6],[w40,w19,w0,w3,w1,w4,w6],[w40,w41,w0,w3,w2,w4,w6],[w40,w110,w0,w3,w2,w1,w4,w6],[w40,w0,w3,w2,w12,w4,w6],[w40,w0,w3,w2,w1,w4,w6,w28],[w40,w0,w3,w5,w1,w4,w6],[w134,w0,w3,w2,w1,w4,w6],[w77,w19,w0,w3,w1,w4,w6],[w77,w41,w0,w3,w2,w1,w4,w6],[w77,w0,w3,w2,w1,w4,w6,w28],[w77,w0,w3,w5,w1,w4,w6],[w15,w0,w3,w2,w12,w1,w4,w6],[w15,w0,w3,w2,w1,w4,w6],[w119,w0,w3,w2,w1,w4,w6],[w19,w0,w3,w10,w1,w4,w6],[w19,w0,w3,w12,w1,w4,w6],[w19,w0,w3,w1,w31,w4,w6],[w19,w0,w3,w1,w4,w6,w51],[w227,w0,w3,w2,w10,w1,w4,w6],[w41,w0,w3,w2,w12,w4,w6],[w41,w0,w3,w2,w1,w31,w4,w6],[w41,w0,w3,w2,w1,w4,w6,w51],[w33,w0,w3,w2,w10,w1,w4,w6],[w33,w0,w3,w2,w12,w1,w4,w6],[w33,w0,w3,w2,w1,w31,w4,w6],[w33,w0,w5,w1,w4,w6],[w110,w0,w3,w2,w10,w1,w4,w6],[w110,w0,w3,w2,w1,w4,w6,w51],[w126,w3,w2,w1,w4,w6],[w0,w260,w3,w2,w1,w4,w6],[w0,w112,w3,w2,w1,w4,w6],[w0,w104,w3,w2,w1,w4,w6],[w0,w3,w199,w2,w1,w4,w6],[w0,w3,w2,w86,w10,w1,w4,w6],[w0,w3,w2,w86,w1,w4,w6],[w0,w3,w2,w10,w1,w31,w4,w6],[w0,w3,w2,w10,w1,w4,w6,w28],[w0,w3,w2,w210,w1,w4,w6],[w0,w3,w2,w285,w1,w4,w6],[w0,w3,w2,w12,w1,w45,w4,w6],[w0,w3,w2,w12,w1,w31,w4],[w0,w3,w2,w12,w1,w4,w179,w6],[w0,w3,w2,w12,w1,w4,w117,w6],[w0,w3,w2,w12,w1,w4,w6,w28],[w0,w3,w2,w12,w1,w4,w6,w51],[w0,w3,w2,w11,w1,w4,w6],[w0,w3,w2,w11,w4,w6],[w0,w3,w2,w95,w1,w4,w6],[w0,w3,w2,w115,w1,w4,w6],[w0,w3,w2,w1,w31,w4,w293,w6],[w0,w3,w2,w1,w31,w4,w6,w28],[w0,w3,w2,w1,w31,w6,w51],[w0,w3,w2,w1,w212,w4,w6],[w0,w3,w2,w1,w53,w4,w6],[w0,w3,w2,w1,w4,w213,w6],[w0,w3,w2,w1,w4,w292],[w0,w3,w2,w1,w4,w292,w6],[w0,w3,w2,w1,w4,w6,w108],[w0,w3,w2,w1,w4,w6,w58],[w0,w3,w2,w1,w4,w6,w28,w51],[w0,w3,w2,w1,w4,w6,w133],[w0,w3,w5,w10,w1,w4,w6],[w0,w3,w5,w12,w1,w4,w6],[w0,w3,w5,w1,w31,w4,w6],[w0,w3,w5,w1,w4,w6,w51],[w0,w374,w2,w1,w4,w6],[w0,w5,w1,w4,w6,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 215) (nx := stop_x_8) (decHints stop_P 10928 [0xb0e00b0e0bb0e0,0x200d2f20040e048e,0x8e030e030e0bb0e0,0x221e04b20030e03,0xb2e23e4044e0320,0xe242e206fe0301e2,0x20022e01e21e0301,0xe00b0e00b0e064e0,0x21e0c2f60040e043,0xe060e0c6fa1e0c3f,0xe060e032e030e030,0xe030e0160030e030,0x2e6114411044e030,0x63e0401fe0302e0b,0x1e61e0304114111e,0xb1e064e030062e0,0xe043e01af0b1e02b,0x4f16f1e0bb21e040,0xe0f4f0e014fa000,0x3d0e082e00b0e00b,0x92f1b1e010e040e0,0x44e010083f73f1e0,0xb2e05e0b1144110,0x417e046e082f40e0,0x1ea1e04041141141,0xb0e021e0a6e0d1f0,0x40e048e00b0e00,0x30e020e0300b2f3,0x30030e038e030e,0x33e4044e0331e032,0xe0300b220b0b3232,0x30442244322306f,0x24e030022e01e21e,0xe048e00b0e00b0e0,0xe03300f3fbb0040,0x48e00b0e00b0e02,0xb1fbb1e0bb20040e,0xb220b3e4044e0300,0x2fe00b2e00b220b0,0x1e04044220e42240,0xc62fa026e0bb01e2,0xcb76562f6c2ba2b6,0xcdbadb0c3ba65cba,0x81df2a2f232323b0,0x2f6c62f50e23232d,0x6c62f6c0c0c562f6,0xa35e20b2e262f20c,0x2d0f0c593f85f53a,0x355a535e24200e20,0xb9f2e20c21c2e242,0x4e23b9faab9f31e2,0xb0b62f002fe20223,0x80806062f0b2b02,0xb1fbb849c09c4806,0x462f02200e32bfbb,0x2bb441c0b44062f4,0xf4030030b22ab0b2,0x40204020a1f4041,0x2244bb22405b005b,0x1e23b9f00b9f31c4,0x2067b60020032003,0xe05b032b02b3020,0xbbe1f33b3033b05b,0xb00b0cf033202320,0x435f060e0600cf0,0xf1fbb202bb2035f4,0xb4400cf440cf00e3,0xb22ab0b22bb441c0,0x4020f0f4011f400,0x21c42244bb224402,0x20e060e0bb0e01e,0x38e030e030e020e,0x331e0321e030030e,0xe048e00b0e00b3e0,0xb2f31e0621e040,0xb323233e4044e03,0x4fe032e0300b220b,0x2e03044224432230,0x20e0e1f0301e23,0xb0db4803020e0303,0x9f9fb0fb989f084d,0xf0651f6606060608,0x60461df73b03b7a1,0x41c3e6a0f6db4946,0x660db40db04db47,0xf0089f997789f1e6,0x6006060606060989,0x2f71e6051f2e60,0x400343481007f0f0,0xf4402b440313131f,0x608640600e601b0d,0x224061611404410,0x274410b441220742,0x61e266414141410e,0x4100d6f040310e06,0x26114411040e6033,0x1b0df19727279626,0xe60b3f46601400,0x4060200220066026,0x1412211622600e60,0x160e20161e214004,0x3003303ebf024007,0x3301e6330310010,0xebf11ebf066034b,0xb0e30b33112c2c11,0x103ebf00330ba0ba,0x1010303051f1061f,0xc112c111e3060060,0xe62e33d0df00332,0x5c332b2e3e1f0033,0x31e230e24e33b2e3,0xb8b7fbffbfabfbf7,0xf2e32238b8b6b6b8,0x764f6b7ab22ab3fb,0x7363363322302f8b,0xb8b335f2e3223722,0x333e232236b8b228,0x6060ab4402b440bb,0x212114044106060,0x1e2e0f2000e200e2,0x40e602203230e200,0x292e292e21144110,0x601400ab10b2e2ab,0xe20020020206606,0x42e212e206006026,0xb5f4e214004142e2,0x220e01e201264e2,0x22a3f020e0331e20,0x62e032e030e030e0,0x30e060030e030e0,0x60e020e063e030e,0xe6114411041e060e,0xb2e00b2e0302e0b2,0x42e066e0e2f40e00,0x4114111e64e060e0,0x2e01e642e042e030,0x6022e0c2f060606,0xe060e022e0a2e03,0x20030e038e030e03,0xbb3e0321e0221e0,0x41e060e020e020e,0x2e0301e20b2e23e4,0x42e20afe00b2e00b,0x1e242e042e0301e2,0x22e0d2f020022e0,0x38f0bb1e023e0206,0x60606038f9fb0fb9,0xf6a0f48084a0f060,0xdf79b09b741f0661,0xf038f0e606604b1,0x38f1e6a0f944a0fa,0xf66938f0038f9977,0x60b3f606606060a0,0xfa0f1e600e60e2f0,0xf00a0f44a0f74a0,0x64f71e6061f2e64a,0xb025f374f3711f00,0x320110412e00b00,0x330332330e20c5f3,0xe220f43320e32302,0x2c1102b112b00e31,0x3f1030033223112c,0x2231e03020f2f10d,0xdb48023000e30033,0xb0fb98a0df084db0,0x8898f0608a0df9f,0x607f5ba1f0663d08,0xdf061df0aff6f606,0x943b3b07de3f7161,0x41c45b43d20f41c4,0x20f4020f043b43b,0x3b0d95b98a0df044,0x40400d900d0993b,0x3b94f05b005b0404,0xbf0f00a4fe6f5b3b,0x100f2f0e3b0e3f75,0x4408141660066448,0x106640ec0df440fb,0x4011404410608140,0x3b61df5b44206242,0x25b4410b4412200e,0x2410e0414141410e,0x43005b040335b41e,0x11441104115b05b3,0x40392291f992925b,0x2004410414091f30,0x404041025b02002,0x1221141221105b44,0x5b32727223400434,0x30e203312400b4f1,0x3131660066448100,0x8140602b4402b440,0x4011404410664010,0x1df271df44206242,0x4410b4412200e137,0xe241414141410e27,0xf4f040310e0741,0x4411041170c4f341,0x7b27b27b2b222b11,0x17f44102b104012b,0x22004102704140,0x14221044040407b2,0x27b2214004141221,0xe20112400d5f15b2,0x90e090e013f0e010,0x1e0661e010e048e0,0xe031e0300771df3,0xe030e030e033e03,0xe05b2e020e030e02,0xa0b71e3114411041,0x111e303fe032e00b,0xe0301e31e0304114,0x3d0e090e091e036,0x10e040e062e080e,0x81df1e0781df1b1e,0x1e044e0100681df5,0xb90b911441100404,0xf47e092e00ba0b70,0x41e03d4e046e098,0x20e040e020e040e,0x1007b2e05b0e030e,0xa71e040411411414,0xe2ba076e0e5f07a,0xb65cbacb7650e2ba,0x23b3bdbadb0c3b3,0x6e23230e202e2bb2,0xb51e232d81df2d4f,0x3b3b2b2b3b3b51e2,0xba32b6e20b2e22b2,0xf3b527f86f52b3a2,0x25b2e24200e20294,0x21c2e242355a531e,0x3b31e25d0df2e23b,0x2202234e233b3ba,0xf40f3e238e27b4e2,0xf65b40f40f4b4b40,0xf35f43f65bd1fe5,0x2bb0e235f43f60f6,0x5b0e3a8fbb2262bb,0x40f5b40f40f4b40f,0x4b340f4b40f4b43f,0xb2240fbb2b340f2b,0x6f60f5b4b224b4bb,0xbe4f5b3a4f43f5b2,0xbb4f5b2bb25b35b5,0xb43f60f3b3d5f225,0x43fbbbb2243fbb33,0xbe1f360f43f2243f,0x24b24b22bb1e23b,0x40f0b4b04b0b40f,0x12c02c4106010106,0x6f3206232301e21,0x1140f02200e31bf3,0xb0e3112c2c11040f,0xb332240f0e340f30,0x3340f04b0330b22a,0x4300e6f1037f10,0xf030102013032033,0xe3431c1e305b012,0xf0332c1221133221,0x1e2330e03343f060,0xbb0202a232e2bb3,0x330e201e322e1f03,0xb0ec0b4b04b0bec0,0xc05b073f0581df05,0xb001e2fc4ac0ac4f,0x3bb200bb2bb2b1fb,0xb440ec44ec02200e,0xcec0b0becec441c0,0xbbb20b2ecbb0b0be,0xb304b030b22ab0b0,0x4400f6f40b8f404,0x402044004200440,0xc441c1c4405b005b,0x441cbb42bb2441c1,0xe03fc00fc31c422,0xbb3bb3bbbb1e233,0xb2a2a2d4f1e2020e,0xbb0e0a8f06fbb3b,0xec030e2033bb2f1f,0xf01d0ec0b4b04b0b,0xc4fc01d083f0681d,0x71fa60ebbfc4ac0a,0xc44ec04b4b0a91df,0xec0bec441c0b440e,0xb04b00b0ba0bab0b,0x400af407cf404b0,0x1c401d001d040404,0xc00fc41c44a441c4,0xa8f06f84faaf5f4f,0x4ba4b071fabb4b00,0x2b0ba02b0ba0c5f,0x12c02c410701010a,0x91df3a3203232301,0x2c1102b11700e20a,0x33a30b1e3223112c,0x30b0b7b20b22b7b,0x3020710710330a,0x3011001200330043,0x13343a1e32230a00,0x3b00332c2c122c21,0x2323230e233220e3,0x227b0202e23000e3,0x110412e00b00b033,0x7b0637b371f30330,0x102b0df112b0df03,0x3302b06e3112c2c1,0x303030e3f1005f10,0x45e308d0df003030,0x3004e34d0df000e3,0x82e00b0e00b0e02e,0x61e010e040e062e0,0xd91df891df1e06,0xe080e020e063e03,0x330b114411041e06,0xb2e00b00b2e02e0b,0x42e046e0d8f40e00,0x141143314e03d0e0,0x3a3a42e042e04041,0xe022e022f2e012f0,0x7b022e014f0a00a2,0xd20df0b88f05b0e0,0xdf06088f0bd20df0,0xdb435f06092f0781,0xbfbbf3fbb35f4db0,0x88f4488f02200e32,0xb22bbbb441c0b440,0x3088f030b22abbb0,0xbb007f40c8f4088f,0x5b005b04020bb402,0xdf31c42244bb2240,0xb31e235b0df005b0,0xcf030e20332bb00b,0x663d01cf9fb0fb91,0x8430f0608882f080,0x6c8f5b41f030f480,0xdf0b1df7cfb8f606,0xd09b9b07d05f71b1,0x94430f30f01cf443,0x99779b95b91cf30f,0x4020f3d49b909b0,0x8f05b017f4043d04,0xf45b430f03d5b0d,0x30f4430f7430f3,0x6f37f5b7727f430f,0x79b005f75b11f002,0x254f5e81e2bd3f9b,0x227b331df2af23af,0xb227b2b222b7e87b,0x8822882288224e87,0x12b02b12b01e2822,0x808180608080602b,0xdf11206212e0f081,0x120227b0691df591,0x1881108112b02203,0x2b10b227b0b222b1,0x8108102b12b02b0,0x80808081027b0102,0x8081812211822180,0x3f0208cf11e28180,0xb85227b0207b122a,0xfb3b3b583b3b53b3,0x51e63b6e60d3b3b5,0xdf3b3b5661df3b3b,0xb3b3e63b61e3b561,0x3b553b5e62e3b553,0x8f3e63bae6eb770d,0x621e6253b53b1e6f,0x662ebfb2fbeb28c6,0x6218c2db121e628c,0xe262b1e61727126,0xc1e62628c668c1e6,0xbdbeb8c8c68c5e68,0xeb7791feb22eb8ce,0x8c668c622668c2e6,0x78cdb8c228c8c0e6,0xdf07323232727db7,0x7597751e32023971,0x52c71502e60666f7,0x300e31e67611b2c,0x370e363670e372e3,0x62266268c6363b0e,0xe66af73323221e36,0x1b1b6b6b1b1b68c4,0x1fe61e37557eb2e6,0x71b551b1b8c5e630,0x31e633e67631b1e3,0x21724bab2ab4b21e,0xf4b4b214b24b1261,0xa26624b34b22bf1b,0x34b2491df391df4b,0xc4b64b4bab4b64b,0x34b2bab34bab4bab,0x34baa4b3ab22ab2b,0xaf6f8f0c68afb7f6,0x66a6672268c368c7,0x4b03f30c03fb7f33,0xab0f34b4b222d0df,0xaf4b24b24b33b0fa,0x4ba24b30e2e8f4b5,0xa606aba0b50baa52,0x1aa5dba15601e686,0xa2533050a331e6a6,0xa1df0ea202580aa2,0xbdbeb1b1b6ab1e65,0x3aa3a55aeb2e61b1,0x47f0c0e62b2eaaba,0x36634e6a2e68c9e6,0xa1b3aa551ba0c2e6,0xa6dba3b0ea3ba30e,0xe6269cfa3e6a3e6,0x625aa25aa3a53262,0x9bebfb5fbeb9b50e,0x8db9b53e6869b0e6,0x9b51e69b603f9b85,0x65b1df79b56b1df7,0xebdbeb03f9b69b1e,0xb779beb55eb1e69b,0x647f669b6e63b66e,0x3fdb9b5503f9b4e,0x1e68af3e69b6db77,0xe32b0e3abf35757,0xe39c0e3836380e36,0x733631e2331e2bb3,0x8b8b7abfabfababf,0xbab323238b8b6b6b,0xb715f6b71e3ab22a,0x72279af3232309f8,0xcd0df3232335c1e3,0xdf1e36b8b228b8b,0x2320e30e236f23fc,0x30df3b3b18123233,0xfb0e3b1883b13b10,0x61851df0d0e3b1fb,0x53b1663b181883b1,0xb13b3b5c51df5616,0x519b3b13b13b17d3,0xd51151e13b1513b1,0x770d13b553beb550,0x1e52e1515151510d,0x2f2f0e3b53b11751,0xfbfb1e2813e2663e,0x811e2a61df91f1e2,0x811e2db11e2661e2,0x50e134e262e210e2,0x17e2125e10e250e1,0xe27e1515e36c0df2,0x5e1391f1e31e2eb2,0xe212e2123e38e212,0xb2e37e234e21e31,0x3300b71dfab1e3fb,0x20df11e360303381,0xe0336360e3811e34,0x3e100e1707d12e30,0xb13a00330b55a1e3,0x57f0e102b11010a,0x1101a03303300e1,0x333e13e3030100e3,0x2e30e1010113100,0xe0332330201e303,0x9b1130211020a10a,0xb9bebfb1fbfb9beb,0x181889b161c71df9,0xb181889b19b1669b,0x61659b18a1df45f9,0x7d9b19b9b5ca1df5,0xb1145f9b59b119b5,0x1eb55ebeb559b9be,0x15153b3b119b779b,0x7f157f119b1519b5,0x9b5145f9b1516b1a,0x9b59b117511e52e1,0xe4b4ccd6dd3f9b7,0xc1164c1e165bcd4c,0x226232331e2111e2,0xb33e20e31bf319f3,0x5bcd11cd5b63bb3b,0xcd34b0e3112c2c11,0xd22cd4b3322cd0e3,0x11eaf113cd1e34bc,0x20e35b397f0e367f,0x5b1e3112125b1323,0x32210e380f3fd1e3,0xe380f1e32c122113,0xb323231e23230e25,0x21e3220e30e25af4,0xb4b2b4bcdcd32bb3,0x8bcf8baf65bcdcd2,0xf9cfd9cfd880f65b,0xfbb0e24b2bbbb880,0xbbb1e20e32bfbbca,0xd5bcdcd4bcd5b637,0x22bbcd4bcd4b80fc,0xd4b34bcd22cd4b4b,0xaf80f5bfaffd5b3c,0x7f2dcf25b5b225ba,0xb35b5bdaf5b387f7,0x80f80fbbbb2280fb,0x80ffd80f3fd80f22,0xf4bbb24b2bb2380f,0xe232bb23323232e8,0xa71df9bf1e22b2b1,0x29c0e2661e2881e2,0xf119bf5300fe280e,0xe35e2112c2c1159b,0xcf11651df1139bf1,0xe2120e30bf335e2f,0xb3b00fe21e31e212,0xdb583b610f6db3bd,0xb3b553b1e6dbdb85,0x69f69f1e6db3bdb3,0xd1e6fb0d69f5fb5,0xe60d69f0d69f0d55,0x1df951df1e63b03f,0xf5a1fd0f761df5a5,0x5b51df3e63b1e6fc,0x1600f6db1db1594f,0xb11e616db181db18,0x11e6db11db11db1d,0xb124f24ffb50f24f,0x4f50f24f1e624f6f,0x4f24f50f24f150f2,0x51df1651f07fe612,0xaf67f3b13be51dfa,0x16651f2e6f8f4e6a,0xa4fe6ff51dfd51df,0xb17d90f190f10d11,0xb1db181db1818b18,0x1790f1190f113b13,0xdf10d8b8b6a0df71,0xdfb16a0df7fb76a0,0x70d170d710d3b3b0,0x13b1781618161171,0x67a51df115c115c1,0xb3b3bb51df6109f7,0x3f7102f77d51df18,0x3f7361df1e3b13de,0x49b3b43b43b43b1e,0x8440043b4543b45,0x9550d04403b4803b,0x3b90d000d93b553b,0x4040fb3b3b03b00d,0xe580608062e04040,0x261df5500f51df1,0x361df3b3b653b06,0x53b3d03b3b53b53b,0x53b50e2552b0e5cb,0x1df252626255db0e,0x635cb0e535626208,0xb1bdb6c1b1b6cb1e,0xf5e29d2e20b0df21,0x623e66c0b0df6c46,0xb2e2120e6cb66de2,0xdb1b1e21b2e2cb2d,0xe211e28c0e2db1b,0xe617e615e616ee24,0x133e1613e614e613,0xdf50f5a0df131fb,0x635a0df0e1350f5a,0x610e617e610e614e,0x331e133e131e132e,0x4f0e130e611391f1,0x10e25c0e12b0e13b,0x6383136363e3135e,0xc5c11227b2121163,0xe15c13e35c310e35,0xf3fb0e391f323237,0x3391f2291f33dc0d,0x230e2135e10e391f,0x25c1336363831363,0x3221335c312e3112,0x1e3112211331312e,0xe29af0e363220e31,0xe3233210e327231,0x4415441220e32e24,0x20e0414141410e25,0x208212331e0335e,0x1041150626220202,0x91f31e292e211441,0xfb2202091f23400,0x2020022004410414,0x2062600404002202,0x31e212e212821020,0x14e242202012300,0x61e2020c61df2e20,0xe52b52403e20322,0x5db0e53b50e2552b,0x256e26266e262625,0x5cb0e535262081df,0xb2b2b3b3b62b1e63,0x2b6e22b2e22b23b3,0x471dfcb0e62b772b,0x3e264e266e2621e6,0xb2db2e2120e6cb66,0xdb3b73b1e21b2e23,0x171dfbe240e214e2,0xe26bf0e14b0e11e2,0xe11a1df0e1337e10,0x1622626266331180,0xdf0e1310e6181df6,0x6e1611e6331e1291,0x66226bf6116bf12b,0xf1e150f4b250f24b,0x15e6571df10e616b,0xe26610e62625e68,0x22165e12e610e626,0x12116165e1221166,0x2e287f77f11227b2,0xf1211221660e2726,0xe10e270e170e12d5,0xe161613311711e27,0xf0e1317b11636180,0x2b7e171331e13a1d,0xb27b117170e12b22,0x71df4e17112b7b27,0x180e160e12272e16,0x226e1210e21e1616,0xf0e271227e1228e1,0x127121127b22171d,0xdbf2e8220e12e241,0xeb1df880e68664e8,0x9bfb9bfb66dbf6e8,0x8668fbdbffbdbffb,0x571df69b6471df8e,0xb17f9b671df6b3f6,0x367a0df0e32b0e39,0x202e33b0e3db0e36,0x71dfd71df0322332,0xf71df63626221e6e,0xdf281df3323221e3,0xb6b1b1b6cb4e6381,0x5957a0df46f1b1b6,0x566f1e6946f7a0df,0x600e604e61e366f5,0x6b152c511b0e63ae,0x1b551b1b1e6cb62c,0xe31e67631b1e36b,0x71e61e303871df05,0x33e030e0301e33e6,0x30e020e030e030e0,0x11041e03d5e020e0,0xe0300b5571e31144,0xe013f03fe092e092,0x12e0304114111e35,0x2e03032e01e342e0,0x3b3e2b1e033e0306,0x7b2b222b83b2b2b8,0xfb6f3b32b2b37b22,0xdf851df3bb6fc71d,0x7b227ba61df22e90,0x223b3e90dfb71df3,0x3b7b226d0df3bb6f,0x2323231e233bb6f3,0x2b01e33b0df027b,0xb0df92e63e8080e6,0x2060606030039773,0x71df063633803380,0x60602060332023e,0x606066066066066,0x334e82e60660306,0x60032e6f71df6380,0xb2b1b9a0df530036,0xe8681e62b59a0df1,0xdfeb22ebeb626263,0x5e81e21e6eb779a0,0xdf1b35661e20e686,0x2624e631b31f56a1,0x62621e680e6220e6,0xe2081df23e8220e8,0x27276262181df660,0xd02b099f92b999f0,0x6f93399f3e800e83,0x603003999f7799f6,0xf00e800e80208080,0xdf2062481df3e71d,0x1dff61dfe61dfd61,0x80607b020600e307,0x8088088080308808,0x834e833803d8080,0xf73381df281df380,0x7f833000e300336a,0xdf32b32b0e38811a,0x1881133751df34b0,0xdf1e3eb55eb1e31,0x112336383836334b,0x8383318181e38118,0x320e3881e39c85e3,0x114e363232360e32,0x5f53c4f00fe38118,0x6b8b8b575f75f6c7,0x375f32b0e38b8b6b,0x1e35e24b2e275f23,0x951df8b59a1df6b5,0x12e25c23363cb363,0x33b3db1e351e35e2,0xe2aa0df22c2e2123,0x23aa0df1e31e28b2,0x2bb23236f232bb23,0xf5c01fe235e24b3e,0x12c2c114b75f1175,0x3220e375f32b0e31,0xaa1df111e34b224b,0xe3638363a51df11,0x1e35c1e31225c322,0x2211332210e3839c,0xbb3e3aa0df1e32c1,0x2323232324b232e2,0x3b2b2b3b3b51e2b5,0xe31e22b2e22b23b,0xb331e22b2332b32b,0xf3b5ba1df6b50e32,0x3631e212e272b51d,0xe3171df2e23363cb,0x1e23b22c2e212351,0x1e28b2333b3db0e3,0xb33e2332e233b1e3,0x36f39e232e235e2b,0x6cb1e62235e23de2,0xfcbf1b1bdbdb1b1b,0x1e60babcbf50b5cb,0xacbfab3aa3ab55ab,0xdfcb0e62babcba2b,0x8cb6602e602e68b1,0x511b36634e6cb8e6,0x1b1e60c6dbdb15db,0x31baa1b3db1b551b,0xa6db1b3badba3b1b,0x30a7a1df055331e6,0xdfcb981dfcb0bf35,0xcb2580cba2025c81,0xa5320e626e6a1e62,0xe625cba25e81dfa3,0xb2b2b3b3b51e2b50,0x2b2e22b2e22b23b3,0xa1df6b532b1e31e2,0x282e262c51df3b5c,0x2e2821e35e2ad0df,0x1e31e28b2e23b29c,0x67e236e260e239e2,0x22b2e22b23e8681e,0xe2623e61e2b5e22b,0xe2821e63e262e262,0xe21e81e282e28282,0xe2b5f9e2e0f0e239,0xf39d0e33e1611e62,0x1f7f11e6f7f633f7,0x32ff7f32ff7f4b2e,0x9b1df10e63f7f1e3,0x12e636615e6339e6,0x1e616331311e35e6,0xe32e636311e3be1,0x623e697f0e32a1df,0x32e67af1e626111e,0xe6112121091df166,0x117bf5c3e4f1e328,0xb33112c2c114b7bf,0x37bf3e3227bf1e32,0xf11da1df114b224b,0x13232335c1e3d51d,0x3b1e31225c363363,0x2211335f3e322133,0x23231e26362e32c1,0x31e20e3220e3227b,0x6e1611e6bb3324b2,0x24b6e24b2114b12b,0xbe614b1e14b2e24b,0xe13e6263e26262e2,0xe12e212e212e2125,0x23232dcf217e2124,0x210e26be2ecf216e,0x28cf11e233ae213e,0x12c2c1154b114b52,0xe24b2334b32b0e31,0x1e34b2e24b2e24b2,0x51df11ea1df1134b,0x2e233532a1df0e3e,0x351e312e26212e21,0xe212333b3bd0df1e,0xf1e32c2e212e212,0xbb234e232322323b,0xe24b0e263e24b7e2,0x31e2664e2334e233,0xe33e1010e6022bb,0xb1e6bbf633bbf30b,0xf13bbf00330ba0ba,0x1df16604b11010bb,0x366001e6000e60ab,0x16066010e600e603,0x1311e36030600e60,0x3100333e11e61633,0x3a0e30e00e101011,0x60e0606a8e6daf0e,0x3326106060201e,0x211020191df1312f,0x2c1104b114b00e60,0xb2334b30b0e3112c,0x204b234b00335e24,0xdf10fa1df104b220,0x2022033004300f51,0x206005003020201,0xe21233431c0e3102,0x123b0f00331e212,0xbb239e20e02c2202,0x60201e20e0203e2,0xb2303e2031e24b02,0xcec5becec4bec5bb,0xc2b4b0eec4bac4bf,0xb24b2ecbb2b4bece,0xb3ec4b34b220e4bb,0x61dffc5b0b1dfac5,0x1df65b8791df65b0,0xf5bbb2bb21d5b886,0x5b3271df225bb61d,0xcac8fc35b5b891df,0x2bb2fcbb9cac8fc9,0xacfc22fcfcacbbbb,0xbb1fbb3fcfcacfc3,0x7bbb63bbbb1e233b,0xb24b24b2d81df2e2,0x3bb2b2f3bb21bf3b,0x4becec4becec2bb2,0x4becec4bac4bfcec,0xfc4bec4bec2e4bec,0x161dffcac1b1dfac,0x1d961df1d991df1d,0x1df1d1d371df4b4b,0xcacfc771df1d1dd9,0xcacfc4b4bfcfcacf,0x881dfacfcfcacfcf,0xbc91df1bfcaf4b4b,0xe64bec4ba91dfbb4,0x2b1b76f76f3e8681,0xe676f62b50f76f1b,0xf350f76f50f76f1,0x3e68ae628e6376f5,0x31e833e81e6865e8,0x21bc81dfa81df686,0x1e624e6ccf1b24af,0xf91df36c2f2e69cf,0x2b3b3b51e2b5322f,0xb22b2e22b23b3b2b,0xdf48f531e2b35e22,0x2e262261df3b52b1,0x1df31e2c61df2e28,0xe23b29c2e282350a,0x33b48f31e20d0df2,0x2d2f9e2bb0e269e2,0xa33a3a4e37e1714e,0xe3a332b2e1ab11e,0x318e31e1bb1df1e1,0x316e316e31e1a11e,0xe32de311e3be1331,0x1a10e3613345e320,0x235c319e3a320e12,0xa30b4e33e100e170,0xb1330a030ba0ba33,0xb1df0e102b11010a,0x363003303300e10c,0xe301101a01e3001,0x3e1331316e303010,0xe30e101011310033,0x201e3003e360e360,0xa0a7f12e30e02330,0x130211020a1330e0,0x2c2c1102b112b05c,0xb3302b03e322311,0x1df103b1df100b00,0xdf00303030302036,0xe342e32232e06b0,0x3232341001133b00,0xf7b331e2000e2020,0xf28fab28f77b3025,0x38b8b6b6b8b8b728,0x2ab3328f32b1e322,0xf6b71e328fab228f,0x3223461df8b74b1d,0x75c225c733638363,0x839c1e322335c1e3,0xf1e36b8b228b8b33,0x230e233220e31d0d,0x260e3bb332323232,0x9f7e87d820e3231e,0xa2ba79fabab5cab7,0x9faa79fab2bab79f,0xb1df1e8abaaabab7,0x3820e862e87d2e8d,0xac81dfb81df12fe8,0x5cae81df25cacfa2,0xe85caa191df5c5ca,0x4a1dfaa2a6a6a3a0,0xc1172b112b7a14fa,0x37b227b3223112c2,0x10e32b1e32b32b0e,0x323561df115b1df1,0xe36383631227b132,0x32c12211322335c3,0x31e233b3e3839c0e,0x2332332332233223,0x2b82e23223227b32,0x37b227b2b222b7e8,0x382288224e832b2b,0x88388220e8228388,0x2b827b2323231e23,0x7b32231188118811,0xb2e32b32b0e37b22,0x3223811811332b32,0x8382e36383631228,0x80e38122113220e3,0x2331e2338382e383,0x2332233223322332,0x2e27b32233227b32,0x442b0b4402b442b0,0xb227b0b0b20b22b,0x2b02b0b2b302b03,0xf406b1df402b0b2b,0x5b040204020661d,0xb2248060806005b0,0x33b003b33b42244b,0xbb31e29c4809c084,0xb2bb00491df391df,0xbb0202bfc91df0eb,0xb02033220203bb22,0x11081113f0220227,0xb55eb0b55a9f1188,0xa9f11a9f00a9f10,0x1df88102b1a9f02b,0x10810113f08180eb,0x8060206080080010,0x8110018118118181,0x291df11e5818080,0x1f020e91df11d6f0,0x11f4f003a1df1213,0x1041e08802160206,0xb550b0b330b11441,0xb00b2e00b2e00b00,0xfb1df40e00b2e00,0x7e013f0e042e046e,0x411411433184e06,0x542e01042e042e04,0x2e0f91df052e0353,0x3e0a062e00a1df02,0x302022e04a1df0a,0x80e020e020e067e,0x41c0b44059f4459f,0xf2359f0059f35e24,0x7b1df402b2202059,0x20202020761df40,0x60871df007a1df0,0x30031e242e280202,0xe2003e29c2202082,0x20201e2002e20201,0x10f608f1e62bb00e,0xf08f10f9bdbdb10f,0x1e6fb9b08f5fb508,0x9b08f9b08f9b559b,0xf66471dfee610f66,0x58510f10f0e68b1d,0x10f1e610f68db10f,0xfdb10fdb10f5510f,0xf9a1df1e69b6db10,0x41f93f7b1df5aa1d,0xdf3e69b1e6651df5,0xf653f1e6527f5ba1,0x3f100f00f1100f00,0x6fb153f53ffb50f5,0xf53f50f53f1e653f,0x153f53f50f53f150,0xe689b1df1e600f66,0xe6ab1df0e6571dfe,0xf68100f18100f12,0xf00f100f00f1e60,0x61f6100f1100f110,0xb19bea1dfaa1df16,0x2e68af4e6fafeaf9,0xfa1dfda1df16661f,0x78bf117d7126f37f,0x8bfc0f9b11c0fc0f,0xbf7fb78bf19b6b6b,0x179b719b779bfb18,0x8161171790f7d19b,0x7d78167d618bb1df,0xb1df15c1671df171,0xf116b16b17d5c1c,0x1c0fc0f81c0f181c,0x11c0f11c0f11c0f7,0x1df6115f767aa1df,0x4f77da1df16b77ba,0x9b79b9b13d05f716,0x49b09b105f73b1df,0x9b9b94455f9b09b4,0x99b009b9955eb955,0xb3b4fb99b0fb09b9,0xf009b4049b040403,0x8069b60013f0fb1d,0xf9b45455f89b8060,0x55f4400449b5455,0xfa1df1e5849b08,0xb7659b0602b1df55,0xb9b59b59b03b1df9,0x222b7e82b89b3d09,0xe832b2b37b227b2b,0x8228388382288224,0x3231e2388388220e,0xfb6618f3e827b232,0xffb18ffb18ffb18f,0xfe8662e818f8fb18,0xb1df647f68b1df01,0xfcb1df68686e2f6a,0xdb1df857fd8ffb1d,0xe61e8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 102 = stop_d_9.length := by decide +kernel
def stop_d_10:=[[w30,w0,w3,w2,w1,w4,w6],[w14,w0,w3,w2,w1,w4,w6],[w40,w0,w3,w2,w1,w4,w6],[w77,w0,w3,w2,w1,w4,w6],[w19,w0,w3,w1,w4,w6],[w41,w0,w3,w2,w1,w4,w6],[w33,w0,w3,w2,w1,w4,w6],[w110,w0,w3,w2,w1,w4,w6],[w0,w3,w2,w10,w1,w4,w6],[w0,w3,w2,w12,w1,w4,w6],[w0,w3,w2,w1,w31,w4,w6],[w0,w3,w2,w1,w4,w179,w6],[w0,w3,w2,w1,w4,w6,w28],[w0,w3,w2,w1,w4,w6,w51],[w0,w3,w5,w1,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 102) (nx := stop_x_9) (decHints stop_P 1419 [0x66bd32bbd2b3bdbd,0xf9c3833f66882f83,0xf83fcc41f3839ca0,0xe69af37bd1f7b3d0,0xc1ebd33fbd61ebd1,0x1ebd32ebdcc6cc6c,0x6b1f33f6f1fa0f63,0x66f0f6693f6e0f2e,0xa0f33f33fcc66cc3,0xa0f33f3a0f33f33f,0x1f36cc6cc333f33f,0xa2fe1f54f3cc1e64,0x1f1e2bc1fc1f3a1f,0xd873f8b5f63dc1fc,0x9c30f9c30f820f63,0x6e2fbbd0f92f820f,0xaf6afd6fc6f6bbcc,0x3d0e7b23f61fc3f7,0x20f2bc1fc1f2bc1f,0xc1f20f2b30f2b20f,0x1f2b7b7b2b2bbb2b,0xf3d2b2bc1f2b2bc,0xbb3da3f20f3df2f3,0x3d02f7b7b3d51fbb,0xb20fb3f3d3d64f3d,0x7b7b20f20f30fbbb,0xf30f20f20f30f20f,0xb7b7bb2f30f20f20,0xba1fa2fbbc2fd2fb,0xb211f1e7b61fc3fb,0x7b622b7b7b22b7b7,0x3b7b29c3b8266828,0xcf7b7b2662cc7b28,0xb61e2b615f7b7b2b,0x2b22b3b3b2b2b3b3,0x61e2b7b227b2b2b2,0xcc2674f3b6f6f03f,0xf6e6f67b22684f62,0xf3b03fcc2cc23b94,0xb03f3b3b7b225c0d,0xfcc7b62627b203f3,0xb227b27bcc2cc2a4,0xf2b0e7b201f2b0e7,0x7b82caf87b7b62f4,0x29c9c7b3b825d67b,0x62627b2ed87b3b7b,0xb23f7b37b7b28cf2,0xb3b3b2b2b3b3b3e2,0x1e2b37b227b2b222,0x3f3b45fb4f45f3b3,0x37b227b07f22a7fe,0x3b45f223b3a7f98f,0xb45f33b7b224c0df,0xe7b27b323231e233,0x85ded8ed8fb811f0,0xed8ed8ed8ed8ed66,0xfb39ffb6639f6886,0x6fb39ffb39ffb39f,0x74f6e5f86868682e,0xfd4ff5f6b1f6c4f6,0x683e680e686e3fa3,0x680e680e683e680e,0xfb2e63e8683e680e,0xffb4bffb4bffb4bf,0x686689e684e6fb4b,0x684f1e67e81e681e,0x51f12fe4f1e606f6,0xe85bf0e82b0e807f,0xcf0e80e626f81e6a,0xe860e85d6b8f0e8c,0x7bfb7b2b2b665bf3,0x862b5bf2b5bffb2b,0x80e65d60e8616f0e,0x885d68867b668866,0x6f3f67b671f8e866,0x837b02f7b22f693f,0xe830e829f8832b8,0x88327f31e6830e83,0xe85d1e637f8837b,0xfb29ffb6629f3e86,0x6886329ffb3fb29f,0x5d6688668682e688,0xf604f31e834e8668,0x63b3f14f36363694,0xf52f665f65f2b65f,0xf65f52f2b10f2b52,0x2cc2b2b65f22b265,0x5f2b65f2b222b2b2,0x5f52f677f10f62b6,0x662268a8f628266e,0x52f04f6d8f671f22,0x52fcc9c10f829c28,0x2f2252f52fcccc22,0x10f52f10f52f10f5,0xf205f7cf6627b7b2,0x7b621af2d0f31faa,0xf2c8f2cc2cc627b2,0xad42fad61ead62b2,0x2b3adad2badad31e,0xd31eadcccc66adcc,0xf42f687f00f631ea,0x6683668331df66c4,0x6f3f64af606f66cc,0x2f9c00f83366e8f6,0xcccc6642fcc9c384,0xf42f42f00f42f42f,0x342f42f00f42f300,0x37b5af05f3cc41f3,0xcc6cc0e617fd5f7b,0x6641f3cc0e6a4fcc,0x7d3c2fd2ff8f3af3,0x90f2b23f23f2b23f,0x23f90f2bc0f2b90f,0xf23f2b2b23f32b33,0x2b32b7b7b2b2b323,0xbafc0f7d2b323f2b,0x3e4f337df5f90f7d,0x7b7b7d8367d847f6,0xf37d7dacf7d322f,0x90f9cc0f83c0f339,0xf7b7b90f90f9c38,0xf90fc0f90f3c0f9,0x8f630af36305f339,0xf354f333af337b3c,0x9f1e7b3c1f61fc3,0x60e82b67b361fc3f,0xb27b27b2b222b3e8,0x62e2b882822b82b7,0x8627b0e622688688,0xe8220e822886862e,0x2622af2e24e82821,0x7b6622e0f24af628,0xe8257f25f8827b2,0x860e85d682c5fd3f,0x7ffbc7ffb66c7f3e,0x7f8fbc7ffbc7ffbc,0xe8697f0e862b2e8c,0x688685d680e65d60,0x3fe8663e8665d5d6,0xf0f6e8f6e6f6d8f0,0x7facf6688669cf86,0x7b2e836f898f64f6,0xb2b2b3b3b3e2b0e6,0xb7b227b2b222b3b3,0xb7b7b27b22b7b3e2,0x4f3b13f19f55f3b2,0xf7b227b12f2213fd,0x8267b14f13f67f13,0xdf3b55f223b87b62,0x3b55f3b3b7b223c0,0x29c3b827b283b55f,0x628af22e1f2f8f1e,0x7b7b09f7b7b627b2,0x5d67bc1f0e7b27b2,0x9cfb889c9c6d7f88,0xbd7ffbd7ffb66d7f,0xed5d8fbd7ffbd7ff,0x97f8616f8685d2e6,0x9c89c9c8669c85d6,0xf6f677f89c89c89c,0xf19fbaf6f1f687f6,0xb4ff2]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 15 = stop_d_10.length := rfl
def stop_d_11:=[[w0,w3,w2,w1,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 15) (nx := stop_x_10) (decHints stop_P 59 [0xc9ceded5d1e01f5d,0xe01fcccc01feded9,0xd92fed5df0f9c5d6,0xf5d41f5d31f5dcc5,0xcceda1f5d54f5dd0,0x9ceded9ceded9ccc,0x73fcca2f9ced9ced,0xf93fccd1fccb1fcc,0x83f82fe0]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12106521320859850751
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 2) (p1 := 18) (p2 := 19) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127865__k14

theorem PEqualNP.Outside.V_meta_127865__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12106521320859850751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12106521320859850751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127865__k14.upper, PEqualNP.Outside.V_meta_127865__k14.lower⟩
