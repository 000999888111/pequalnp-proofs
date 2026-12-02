import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127651__k13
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
def w0 : Nat := 10127624197330734220
def w1 : Nat := 17361641481138401520
def w2 : Nat := 9838263505978427528
def w3 : Nat := 14757395258967641292
def w4 : Nat := 4919131752989213764
def w5 : Nat := 12297829382473034410
def w6 : Nat := 17506321826814554866
def w7 : Nat := 12153149036796881064
def w8 : Nat := 2459565876494606882
def w9 : Nat := 18229723555195321596
def w10 : Nat := 868082074056920076
def w11 : Nat := 11574427654092267680
def w12 : Nat := 13889313184910721216
def w13 : Nat := 3472328296227680304
def w14 : Nat := 5787213827046133840
def w15 : Nat := 15914838024376868060
def w16 : Nat := 18085043209519168250
def w17 : Nat := 17149969068787297792
def w18 : Nat := 17216961135462248174
def w19 : Nat := 18374966859414961920
def w20 : Nat := 17940362863843014904
def w21 : Nat := 14178673876263027908
def w22 : Nat := 723401728380766730
def w23 : Nat := 18413248040372076424
def w24 : Nat := 4957412933946328268
def w25 : Nat := 5832250510525092080
def w26 : Nat := 14738254668489084040
def w27 : Nat := 17339123139398922400
def w28 : Nat := 47851476196393130
def w29 : Nat := 6124988953138320640
def w30 : Nat := 12249977906276641280
def w31 : Nat := 18422818335611355050
def w32 : Nat := 1080880403494997760
def w33 : Nat := 3673304496252531450
def w34 : Nat := 6075448601311466576
def w35 : Nat := 14699973487531969536
def w36 : Nat := 5692636791740321536
def w37 : Nat := 14468034567615334600
def w38 : Nat := 3963228146148325120
def w39 : Nat := 14482108531202509050
def w40 : Nat := 12610271374108307200
def w41 : Nat := 3674993371882992384
def w42 : Nat := 3526372316402430192
def w43 : Nat := 18226345803934399728
def w44 : Nat := 17651002172490708212
def w45 : Nat := 12731870419501494448
def w46 : Nat := 13474975696904305408
def w47 : Nat := 3617008641903833650
def w48 : Nat := 17294086455919964160
def w49 : Nat := 18014673391583296000
def w50 : Nat := 360293467831665920
def w51 : Nat := 5764695485306654720
def w52 : Nat := 17721934948970067440
def w53 : Nat := 11596945995831746800
def w54 : Nat := 16927600444109941482
def w55 : Nat := 4539697694678990592
def w56 : Nat := 12587190073825341102
def w57 : Nat := 17510262536618963712
def w58 : Nat := 17197820544983690922
def w59 : Nat := 18062524867779689130
def w60 : Nat := 12658122850304700330
def w61 : Nat := 14754017507706719424
def w62 : Nat := 18442521884633399280
def w63 : Nat := 67555025218437360
def w64 : Nat := 17207390840222969548
def w65 : Nat := 18446462603027742720
def w66 : Nat := 1012199461189586444
def w67 : Nat := 15914683491453522000
def w68 : Nat := 3616445683360346672
def w69 : Nat := 14757170082422194176
def w70 : Nat := 216176080698999552
def w71 : Nat := 18373840942327987964
def w72 : Nat := 18082228416801733360
def w73 : Nat := 18229710309516177648
def w74 : Nat := 5859272520612467024
def w75 : Nat := 17577817561837401072
def w76 : Nat := 216189274838535936
def w77 : Nat := 1085086035472220160
def w78 : Nat := 14973571339666640844
def w79 : Nat := 5497853135693827148
def w80 : Nat := 18446727516610621680
def w81 : Nat := 187647121205930
def w82 : Nat := 13901135314323947754
def w83 : Nat := 18446612720724707464
def w84 : Nat := 18429010879589711808
def w85 : Nat := 18446674533894045888
def w86 : Nat := 8102099357864587376
def w87 : Nat := 18446639212082995360
def w88 : Nat := 14757382013288497344
def w89 : Nat := 14757183328101338124
def w90 : Nat := 225176545447116
def w91 : Nat := 264913582878960
def w92 : Nat := 4539908800911572736
def w93 : Nat := 18446686903399861248
def w94 : Nat := 17361587673788104704
def w95 : Nat := 3746713415867891712
def w96 : Nat := 18226291996584102912
def w97 : Nat := 864915429028580352
def w98 : Nat := 1081091509727579904
def w99 : Nat := 13892479829939060940
def w100 : Nat := 13889101254044418048
def w101 : Nat := 4557361348983324672
def w102 : Nat := 17361376567555522560
def w103 : Nat := 13835269164735971328
def w104 : Nat := 14699749187159851008
def w105 : Nat := 224300372118528
def w106 : Nat := 3472540227093983472
def w107 : Nat := 17361429550272098352
def w108 : Nat := 868294004923223244
def w109 : Nat := 1081144286285725440
def w110 : Nat := 33495522236366848
def w111 : Nat := 18413248036940559104
def w112 : Nat := 12137385716542908416
def w113 : Nat := 18446744069414584320
def w114 : Nat := 8613265714200982272
def w115 : Nat := 6196766165990113280
def w116 : Nat := 11560916168012242944
def w117 : Nat := 6163270643761545216
def w118 : Nat := 3435973836
def w119 : Nat := 69806378356048008
def w120 : Nat := 6845575888801652480
def w121 : Nat := 71776119077928960
def w122 : Nat := 12283473428513008128
def w123 : Nat := 18444773237771009928
def w124 : Nat := 9871759028214794376
def w125 : Nat := 18446744072266754560
def w126 : Nat := 9799982326175550668
def w127 : Nat := 12249977907430878924
def w128 : Nat := 722557260500765184
def w129 : Nat := 18446744072274553344
def w130 : Nat := 17865910567822194432
def w131 : Nat := 8574984534393648896
def w132 : Nat := 17940239237504338056
def w133 : Nat := 8606509731792582400
def w134 : Nat := 6868093886943747840
def w135 : Nat := 18442520853841248000
def w136 : Nat := 17908837185407744136
def w137 : Nat := 17940362382806677640
def w138 : Nat := 14757395255531667456
def w139 : Nat := 868153267434835148
def w140 : Nat := 17361552489416007680
def w141 : Nat := 868082898690641100
def w142 : Nat := 17361640450346250240
def w143 : Nat := 17940361798691125248
def w144 : Nat := 71776703193481352
def w145 : Nat := 18406492056813895424
def w146 : Nat := 18374967340451299184
def w147 : Nat := 8102098876828250112
def w148 : Nat := 8574985015429986160
def w149 : Nat := 12288259087233755784
def w150 : Nat := 12288259084943106560
def w151 : Nat := 33495525667831808
def w152 : Nat := 17294087486712115440
def w153 : Nat := 11560916649048580208
def w154 : Nat := 6163270134095435144
def w155 : Nat := 17724186783144015352
def w156 : Nat := 12249977907711639432
def w157 : Nat := 3674993375314509704
def w158 : Nat := 6196765656331801992
def w159 : Nat := 17361641000102064256
def w160 : Nat := 17330116283739468016
def w161 : Nat := 18413248036084908032
def w162 : Nat := 17325611653318897664
def w163 : Nat := 18408462381651328768
def w164 : Nat := 14754016683072998400
def w165 : Nat := 18374967890207113200
def w166 : Nat := 13513256877861419912
def w167 : Nat := 12295013902560832000
def w168 : Nat := 57421771435671756
def w169 : Nat := 17050888365133589664
def w170 : Nat := 12297829379609722880
def w171 : Nat := 17063273453090303180
def w172 : Nat := 18082139425079339520
def w173 : Nat := 5832161518802698240
def w174 : Nat := 17207390839068731904
def w175 : Nat := 11529479962335703280
def w176 : Nat := 14757395257813403648
def w177 : Nat := 12250066897999035120
def w178 : Nat := 67553994426286080
def w179 : Nat := 11529390971699650752
def w180 : Nat := 9980128509181331968
def w181 : Nat := 9982943851654580874
def w182 : Nat := 2317700873291702442
def w183 : Nat := 6158391016886304768
def w184 : Nat := 15958448108698323968
def w185 : Nat := 768438411859724970
def w186 : Nat := 3684563670553788330
def w187 : Nat := 3472328299461538032
def w188 : Nat := 3688504174203436800
def w189 : Nat := 18446742978492890880
def w190 : Nat := 18446743562608443272
def w191 : Nat := 8101975731525910528
def w192 : Nat := 123626338676848
def w193 : Nat := 18446593444911478528
def w194 : Nat := 9871608910517829632
def w195 : Nat := 9259665749612490992
def w196 : Nat := 8608349214746279936
def w197 : Nat := 18446649520004508160
def w198 : Nat := 6196671613727866880
def w199 : Nat := 17330115802703130752
def w200 : Nat := 4287168392
def w201 : Nat := 3713274552840106888
def w202 : Nat := 38281180957114504
def w203 : Nat := 9869789184413698296
def w204 : Nat := 12252792698994076170
def w205 : Nat := 9836011122048665600
def w206 : Nat := 2373433219341099248
def w207 : Nat := 2521772794962771968
def w208 : Nat := 14736002834315136128
def w209 : Nat := 18420003542893920160
def w210 : Nat := 18442344931980762880
def w211 : Nat := 11595820078744772844
def w212 : Nat := 14719114078010526788
def w213 : Nat := 7407408515201656524
def w214 : Nat := 11529390970613309440
def w215 : Nat := 9944099712153979392
def w216 : Nat := 5832250509438750768
def w217 : Nat := 14728684373249805414
def w218 : Nat := 17316604797659443280
def w219 : Nat := 3511172435728281786
def w220 : Nat := 2353729670319055018
def w221 : Nat := 14916149568230969088
def w222 : Nat := 18442468077283102464
def w223 : Nat := 14970192763771997952
def w224 : Nat := 2497847057451721386
def w225 : Nat := 3526318509052133376
def w226 : Nat := 53807350296816
def w227 : Nat := 13835322972086268144
def w228 : Nat := 12259548201515919906
def w229 : Nat := 3732415143318664140
def w230 : Nat := 17188250249744412296
def w231 : Nat := 2488276762212442760
def w232 : Nat := 17325612134355234928
def w233 : Nat := 12321754609470122632
def w234 : Nat := 759431075163933322
def w235 : Nat := 6147506951280416000
def w236 : Nat := 4921384136918975692
def w237 : Nat := 11574426966897500160
def w238 : Nat := 2461818260424368810
def w239 : Nat := 9799982325021313024
def w240 : Nat := 18384537154654240546
def w241 : Nat := 15924971278159633664
def w242 : Nat := 2521734316937904128
def w243 : Nat := 17159539364026576418
def w244 : Nat := 18396359284067467084
def w245 : Nat := 12898506148373639936
def w246 : Nat := 8138128704647753968
def w247 : Nat := 9847833801217706154
def w248 : Nat := 2449995581255328256
def w249 : Nat := 5533882482476993740
def w250 : Nat := 13416428008381659696
def w251 : Nat := 14766965554206919918
def w252 : Nat := 9570295239278626
def w253 : Nat := 18432388630850633676
def w254 : Nat := 38844139500601482
def w255 : Nat := 922126094231669964
def w256 : Nat := 14703351238792891404
def w257 : Nat := 18413810998915563402
def w258 : Nat := 8430867147260982528
def w259 : Nat := 12258985242972432928
def w260 : Nat := 17307597460963651632
def w261 : Nat := 11683078652985254434
def w262 : Nat := 2495595223277773474
def w263 : Nat := 45036683478958240
def w264 : Nat := 18388477864458649392

def s0_T : Nat := 8970181431921507452
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,16,32,64]
def s0_QM : List Nat := [1,2,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6365935209750747224
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64]
def s1_QM : List Nat := [1,2,4,32,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w5,w6],[w7,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w5,w1],[w8,w5,w1],[w5,w1,w9],[w10,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [2,4,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 15336116641672254676
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,128]
def s3_QM : List Nat := [1,8,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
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
def s4_d_1 : List (List Nat) := [[w11,w12],[w13,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w11,w3,w1],[w13,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8536140394893047414
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16,32,64]
def s5_QM : List Nat := [1,8,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_1 : List (List Nat) := [[w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w3,w16],[w13,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 8507429509175211536
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(17361641481138401520,4,[3,0,1],true),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,9,10,12,13,14],[0,1,5,6,8,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,512,1024,4096,8192,16384]
def s6_QM : List Nat := [1,2,32,64,256,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 5 5 63 6 6 64 1090785345 68719476735 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,3,4,2,5]]
def s6_d_3 : List (List Nat) := [[w5,w3,w17,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w5,w3,w18,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 5 [152577]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 26 [225498015375372625,2062173814832]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17872807838624577544
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,2048,8192,16384]
def s7_QM : List Nat := [2,4,128,256]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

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
def s8_d_1 : List (List Nat) := [[w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w2,w5,w1],[w2,w1],[w8,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (decHints s8_P 5 [274960]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8466896494044149120
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[7,8,13],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,256,8192]
def s9_QM : List Nat := [1,8,32,64,512,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 63 3 6 64 4161 262143 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2]]
def s9_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 8 [33062158999008]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 16127636353814945744
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,128,256,512]
def s10_QM : List Nat := [1,2,4,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3761688987579986996
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32]
def s11_QM : List Nat := [1,2,8,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w3,w20],[w21,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1],[w3,w1,w16],[w22,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6221254864074593878
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16]
def s12_QM : List Nat := [1,8,32]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,3,1,2,5]]
def s12_d_1 : List (List Nat) := [[w5,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w5,w3,w9],[w5,w9],[w10,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 3 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 3) (nx := s12_x_2) (decHints s12_P 5 [274960]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6152573921769182562
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[1,2,0],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,6,8,10,12],[0,2,3,4,7,9,11])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,64,256,1024,4096]
def s13_QM : List Nat := [1,4,8,16,128,512,2048]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 127 5 7 128 270549121 34359738367 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s13_d_3 : List (List Nat) := [[w5,w3,w1,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [4]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w2,w5,w3,w1,w19],[w5,w3,w18,w1,w19],[w8,w5,w3,w1,w19],[w4,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 12 [2619932480288]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 19 [2162292837555673203,35521505]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 8629028554568398784
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,512,1024,4096,16384]
def s14_QM : List Nat := [2,4,8,16,2048,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 6 6 64 1090785345 68719476735 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 16782920098433788136
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64]
def s15_QM : List Nat := [2,4,16]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 7 3 3 8 73 511 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 17600335903576880192
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,10,12,15],[2,4,7,8,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,1024,4096,32768]
def s16_QM : List Nat := [4,16,128,256,2048]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [736]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 5872783525656154496
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,8,14],[0,1,3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,256,16384]
def s17_QM : List Nat := [1,2,8,32,64,512,1024,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 255 3 8 256 65793 16777215 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s17_d_3 : List (List Nat) := [[w24,w5,w1,w19],[w25,w5,w3,w19],[w5,w26,w1,w19],[w5,w3,w27,w19],[w28,w29,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 5 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w30,w5,w3,w1,w19],[w5,w3,w1,w19,w31],[w28,w5,w3,w1,w19],[w29,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 5) (nx := s17_x_3) (decHints s17_P 10 [438439260448]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 12 [2168448397824889312]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 17708423943926379968
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [64,128,1024,8192,16384]
def s18_QM : List Nat := [4,16,2048]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17834526657667463040
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,13,14],[1,3,5,6,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,8192,16384]
def s19_QM : List Nat := [2,8,32,64,2048]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 1446803456761533460
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,16]
def s20_QM : List Nat := [1,8,32,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 2 4 16 17 255 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3]]
def s20_d_1 : List (List Nat) := [[w18,w16],[w4,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 2 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w5,w3,w16],[w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 2) (nx := s20_x_1) (decHints s20_P 2 [16]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 2 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 2) (nx := s20_x_2) (decHints s20_P 4 [12306]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 8391460049216894068
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,16,32,64]
def s21_QM : List Nat := [1,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 3 4 2 4 85 255 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 3 := lowSearch s21_B s21_l_2 (by decide +kernel)

def s22_T : Nat := 1679868293765142352
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],true),(3689348814741910323,3,[0,2,3],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(0,0,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,6,8,9,10,12],[0,1,2,5,7,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,64,256,512,1024,4096]
def s22_QM : List Nat := [1,2,4,32,128,2048,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 11 11 511 6 9 512 35253226045953 18014398509481983 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,2,1,3,15,8,12,19,20,11,18,6,24,25,14,17],[21,22,49,4,13,16,7,9,23,10,27,28,29,30,31,34],[35,43,47,5,26,32,33,36,37,38,39,40,41,42,44,45],[46,48,50]]
def s22_d_2 : List (List Nat) := [[w32,w33,w5],[w32,w34,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 2 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w36,w5,w3,w1],[w14,w37,w1,w19],[w38,w5,w1,w19],[w33,w5,w1,w19],[w32,w5,w35,w16],[w5,w39,w1,w19],[w5,w40,w35,w1],[w41,w14,w29,w1],[w32,w14,w29,w3],[w32,w14,w5,w35],[w34,w3,w1,w19],[w32,w42,w5,w3],[w34,w35,w1,w19],[w32,w5,w35,w43],[w32,w42,w5,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 2) (nx := s22_x_2) (decHints s22_P 4 [26265]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 15 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w5,w3,w1,w44,w19],[w5,w45,w3,w1,w19],[w5,w46,w3,w1,w19],[w4,w14,w3,w1,w19],[w14,w3,w1,w16,w19],[w5,w37,w1,w16,w19],[w5,w37,w1,w19],[w47,w5,w1,w16,w19],[w5,w35,w1,w16,w19],[w41,w5,w1,w16,w19],[w5,w3,w48,w16,w19],[w32,w5,w3,w16,w19],[w5,w3,w1,w49,w19],[w50,w5,w3,w1,w19],[w51,w5,w3,w1,w19],[w5,w40,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 32 [7548145300413649184,4767816960341291827,4927491]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w14,w29,w3,w1,w19],[w14,w5,w35,w1,w19],[w41,w14,w5,w1,w19],[w14,w5,w3,w48,w19],[w32,w14,w5,w3,w19],[w5,w3,w1,w52,w19],[w53,w5,w3,w1,w19],[w41,w29,w5,w1],[w32,w29,w5,w3,w1],[w5,w3,w54,w1,w19],[w55,w5,w3,w1,w19],[w5,w56,w3,w1,w19],[w5,w3,w1,w57,w19],[w5,w3,w58,w1,w19],[w5,w3,w1,w43,w19],[w42,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 40 [2522445780506843041,248437611809190667,7710465319347770115]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w32,w5,w35,w3,w1],[w5,w35,w58,w1,w19],[w5,w35,w1,w43,w19],[w42,w5,w35,w1,w19],[w32,w5,w35,w1],[w5,w3,w1,w59,w19],[w32,w5,w3,w48,w1],[w5,w60,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 25 [1157904333945531136,2320112162972893872]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ (s22_d_4_1 ++ s22_d_4_2))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 (LevelN_append s22_l_4_1 s22_l_4_2))
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 40 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w4,w5,w3,w1,w19],[w5,w3,w1,w16,w19],[w14,w5,w3,w1,w19],[w29,w5,w3,w1,w19],[w5,w12,w3,w1,w19],[w10,w5,w3,w1,w19],[w5,w35,w3,w1,w19],[w5,w35,w1,w19],[w41,w5,w1,w19],[w5,w3,w48,w1,w19],[w32,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 40) (nx := s22_x_4) (decHints s22_P 240 [2317578180091912736,16952184661225782050,2487968327226012651,3459648637432982363,2460130546480655138,2394837600835439611,12836028714997985283,2720539331727073583,991094283769688780,1369097739540901936,3606574267127500737,216222474130501637,3836317844518273027,26235254181250421,13886861648175312400,12876474276886883857,12817661383523971781,1707166625311718695,8868005578518117483,273]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 11 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 11) (nx := s22_x_5) (decHints s22_P 26 [304873862747820546,410135910662058155]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 4017272166323075008
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s23_B s11_B s11_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,512,1024,4096,8192]
def s23_QM : List Nat := [2,4,8,16,2048,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 63 6 6 64 1090785345 68719476735 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s23_d_3 : List (List Nat) := [[w5,w61,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [4]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w5,w3,w48,w1,w19],[w5,w3,w1,w19,w62],[w63,w5,w3,w1,w19],[w32,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 12 [35597245875458]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 4 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 4) (nx := s23_x_4) (decHints s23_P 15 [8322109356397044448,152]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 3896799038016861716
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (18374966859414961920,4,[1,0,2],false) := mkSlice (w := 8) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,0,2],false),(1085102592571150095,4,[0,3,1],false),(3689348814741910323,3,[0,3,2],false)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,9,10,12,13],[0,1,3,5,6,7,8,11,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,512,1024,4096,8192]
def s24_QM : List Nat := [1,2,8,32,64,128,256,2048,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 8 8 511 5 9 512 68853957121 35184372088831 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[5,3,1,7,6,4,8,10,9,0,2]]
def s24_d_3 : List (List Nat) := [[w3,w18,w16,w19],[w5,w3,w6,w19],[w8,w3,w16,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 3 [553]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w5,w3,w18,w1,w19],[w8,w5,w3,w1,w19],[w5,w3,w16,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 3) (nx := s24_x_3) (decHints s24_P 22 [2612095924197413286,2376228]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 26 [3553868971205736547,32989967888432]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 2169628980919669264
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (71776119077928960,4,[0,2,1],false) := mkSlice (w := 16) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18446462603027742720,6,[2,0,3,1],false) := mkSlice (w := 16) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (6124988953138320640,4,[1,4,2],false) := mkSlice (w := 8) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18374966859414961920,6,[1,2,0,4],false) := mkSlice (w := 8) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (1080880403494997760,3,[1,4,0],false) := mkSlice (w := 8) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(56294136361779,4,[0,3,2],false),(71776119077928960,4,[0,2,1],false),(18446462603027742720,6,[2,0,3,1],false),(6124988953138320640,4,[1,4,2],false),(18374966859414961920,6,[1,2,0,4],false),(723401728380766730,3,[1,4,3],false),(3689292520605548544,4,[0,3,2],false),(23925738098196565,4,[1,4,2],false),(1080880403494997760,3,[1,4,0],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(3,0,1)]),(0,[(0,0,1)]),(2,[(0,1,2),(1,4,3)]),(3,[]),(2,[(1,0,2),(0,4,1)]),(4,[(1,0,2)]),(5,[]),(0,[]),(6,[]),(4,[(1,0,2),(1,0,1)]),(7,[]),(7,[(0,0,1)]),(4,[(0,0,3)]),(2,[(0,1,2),(1,4,0)]),(2,[(0,1,2)]),(3,[(0,0,1)]),(4,[(3,1,3)]),(8,[]),(2,[(2,2,3),(1,4,0)]),(4,[(0,0,3),(1,4,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(4,[(1,0,1)]),(2,[(3,0,2)]),(4,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[4,9,12,18,19,20,25,27],[0,1,2,5,6,8,11,13,14,16,17,21,22,23,24,29,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,512,4096,262144,524288,1048576,33554432,134217728]
def s25_QM : List Nat := [1,2,4,32,64,256,2048,8192,16384,65536,131072,2097152,4194304,8388608,16777216,536870912,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 28 28 131071 8 17 131072 (ofL [2251816993685505,576465150383489280]) (ofL [1152921504606846975,1152921504606846975,65535]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[5,9,8,1,3,12,10,14,0,7,18,28,29,31,26,30],[35,17,2,32,39,19,4,33,34,36,38,16,41,37,40,21],[42,24,13,20,46,25,48,27,6,11,15,22,23,43,44,45],[47]]
def s25_d_3 : List (List Nat) := [[w15,w64,w1,w65],[w66,w14,w3,w65],[w30,w3,w67,w1],[w68,w5,w69,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 4 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w70,w18,w1,w9,w65],[w47,w5,w69,w1,w19],[w30,w3,w15,w1,w65],[w14,w3,w64,w1,w65],[w14,w30,w69,w3,w1],[w5,w3,w67,w1,w19],[w5,w64,w1,w9,w65],[w5,w3,w1,w71,w65],[w66,w5,w3,w1,w65],[w68,w5,w3,w1,w65],[w5,w69,w3,w1,w72],[w30,w5,w3,w1,w73],[w74,w3,w1,w75,w65],[w32,w5,w3,w1,w73],[w76,w5,w3,w1,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 4) (nx := s25_x_3) (decHints s25_P 19 [4950777292888519480,36077021633294523]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 15 = s25_d_4.length := rfl
def s25_d_5_0 : List (List Nat) := [[w30,w3,w18,w1,w65],[w18,w1,w9,w19,w65],[w3,w17,w18,w1,w65],[w32,w3,w18,w1,w65],[w47,w5,w3,w1,w19,w65],[w5,w69,w3,w1,w16,w19],[w5,w3,w15,w1,w19,w65],[w14,w30,w3,w1,w65],[w14,w5,w69,w3,w1,w19],[w5,w3,w64,w1,w65],[w5,w3,w1,w72,w65],[w30,w5,w3,w1,w9,w65],[w30,w5,w69,w3,w1],[w77,w30,w5,w3,w1],[w32,w5,w3,w1,w9,w65],[w70,w5,w3,w1,w9,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 15) (nx := s25_x_4) (decHints s25_P 185 [423976227745964041,17010401534675391008,16285091165391905035,135727160399897397,12693250530469877253,3108046850413171972,13242584780802404384,15780660373459175688,2646915152741118692,18229212686634197472,883866750223589888,10046156682992673911,2469144820755766084,13236978914383110722,33071083658]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w5,w3,w1,w75,w65],[w5,w3,w1,w73,w19],[w32,w5,w69,w3,w1],[w5,w3,w78,w1,w65],[w32,w77,w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 15) (nx := s25_x_4) (decHints s25_P 71 [6019061487102873736,14258762124129519756,9736279602783109572,3723160777275851747,3648815251885600771,9431097907]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 21 = s25_d_5.length := rfl
def s25_d_6_0 : List (List Nat) := [[w5,w3,w18,w1,w19,w65],[w3,w18,w1,w19,w65],[w8,w3,w1,w19,w65],[w5,w3,w1,w16,w19,w65],[w14,w5,w3,w1,w19,w65],[w30,w5,w3,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 21) (nx := s25_x_5) (decHints s25_P 201 [3096362720695008,2382686914823127184,2312059777122848814,1157458165568110614,7052963572683498078,1161390016909316129,5625805304494034944,16150436102716609248,15903627215984664609,1612620740616650752,7067557724278337794,25647216821604966,198967770730064720,16166618644537735982,13997403437200087841,29630656]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w5,w3,w1,w9,w19,w65],[w13,w5,w3,w1,w19,w65],[w41,w5,w3,w1,w65],[w5,w69,w3,w1,w19],[w32,w5,w3,w1,w65],[w77,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 21) (nx := s25_x_5) (decHints s25_P 197 [1255548958408776466,1231195491566428449,7017137450363389637,5908725052154585601,2585384092041614869,15371595133846885906,1225278239192208723,7768171344110309456,15195460100348931019,153133120034569748,240150932587140400,13988215764963099314,12428566819166237237,14564122094060289074,849538357637851681]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (s25_d_6_0 ++ s25_d_6_1)
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append s25_l_6_0 s25_l_6_1)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 12 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 12) (nx := s25_x_6) (decHints s25_P 52 [626047632757862576,12815855882084221131,13912395414952456213,14727328487361755932,989960982]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1661853620373559056
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(18374966859414961920,4,[0,1,2],true)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[0]],[4,8,9,10],[0,1,2,5,6,11,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,256,512,1024]
def s26_QM : List Nat := [1,2,4,32,64,2048,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 3 3 255 4 8 256 16843009 4294967295 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[2,0,1,3,4,6,9,8,10,5]]
def s26_d_2 : List (List Nat) := [[w32,w47,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w47,w5,w1,w19],[w32,w5,w3,w16],[w5,w40,w3,w1],[w32,w13,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 2 [51]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 4 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w5,w3,w18,w1,w19],[w5,w3,w1,w16,w19],[w13,w5,w3,w1,w19],[w32,w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 4) (nx := s26_x_3) (decHints s26_P 13 [1539591246988065]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 22 [10552497982320746801,87949826]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 8603132461567997796
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,32,256,512,1024,4096]
def s27_QM : List Nat := [1,2,8,16,128,2048]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 6 6 64 1090785345 68719476735 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 6852042185405585424
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (18374966859414961920,5,[0,2,1,4],false) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (18446462603027742720,5,[3,1,0,2],true) := mkSlice (w := 16) s28_B s16_B s16_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false),(868082074056920076,3,[0,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(723401728380766730,3,[1,3,4],false),(3674993371882992384,3,[0,2,4],false),(14757395258967641292,6,[0,2,4,3],false),(18374966859414961920,5,[0,2,1,4],false),(281470681808895,6,[0,1,3,2],false),(18446462603027742720,5,[3,1,0,2],true)]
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
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,4,1)]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2),(0,4,1)]),(4,[]),(5,[]),(5,[(0,0,1)]),(0,[]),(0,[(0,0,2)]),(6,[]),(7,[]),(8,[]),(5,[(1,0,1)]),(5,[(2,0,1)]),(5,[(1,1,2)]),(0,[(1,2,3)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,11,14,16,17,18,25,26,27,28],[0,1,3,5,6,9,10,15,19,21,22,29])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,2048,16384,65536,131072,262144,33554432,67108864,134217728,268435456]
def s28_QM : List Nat := [1,2,8,32,64,512,1024,32768,524288,2097152,4194304,536870912]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 17 17 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,3,6,8,11,15,12,16,1,10,5,7,13,17,18,14],[0,4,9,19,20,21]]
def s28_d_5 : List (List Nat) := [[w79,w5,w1,w19,w65],[w5,w37,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 12 [4972707515992155]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 2 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w11,w5,w3,w1,w19,w65],[w5,w3,w1,w16,w19,w65],[w22,w5,w3,w1,w19,w65],[w14,w5,w3,w1,w19,w65],[w5,w3,w1,w19,w80]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 2) (nx := s28_x_5) (decHints s28_P 146 [216220108394201104,12988388335850359163,72339116443828496,1953191289611688704,19725485849391841,1172646988342170154,36627000354097921,6830167943295123,8174052023512107009,8377944836347617633,30]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 5 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 5) (nx := s28_x_6) (decHints s28_P 22 [16437639155400487394,16376296283085979169,1]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 6879353401410871160
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[3,5,6,9,10,12],[1,2,7,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,64,512,1024,4096]
def s29_QM : List Nat := [2,4,128,8192]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 15 6 4 16 1118481 16777215 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,2,3,1]]
def s29_d_5 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 14 [2305900047957504480,30]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 4546234634905024592
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,4,3],false) := mkSlice (w := 2) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (12297641735351828480,4,[3,1,2],true) := mkSlice (w := 17) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[0,2,4,3],false),(2459565876494606882,3,[2,3,4],false),(6124988953138320640,4,[1,2,4],false),(23925738098196565,4,[1,2,4],false),(3689348814741910323,4,[0,3,2,4],false),(12297641735351828480,4,[3,1,2],true),(18374966859414961920,6,[1,0,2,4],false),(12297829382473034410,6,[1,2,4,3],false),(281470681808895,6,[0,1,3,2],false),(71777214294589695,7,[0,1,2,4],false),(723401728380766730,3,[1,3,4],false),(868082074056920076,3,[0,3,4],false),(187647121205930,4,[1,2,3],false),(17361641481138401520,4,[3,4,1,0],true),(225176545447116,4,[0,3,2],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(3,0,1)]),(3,[(0,0,1)]),(2,[(0,0,1)]),(4,[(2,0,1)]),(2,[]),(5,[]),(0,[(2,0,3),(1,0,2)]),(6,[(0,0,1),(0,0,2)]),(7,[]),(0,[(2,0,3)]),(8,[(2,0,2),(0,0,1)]),(9,[]),(0,[(2,0,3),(1,4,1)]),(7,[(1,0,1)]),(0,[]),(10,[]),(9,[(0,0,1),(1,4,2)]),(6,[]),(8,[]),(9,[(0,0,1)]),(6,[(0,0,1)]),(11,[]),(8,[(2,0,2)]),(12,[]),(0,[(2,0,2),(2,0,3)]),(9,[(0,1,2)]),(6,[(0,0,2)]),(6,[(2,0,2)]),(8,[(0,1,3),(1,4,2)]),(9,[(0,1,2),(1,4,3)]),(6,[(1,2,3)]),(9,[(1,2,3)]),(8,[(3,1,3)]),(13,[]),(14,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(8,[(0,1,3)]),(9,[(2,1,2)]),(8,[(2,1,3)]),(9,[(2,1,3)]),(9,[(2,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,6,11,12,13,14,16,17,18,20,25,26,27,28,29],[0,1,3,5,9,10,15,19,21,22,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,64,2048,4096,8192,16384,65536,131072,262144,1048576,33554432,67108864,134217728,268435456,536870912]
def s30_QM : List Nat := [1,2,8,32,512,1024,32768,524288,2097152,4194304,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 45 45 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[7,10,6,16,20,1,13,19,11,17,24,27,25,5,23,21],[35,29,22,12,45,48,49,47,8,46,28,51,32,33,36,58],[41,43,44,9,15,50,53,54,40,3,26,52,55,56,39,57],[61,0,2,4,14,18,30,31,34,37,38,59,60,42,62,63]]
def s30_d_4 : List (List Nat) := [[w81,w82,w3,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 1 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w5,w12,w20,w19,w65],[w28,w3,w1,w83],[w28,w2,w12,w1,w65],[w81,w28,w12,w3,w1,w65],[w81,w28,w10,w3,w1,w65],[w5,w82,w3,w1,w65],[w5,w3,w1,w84,w65,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 1) (nx := s30_x_4) (decHints s30_P 47 [2501994532167607661,12879646986388513458,2173849997694238221,13054622926379887496,22982007634]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 7 = s30_d_5.length := rfl
def s30_d_6_0 : List (List Nat) := [[w5,w3,w1,w20,w19,w65],[w86,w5,w3,w1,w19,w65],[w5,w3,w1,w19,w83],[w28,w2,w3,w1,w65],[w2,w5,w12,w1,w19,w65],[w79,w5,w3,w1,w19,w65],[w5,w3,w1,w19,w87],[w5,w21,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 7) (nx := s30_x_5) (decHints s30_P 216 [5920475602195431970,2173322384325040569,1239616100080510637,2594150863926801171,5972031679569745182,16149384759283135963,281390212925909125,2317984581834315696,9850191295771840176,5859553872002976542,6396616793839786425,2383120583378586508,16303035493490307362,10643053758319307089,1302206604445090274,8607050763360948770,23957882469]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w81,w28,w3,w1,w65],[w28,w5,w12,w3,w1,w65],[w28,w10,w5,w3,w1,w65],[w81,w5,w12,w3,w1,w19,w65],[w81,w10,w5,w3,w1,w19,w65],[w10,w5,w12,w1,w19,w65],[w5,w12,w3,w1,w84,w65],[w5,w12,w3,w1,w19,w65,w85],[w5,w12,w3,w1,w19,w65,w80],[w5,w88,w3,w1,w19,w65],[w5,w89,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 7) (nx := s30_x_5) (decHints s30_P 198 [1233425215730878122,13545890528551919137,8846753504458828540,6380677430665787387,13224126101796193707,9837305323735922038,1947956766306770954,1946031042375848368,2689552033894323643,6967272399871010085,418003902139289797,72345381815632324,6570755599233205054,3694042478966488149,16705236646655844,944]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (s30_d_6_0 ++ s30_d_6_1)
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append s30_l_6_0 s30_l_6_1)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 19 = s30_d_6.length := rfl
def s30_d_7_0 : List (List Nat) := [[w2,w5,w3,w1,w19,w65],[w11,w5,w3,w1,w19,w65],[w22,w5,w3,w1,w19,w65],[w28,w5,w3,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 19) (nx := s30_x_6) (decHints s30_P 199 [13741083462748725553,145283193505270628,2382740521436184779,7943139378395920353,12803735604172022555,13993302114107174916,2324528601361420570,1323515218711544000,12682613612351510942,2386910117495512609,2747495995794465313,2513362763735508775,7632987357027553,1297073732509098523,14707570979183912726,175966966677976]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w81,w5,w3,w1,w19,w65],[w5,w12,w3,w1,w19,w65],[w10,w5,w3,w1,w19,w65],[w90,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 19) (nx := s30_x_6) (decHints s30_P 214 [12682166250424500545,16240103884249038849,5565654390428253230,2692662066640183869,6438210384059245845,14074546926553669131,826130090492108340,13857594695026258103,15644954792210588493,2672065203076324501,7185307849262511299,6030851255886166853,2374836725345535323,7740346003961894101,6659518020905024347,918092478677099,3893088125299195964,14043146004350885966,21005353446]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w5,w3,w1,w19,w65,w80],[w91,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 19) (nx := s30_x_6) (decHints s30_P 105 [281493297712096,13961654465916679633,3458817500567838274,496523939210353452,72372072734918406,8097547189112472366,4292463424623108208,14492095107466512699,5377370651799]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ (s30_d_7_1 ++ s30_d_7_2))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 (LevelN_append s30_l_7_1 s30_l_7_2))
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 10 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 10) (nx := s30_x_7) (decHints s30_P 38 [13120782089411703195,7161581278947120154,7263387290262623043,30]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 2022147088205224976
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,10,11,12],[0,2,3,5,6,8,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,1024,2048,4096]
def s31_QM : List Nat := [1,4,8,32,64,256,512,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 4 10 1024 1074791425 1099511627775 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 2239344546487189504
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (9838263505978427528,4,[2,4,3],false) := mkSlice (w := 3) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,2,1,4],false) := mkSlice (w := 8) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (17361641481138401520,5,[0,1,4,3],false) := mkSlice (w := 4) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (18446462603027742720,4,[3,0,2,1],true) := mkSlice (w := 16) s32_B s18_B s18_L (by decide +kernel)
def s32_Z : List SliceD := [(9838263505978427528,4,[2,4,3],false),(12297829382473034410,6,[2,1,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(18374966859414961920,6,[0,2,1,4],false),(17361641481138401520,5,[0,1,4,3],false),(4919131752989213764,4,[2,4,3],false),(18446462603027742720,4,[3,0,2,1],true)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1),(0,0,3)]),(4,[]),(5,[(0,0,2)]),(0,[]),(6,[]),(3,[(0,1,2),(0,1,3)]),(2,[(0,0,2)]),(3,[(3,1,2)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(2,2,3)]),(0,[(0,1,2)]),(4,[(0,1,3)]),(3,[(0,2,3)]),(2,[(0,0,3),(0,0,2)]),(1,[(0,0,3),(3,4,1)]),(2,[(0,1,3),(3,4,2)]),(1,[(0,0,3),(3,4,2)]),(2,[(0,0,1)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(1,[(0,0,3)]),(2,[(0,1,3)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(1,[(2,0,3)]),(2,[(2,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[14,15,16,17,20,25,26,27,28],[1,3,4,6,7,8,10,11,12,13,18,19,21,22,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16384,32768,65536,131072,1048576,33554432,67108864,134217728,268435456]
def s32_QM : List Nat := [2,8,16,64,128,256,1024,2048,4096,8192,262144,524288,2097152,4194304,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 31 31 131071 9 17 131072 (ofL [2251816993685505,576465150383489280,65536]) (ofL [1152921504606846975,1152921504606846975,8589934591]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[7,2,5,3,1,8,10,31,12,16,34,36,20,21,27,32],[33,17,18,14,35,37,22,23,25,26,0,6,38,39,41,42],[43,28,4,9,11,13,15,19,40,44,45,24,46,47,48,49],[29,30]]
def s32_d_4 : List (List Nat) := [[w92,w5,w3,w1,w65],[w5,w35,w69,w1,w93],[w5,w35,w3,w94,w65],[w95,w5,w35,w69,w1],[w5,w3,w1,w96,w65],[w97,w5,w3,w1,w65],[w5,w35,w89,w1,w65],[w98,w5,w3,w1,w65],[w5,w99,w3,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [251]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 9 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w5,w100,w3,w1,w19,w65],[w101,w5,w3,w1,w19,w65],[w5,w12,w69,w1,w19,w65],[w5,w12,w3,w102,w19,w65],[w5,w103,w35,w3,w1,w65],[w42,w5,w35,w3,w1,w65],[w5,w104,w35,w3,w1,w65],[w5,w35,w3,w1,w65,w93],[w105,w5,w35,w3,w1,w65],[w95,w5,w35,w3,w1,w65],[w5,w35,w69,w1,w65],[w5,w35,w3,w102,w1,w65],[w91,w5,w35,w3,w1,w65],[w106,w5,w3,w1,w19,w65],[w5,w3,w107,w1,w19,w65],[w108,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 9) (nx := s32_x_4) (decHints s32_P 73 [631912158023742228,13586058992853565638,8049821535269243654,554078522506780720,432549731404237619,14713454878626234795]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w109,w5,w3,w102,w1,w65],[w109,w5,w3,w1,w65],[w5,w89,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 9) (nx := s32_x_4) (decHints s32_P 16 [12876566154045469107,3009649774342577]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := (s32_d_5_0 ++ s32_d_5_1)
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append s32_l_5_0 s32_l_5_1)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 19 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w5,w12,w3,w1,w19,w65],[w5,w35,w3,w1,w65],[w5,w69,w3,w1,w19,w65],[w90,w5,w3,w1,w19,w65],[w5,w3,w102,w1,w19,w65],[w91,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 19) (nx := s32_x_5) (decHints s32_P 207 [3148579107129868353,13067057120919292850,16152729303528776228,12696457014787039329,3318522638026979737,1442305666088820796,2811667495822311883,12683737468381871810,1248697767859979206,2164176677268235525,2215120107124838413,9060875371683070443,4268046008474796496,2460005688419734323,6111390266328109349,6134585889208939346,572877916]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 6 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 6) (nx := s32_x_6) (decHints s32_P 33 [3468462679165637649,12840378952866541643,506596137]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 6179032973313070528
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s33_B s21_B s21_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,1024,16384]
def s33_QM : List Nat := [4,16,2048,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 15 4 4 16 4369 65535 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 1519243594963447808
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (18374966859414961920,7,[0,1,4,2],false) := mkSlice (w := 8) s34_B s22_B s22_L (by decide +kernel)
def s34_Z : List SliceD := [(18374966859414961920,7,[0,1,4,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[12,13,14,18,20,24],[2,4,5,6,8,9,15,19,21,22,25,29])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4096,8192,16384,262144,1048576,16777216]
def s34_QM : List Nat := [4,16,32,64,256,512,32768,524288,2097152,4194304,33554432,536870912]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4095 6 12 4096 1153203048319815681 (ofL [1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [118752]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 8531636726545151590
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s35_B s5_B s5_L (by decide +kernel)
def s35_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[1,2,5,6,9,10,12],[0,3,4,8])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,32,64,512,1024,4096]
def s35_QM : List Nat := [1,8,16,256]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 15 7 4 16 17895697 268435455 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2784]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 6293759177677860000
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,6,[4,1,3,2],false) := mkSlice (w := 1) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (17361641481138401520,5,[0,4,1,3],false) := mkSlice (w := 4) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (18374966859414961920,6,[0,2,4,1],false) := mkSlice (w := 8) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (14757395258967641292,5,[0,4,2,3],false) := mkSlice (w := 2) s36_B s27_B s27_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,6,[4,1,3,2],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,4,1,3],false),(18374966859414961920,6,[0,2,4,1],false),(71777214294589695,6,[1,0,2,4],false),(14355442858917939,4,[0,2,4],false),(14757395258967641292,5,[0,4,2,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[5,7,10,11,14,17,18,20,24,25,28],[1,2,3,4,6,8,12,19,21,29])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,128,1024,2048,16384,131072,262144,1048576,16777216,33554432,268435456]
def s36_QM : List Nat := [2,4,8,16,64,256,4096,524288,2097152,536870912]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 7 7 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,3,1,2,4,5,6]]
def s36_d_7 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 26 [7286283315531747296,90601073230885477]) s36_cfg (LevelN_nil true s36_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 5854768852264571200
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := fun _ h => by cases h
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,8,12],[0,2,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide +kernel)
def s37_PM : List Nat := [64,256,4096]
def s37_QM : List Nat := [1,4,16,128,1024,8192]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 63 3 6 64 4161 262143 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := []
def s37_d_3 : List (List Nat) := [[w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 8304708358426869824
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (17361641481138401520,4,[0,3,4,1],false) := mkSlice (w := 4) s38_B s33_B s33_L (by decide +kernel)
def s38_Z : List SliceD := [(17361641481138401520,4,[0,3,4,1],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[6,14,22,28],[2,4,7,12,20,26,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [64,16384,4194304,268435456]
def s38_QM : List Nat := [4,16,128,4096,1048576,67108864,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 127 4 7 128 2113665 268435455 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def stop_T : Nat := 6338912717477253888
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8),(4,4,20),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757170082422194176,6,[0,3,2,5],false) := mkSlice (w := 18) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (57421771435671756,4,[2,4,0,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,6,[1,0,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,5,3,2],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829379609722880,6,[3,2,4,1],false) := mkSlice (w := 33) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,5,3,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,3,4,5],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,6,[1,0,5,3],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (858993459,5,[0,2,4,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,2,4,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361376567555522560,5,[5,1,0,3],true) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (264913582878960,6,[0,1,5,3],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085102592318504960,4,[0,1,3],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374686483949813760,4,[5,2,0,1],true) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (67555025218437360,4,[0,1,5,4],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4294901760,7,[1,0,3,2],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (868082074056920076,4,[0,3,5],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,4,3,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (281470681743360,6,[2,0,1,3],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,1,3,4,5],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,3,5,4],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,0,3,5,2],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (281470681808895,8,[2,1,0,5,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (280375465148160,4,[5,2,0,1],true) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1431655765,4,[1,2,4,3],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4294967295,8,[1,0,2,4,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,3,2,4],false) := mkSlice (w := 34) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,2,1,4,3],false) := mkSlice (w := 32) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18446462598732840960,6,[0,1,3,2],false) := mkSlice (w := 48) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (71776119077928960,4,[0,1,5,2],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (47851476196393130,4,[2,4,1,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,1,5,4],false) := mkSlice (w := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12297641735351828480,6,[1,3,2,5],false) := mkSlice (w := 17) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14714328930390887475,5,[0,1,5,2,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(3689292520605548544,4,[0,2,3],false),(2459565876494606882,4,[2,4,3],false),(14757170082422194176,6,[0,3,2,5],false),(57421771435671756,4,[2,4,0,5],false),(16557098929935,6,[1,0,5,3],false),(723401728380766730,4,[1,5,3],false),(6148820867675914240,4,[1,5,3,2],false),(12297829379609722880,6,[3,2,4,1],false),(5787213827046133840,4,[1,5,3,4],false),(13889313184910721216,6,[0,3,4,5],false),(1085086035472220160,6,[1,0,5,3],false),(858993459,5,[0,2,4,3],false),(3689348813882916864,5,[0,2,4,3],false),(17361376567555522560,5,[5,1,0,3],true),(264913582878960,6,[0,1,5,3],false),(1085102592318504960,4,[0,1,3],false),(18374686483949813760,4,[5,2,0,1],true),(67555025218437360,4,[0,1,5,4],false),(4294901760,7,[1,0,3,2],false),(868082074056920076,4,[0,3,5],false),(4919131752989213764,4,[2,4,3,5],false),(281470681743360,6,[2,0,1,3],false),(12297829382473034410,8,[2,1,3,4,5],false),(17361641481138401520,8,[0,1,3,5,4],false),(18446462603027742720,9,[1,0,3,5,2],false),(281470681808895,8,[2,1,0,5,3],false),(280375465148160,4,[5,2,0,1],true),(1431655765,4,[1,2,4,3],false),(4294967295,8,[1,0,2,4,3],false),(14757395255531667456,5,[0,3,2,4],false),(18446744069414584320,8,[0,2,1,4,3],false),(18446462598732840960,6,[0,1,3,2],false),(71776119077928960,4,[0,1,5,2],false),(47851476196393130,4,[2,4,1,5],false),(11574427654092267680,4,[3,1,5,4],false),(4042322160,6,[0,1,3,4],false),(12297641735351828480,6,[1,3,2,5],false),(14714328930390887475,5,[0,1,5,2,4],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[(1,1,2)]),(2,[(1,0,1),(1,4,2)]),(3,[(0,0,1)]),(2,[(1,0,2),(2,4,1)]),(4,[(2,0,2),(0,0,1)]),(5,[(2,0,1)]),(1,[(2,1,2)]),(6,[(2,0,1)]),(7,[(1,1,3),(1,0,3)]),(8,[(2,0,1)]),(9,[(1,0,1),(0,4,3)]),(10,[(2,0,2),(0,0,1)]),(9,[(3,1,2)]),(9,[(1,0,1),(3,4,2)]),(6,[]),(2,[(1,0,2)]),(11,[(1,2,3),(0,4,1)]),(0,[]),(12,[(1,2,3),(0,4,1)]),(5,[]),(7,[(1,1,3),(1,0,2)]),(13,[(3,0,1)]),(14,[(2,1,2),(0,0,1)]),(4,[]),(11,[(0,1,2)]),(4,[(1,0,3),(0,4,1)]),(5,[(0,0,1)]),(15,[(0,0,1)]),(7,[(2,1,3),(1,0,2)]),(2,[(1,0,1)]),(9,[(3,0,1)]),(2,[(3,0,1)]),(16,[]),(11,[(3,0,3),(3,4,1)]),(11,[(0,0,3)]),(3,[]),(7,[(2,0,3)]),(7,[(1,0,3)]),(0,[(0,0,2)]),(2,[(0,0,1),(1,0,1)]),(17,[]),(7,[(0,1,2),(2,0,1)]),(4,[(0,0,1),(0,0,3)]),(7,[(0,1,2),(1,4,3)]),(18,[(0,1,3),(1,2,3)]),(7,[(0,1,2),(1,4,0)]),(2,[(1,1,2)]),(2,[(1,1,2),(2,4,0)]),(19,[]),(7,[(1,0,2),(0,4,1)]),(2,[(0,0,1),(1,4,3)]),(20,[(0,0,1)]),(21,[(0,1,2),(0,0,3)]),(4,[(0,0,1)]),(18,[(1,0,2),(0,4,1)]),(14,[(0,1,3),(0,1,2)]),(11,[(3,0,3)]),(17,[(0,0,1)]),(22,[(3,2,3),(1,0,1)]),(8,[]),(9,[(0,0,1),(1,0,1)]),(12,[(0,0,3)]),(11,[]),(9,[(1,0,1)]),(11,[(1,2,3)]),(11,[(2,2,3)]),(7,[(3,0,2),(1,1,3)]),(12,[(1,2,3)]),(21,[(0,1,2),(1,4,0)]),(7,[(1,1,3)]),(9,[(0,0,1)]),(22,[(1,0,1),(1,2,3)]),(9,[(1,0,2)]),(14,[(0,0,1)]),(7,[(2,1,3),(0,1,2)]),(18,[(0,0,1),(3,4,3)]),(23,[]),(20,[]),(22,[(2,0,1),(1,2,3)]),(9,[(1,1,2)]),(7,[(3,0,2),(2,1,3)]),(21,[(0,1,2),(3,4,0)]),(22,[(2,1,4),(2,0,1)]),(7,[(2,1,3)]),(9,[]),(24,[]),(25,[(1,1,4),(0,5,2)]),(18,[(0,0,1),(0,4,3)]),(21,[(0,1,3)]),(25,[]),(26,[]),(22,[(1,1,2),(1,5,3)]),(22,[(2,1,4),(3,2,3)]),(11,[(0,0,1),(0,1,2)]),(22,[(0,0,3)]),(18,[(0,1,3),(0,0,1)]),(7,[(0,1,2)]),(21,[(0,1,3),(0,1,2)]),(22,[(1,1,2),(2,1,4)]),(7,[(3,0,2),(3,4,1)]),(24,[(0,0,1),(2,0,3)]),(25,[(0,1,2),(1,5,4)]),(13,[]),(25,[(0,1,2),(3,5,4)]),(7,[(3,0,2),(1,4,3)]),(22,[(3,2,3),(1,1,2)]),(12,[(3,0,3)]),(22,[(0,0,3),(2,1,2)]),(27,[]),(7,[(3,0,3)]),(9,[(2,0,1)]),(28,[]),(29,[(0,2,3)]),(21,[(3,2,3)]),(24,[(0,0,3)]),(4,[(0,0,2)]),(28,[(2,3,4)]),(30,[(2,3,4),(3,2,4)]),(22,[(3,2,3),(0,1,4)]),(30,[]),(30,[(2,3,4)]),(28,[(2,3,4),(3,0,4)]),(4,[(2,0,2)]),(21,[(1,2,3),(0,4,1)]),(22,[(3,2,3),(3,5,0)]),(23,[(3,2,4)]),(28,[(2,3,4),(3,5,2)]),(30,[(2,3,4),(3,5,1)]),(31,[]),(7,[(2,2,3),(1,4,0)]),(2,[]),(7,[(2,0,1)]),(32,[(0,0,1)]),(22,[(0,0,3),(3,0,2)]),(28,[(0,1,2),(0,2,3)]),(7,[(3,0,2)]),(9,[(0,0,1),(3,4,3)]),(7,[(1,2,3)]),(7,[(1,0,2)]),(7,[(2,1,2)]),(22,[(2,1,4),(1,2,3)]),(33,[(0,0,1)]),(24,[(0,0,1),(0,0,2)]),(25,[(0,1,3),(0,1,2)]),(7,[(0,0,1),(1,4,3)]),(18,[(0,2,3),(1,2,3)]),(7,[(3,0,1)]),(25,[(2,1,3),(0,1,2)]),(9,[(1,0,2),(2,4,1)]),(9,[(1,1,2),(2,4,0)]),(18,[(0,1,3),(3,4,2)]),(23,[(3,0,2),(1,5,4)]),(4,[(0,0,3)]),(34,[]),(32,[]),(4,[(2,0,3)]),(23,[(0,1,3),(1,2,4)]),(1,[]),(18,[(0,1,2),(0,4,3)]),(4,[(0,1,3)]),(18,[(0,1,2),(1,4,3)]),(4,[(2,1,3)]),(35,[(0,0,2),(1,4,1)]),(23,[(0,0,2),(1,5,3)]),(14,[(0,0,3)]),(18,[(0,1,2),(1,4,0)]),(28,[(0,2,3),(0,1,4)]),(9,[(0,0,1),(1,4,3)]),(24,[(0,1,2),(1,5,3)]),(24,[(2,0,2)]),(25,[(2,1,3),(0,2,4)]),(13,[(0,0,1)]),(28,[(0,2,3)]),(25,[(0,2,4),(0,1,3)]),(23,[(0,1,3),(1,0,2)]),(24,[(2,1,2),(0,0,3)]),(24,[(2,1,2),(2,0,3)]),(36,[(3,0,2)]),(24,[(0,0,2),(3,5,1)]),(2,[(3,1,2)]),(29,[]),(9,[(3,0,2)]),(25,[(0,1,4),(3,0,4)]),(12,[(0,1,2)]),(36,[(1,0,1)]),(18,[(0,2,3),(3,4,1)]),(25,[(0,1,3),(3,0,4)]),(18,[(1,2,3),(0,4,1)]),(18,[(1,2,3),(0,4,0)]),(21,[(0,0,3)]),(25,[(2,1,3),(3,0,4)]),(25,[(0,2,4),(3,0,4)]),(22,[(1,0,1),(1,1,2)]),(12,[]),(22,[(2,1,4),(1,0,1)]),(24,[(0,0,1),(1,5,2)]),(22,[(2,0,1),(0,0,3)]),(22,[(2,0,1),(1,1,2)]),(22,[(3,1,2),(2,0,1)]),(2,[(3,0,2)]),(22,[(3,2,3),(2,0,1)]),(25,[(0,2,4),(3,5,1)]),(24,[(0,0,1),(0,5,2)]),(24,[(0,0,1),(3,5,2)]),(22,[]),(33,[]),(22,[(3,2,3),(3,1,2)]),(24,[(0,0,1),(0,0,3)]),(24,[(0,0,1),(3,1,2)]),(11,[(0,0,1)]),(30,[(0,0,2),(0,0,1)]),(22,[(2,1,2)]),(25,[(0,2,4),(0,1,2)]),(30,[(0,0,2),(0,0,4)]),(25,[(3,1,4),(0,1,2)]),(22,[(3,2,3)]),(30,[(0,0,2),(2,3,4)]),(25,[(0,1,2),(3,2,4)]),(21,[(0,1,2)]),(22,[(1,1,2)]),(30,[(3,2,4)]),(28,[(3,0,4)]),(22,[(1,1,2),(0,5,0)]),(22,[(0,0,3),(1,1,2)]),(25,[(1,2,4),(0,5,1)]),(9,[(1,0,1),(2,4,3)]),(25,[(2,1,4),(3,5,2)]),(25,[(2,2,4),(3,5,1)]),(22,[(3,1,2),(0,0,3)]),(25,[(3,1,2)]),(11,[(2,1,2)]),(14,[]),(22,[(3,1,3),(1,5,2)]),(22,[(2,1,4),(3,1,3)]),(24,[(0,0,1),(3,0,2)]),(7,[(2,2,3)]),(22,[(3,1,2),(3,1,3)]),(10,[(0,0,1)]),(10,[(0,0,1),(0,0,3)]),(22,[(2,1,4)]),(22,[(3,2,4),(1,2,3)]),(22,[(3,2,3),(0,1,2)]),(25,[(0,1,2),(0,1,4)]),(22,[(0,1,2),(0,0,3)]),(28,[(0,2,4)]),(30,[(0,0,2),(0,1,4)]),(30,[(0,0,2),(2,1,4)]),(22,[(2,1,4),(2,0,2)]),(22,[(0,0,3),(1,5,1)]),(25,[(0,1,2)]),(22,[(0,0,3),(1,5,2)]),(24,[(0,0,1),(1,2,4)]),(22,[(3,2,3),(1,5,1)]),(7,[(0,0,3),(3,4,1)]),(18,[(3,0,1),(3,4,2)]),(23,[(2,0,2),(3,2,4)]),(30,[(0,0,1),(1,5,4)]),(18,[(0,1,3),(1,4,2)]),(22,[(2,1,4),(1,0,2)]),(10,[(2,0,2)]),(10,[(0,0,3)]),(24,[(0,0,2),(0,0,3)]),(30,[(0,0,1),(0,1,3)]),(30,[(2,0,4),(0,0,4)]),(28,[(2,3,4),(2,1,4)]),(18,[(2,1,2),(0,1,2)]),(25,[(2,2,4)]),(22,[(1,2,3)]),(18,[(0,1,2)]),(25,[(2,1,4)]),(30,[(0,0,4)]),(25,[(0,2,4),(3,5,3)]),(28,[(0,1,4),(3,5,2)]),(24,[(0,1,2),(3,5,0)]),(28,[(2,2,4)]),(23,[(0,0,2),(3,5,1)]),(23,[(0,0,2),(3,5,3)]),(15,[]),(24,[(0,1,2),(1,2,4)]),(28,[(2,3,4),(0,1,4)]),(22,[(2,0,2),(3,2,4)]),(18,[(0,1,2),(3,4,3)]),(24,[(2,0,3),(0,1,2)]),(25,[(0,2,4)]),(22,[(1,2,4),(1,2,3)]),(4,[(0,1,3),(3,4,2)]),(31,[(0,1,3)]),(4,[(0,1,3),(1,4,2)]),(21,[]),(18,[(0,0,3)]),(28,[(2,1,4),(0,2,3)]),(22,[(3,2,4),(0,0,3)]),(30,[(2,1,2),(0,1,3)]),(28,[(3,0,2),(0,2,3)]),(25,[(2,2,4),(0,1,3)]),(22,[(0,1,4),(0,0,3)]),(24,[(0,0,3),(3,1,2)]),(22,[(2,1,4),(1,5,2)]),(24,[(2,0,3),(3,1,2)]),(28,[(0,2,4),(0,2,3)]),(9,[(0,0,1),(1,4,2)]),(30,[(0,1,3),(1,5,4)]),(28,[(0,2,3),(1,5,4)]),(24,[(2,1,2),(3,5,0)]),(24,[(0,0,3),(3,0,2)]),(24,[(2,1,2)]),(25,[(2,1,3),(2,2,4)]),(23,[(2,0,2),(1,2,4)]),(4,[(1,1,3)]),(18,[(3,0,3),(3,4,1)]),(4,[(3,1,3)]),(18,[(3,0,3),(3,4,2)]),(21,[(2,0,2),(3,4,3)]),(18,[(3,0,3),(1,2,3)]),(21,[(2,0,2)]),(25,[(0,1,4),(3,5,2)]),(25,[(0,1,4)]),(37,[]),(24,[(0,0,2),(1,2,4)]),(24,[(2,0,2),(0,0,2)]),(24,[(2,0,2),(0,0,3)]),(22,[(2,0,2),(0,1,4)]),(18,[(3,2,3),(3,4,1)]),(25,[(2,1,3)]),(24,[(0,0,3),(1,2,4)]),(30,[(0,1,4),(3,5,0)]),(22,[(2,1,4),(0,0,2)]),(25,[(0,1,3)]),(24,[(2,0,3),(1,2,4)]),(7,[(0,0,1),(0,1,2)]),(25,[(3,0,4)]),(4,[(3,0,1)]),(24,[(1,2,4),(0,5,1)]),(24,[(1,2,4),(0,5,0)]),(24,[(0,0,1),(1,5,4)]),(22,[(1,0,1)]),(22,[(2,0,1)]),(24,[(0,0,1),(3,5,4)]),(28,[(0,0,1)]),(30,[(0,0,2)]),(24,[(0,0,1),(2,5,2)]),(22,[(3,1,2)]),(22,[(3,1,3)]),(24,[(0,1,2),(0,0,1)]),(22,[(0,1,2)]),(24,[(3,2,4),(0,0,1)]),(22,[(2,0,2)]),(28,[(3,0,1),(3,5,4)]),(30,[(2,0,2)]),(28,[(2,3,4),(3,0,1)]),(24,[(0,1,4),(3,5,0)]),(22,[(1,0,2)]),(24,[(0,1,4),(1,5,2)]),(23,[(3,0,2)]),(24,[(0,1,4),(3,5,2)]),(22,[(3,0,2)]),(30,[(2,3,4),(0,2,4)]),(24,[(0,1,4),(0,0,2)]),(24,[(2,0,3),(0,1,4)]),(30,[(2,2,4),(2,3,4)]),(28,[(2,0,4),(0,1,2)]),(24,[(2,0,2),(0,1,4)]),(30,[(0,0,1)]),(28,[(0,1,2)]),(24,[(0,1,4),(0,0,3)]),(24,[(2,1,2),(0,1,2)]),(23,[(0,0,2)]),(28,[(0,1,4)]),(25,[(0,2,4),(1,5,1)]),(30,[(2,0,4)]),(22,[(1,2,4)]),(28,[(2,1,4)]),(22,[(3,2,4)]),(22,[(0,0,1)]),(24,[(0,0,4),(0,1,2)]),(28,[(3,0,2)]),(25,[(1,1,4)]),(30,[(2,3,4),(1,2,4)]),(28,[(2,3,4),(1,0,4)]),(28,[(1,0,4)]),(30,[(2,2,4)]),(24,[(2,0,2),(0,1,2)]),(25,[(3,1,4)]),(24,[(0,1,2),(0,0,3)]),(22,[(0,1,4)]),(30,[(0,1,4)]),(30,[(2,1,4)]),(30,[(0,1,3)]),(23,[(2,0,2)]),(24,[(2,1,2),(0,0,4)]),(24,[(2,1,2),(3,0,4)]),(24,[(2,1,2),(0,0,2)]),(23,[(1,0,2)]),(28,[(3,0,2),(1,5,4)]),(22,[(0,1,2),(1,5,0)]),(14,[(0,1,3)]),(24,[(0,0,2),(1,5,4)]),(22,[(0,1,2),(3,5,0)]),(24,[(0,0,2),(3,5,4)]),(22,[(0,1,2),(3,5,3)]),(24,[(2,0,2),(3,5,1)]),(30,[(2,2,4),(3,5,0)]),(28,[(3,0,4),(3,5,1)]),(24,[(0,0,2)]),(22,[(0,1,4),(0,0,2)]),(24,[(0,0,3),(0,2,4)]),(24,[(3,2,4),(0,0,3)]),(22,[(0,0,2)]),(24,[(0,2,4),(3,5,1)]),(22,[(0,0,2),(3,5,1)]),(24,[(0,2,4),(3,5,0)]),(24,[(3,2,4),(3,5,1)]),(22,[(2,0,2),(3,5,1)]),(24,[(3,2,4),(3,5,0)]),(23,[(1,2,4)]),(24,[(1,2,4)]),(24,[(0,0,1)]),(28,[(3,0,1)]),(24,[(0,1,4)]),(24,[(0,1,2)]),(24,[(0,0,4)]),(24,[(2,0,3)]),(24,[(0,2,4)]),(24,[(3,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,12,21,22,24,25,28,35,39,41,42,44,51,52,53,54,55,56,57,58,60,62],[0,1,3,5,6,7,10,13,14,17,18,19,23,26,27,29,30,31,32,33,34,36,37,38,43,45,47,48,49,50,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,4096,2097152,4194304,16777216,33554432,268435456,34359738368,549755813888,2199023255552,4398046511104,17592186044416,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,8,32,64,128,1024,8192,16384,131072,262144,524288,8388608,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 425 425 8589934591 23 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,64]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[13,41,36,24,33,66,7,63,123,116,205,131,85,77,54,206],[15,32,90,3,6,216,49,162,74,5,86,112,136,10,111,120],[27,156,23,71,89,25,100,47,101,119,91,52,160,284,317,60],[93,117,98,267,121,270,95,153,16,155,55,126,35,256,64,242],[142,184,12,103,80,158,46,92,78,306,181,97,102,208,250,262],[51,179,170,207,79,30,44,115,240,38,265,177,280,125,45,65],[271,8,87,127,135,157,173,251,217,18,128,203,196,204,328,43],[324,161,194,220,113,148,180,213,269,1,146,20,137,190,279,31],[42,171,174,202,214,275,368,370,26,247,295,425,53,108,143,154],[176,212,227,243,29,94,106,228,303,345,389,427,134,147,166,168],[235,260,340,372,429,124,144,263,305,426,432,437,59,104,248,367],[430,439,37,442,58,470,508,186,241,244,339,28,434,84,471,472],[167,215,230,245,321,387,428,22,431,436,441,449,452,456,459,61],[73,99,122,133,257,386,17,21,433,435,443,445,453,454,455,460],[105,109,496,500,132,506,528,151,541,553,178,342,438,440,444,447],[448,450,451,457,458,461,96,473,474,118,514,517,519,522,536,546],[550,169,568,210,238,272,298,300,302,374,388]]
def stop_d_3 : List (List Nat) := [[w110,w30,w20,w111],[w112,w3,w23,w113],[w110,w114,w30,w1],[w115,w116,w3,w23],[w117,w116,w3,w23],[w118,w119,w120,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [14680287]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 6 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w118,w121,w30,w20,w23],[w30,w20,w111,w23,w65],[w118,w110,w30,w20,w23],[w122,w3,w20,w23,w113],[w110,w5,w20,w19,w111],[w86,w122,w3,w23,w113],[w2,w11,w102,w19,w111],[w118,w2,w11,w19,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 8 [18320615788819902559,137672810467]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w121,w2,w30,w1,w111],[w118,w124,w30,w1,w23],[w110,w2,w30,w1,w111],[w122,w3,w1,w23,w125],[w114,w30,w1,w23,w65],[w110,w126,w30,w1,w23],[w115,w122,w3,w1,w23],[w127,w3,w102,w1,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 8 [17325316913311907391,146509795]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w110,w127,w3,w1,w23],[w110,w30,w3,w1,w111],[w116,w30,w3,w23,w113],[w116,w122,w3,w23,w113],[w128,w122,w3,w23,w113],[w122,w3,w1,w23,w129],[w117,w122,w3,w1,w23],[w118,w2,w11,w130,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 4 [166018732718991]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w118,w119,w131,w5,w1],[w118,w120,w2,w132,w19],[w119,w120,w2,w3,w113],[w118,w119,w2,w11,w19],[w118,w133,w2,w11,w19],[w118,w134,w2,w19,w135],[w118,w5,w136,w132,w19],[w118,w5,w136,w137,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 7 [16958291206471153023,60315]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w118,w5,w136,w19,w135],[w119,w120,w5,w3,w113],[w30,w26,w138,w1,w135],[w139,w127,w5,w140,w19],[w141,w127,w5,w142,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 1 [235]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4)))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 37 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w118,w30,w20,w19,w23,w65],[w121,w30,w3,w20,w23,w113],[w118,w30,w20,w23,w65],[w110,w30,w3,w20,w23,w113],[w5,w20,w19,w111,w23,w65],[w118,w121,w5,w20,w19,w23],[w118,w110,w5,w20,w19,w23],[w5,w3,w143,w19,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 36 [14483821618224128758,7116477339752329442,8050448695116817094,17802613856814491376,17325190528808448005,11521047460799307789,3214843]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w5,w3,w137,w19,w23,w113],[w118,w121,w2,w30,w20,w19],[w118,w144,w5,w20,w19],[w118,w124,w5,w20,w19],[w86,w5,w3,w19,w123,w113],[w86,w5,w3,w130,w19,w113],[w118,w86,w5,w132,w19],[w118,w86,w2,w5,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 41 [1007574738690628955,10360801836537782065,11203942594936533244,11212745034400818959,3183090128748714924,10218395]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w119,w86,w5,w3,w19,w113],[w86,w133,w5,w3,w19,w113],[w86,w5,w3,w145,w23,w113],[w86,w131,w5,w3,w145,w113],[w118,w86,w2,w5,w19,w145],[w86,w5,w3,w146,w23,w113],[w121,w86,w30,w3,w23,w113],[w110,w86,w30,w3,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 4 [1475985075]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w147,w5,w3,w19,w23,w113],[w86,w148,w5,w3,w19,w113],[w86,w131,w5,w3,w146,w113],[w147,w131,w5,w3,w19,w113],[w118,w121,w86,w2,w30,w19],[w2,w11,w1,w19,w111,w65],[w118,w2,w11,w102,w19,w23],[w2,w11,w3,w19,w123,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 16 [10804293534917414747,17604300600315067791,271519257172982]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w2,w30,w1,w19,w111,w65],[w118,w121,w2,w30,w1,w23],[w124,w30,w3,w1,w23,w113],[w2,w30,w1,w111,w23,w65],[w118,w110,w2,w30,w1,w23],[w2,w122,w3,w1,w23,w113],[w2,w149,w1,w19,w111,w65],[w118,w110,w2,w149,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 19 [17406137619868941727,18320389291050137318,12686075273385053958,60144184171]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w110,w2,w5,w1,w19,w111],[w2,w150,w1,w19,w111,w65],[w2,w5,w102,w1,w19,w111],[w121,w2,w5,w1,w19,w111],[w151,w2,w5,w1,w19,w111],[w118,w5,w1,w132,w19,w23],[w118,w2,w5,w1,w19,w123],[w118,w124,w5,w1,w19,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 15 [13663878382576139839,13794465150226256585,7018745]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w30,w3,w142,w1,w23,w113],[w30,w3,w142,w23,w113],[w30,w3,w152,w1,w23,w113],[w153,w30,w3,w23,w65,w113],[w110,w154,w30,w3,w1,w113],[w154,w3,w155,w23,w65,w113],[w154,w153,w3,w23,w65,w113],[w30,w3,w140,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 22 [17602522228031272075,10035299300024918541,17547]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w110,w30,w3,w1,w23,w125],[w126,w30,w1,w23,w65],[w30,w156,w3,w1,w23,w65],[w110,w115,w30,w3,w1,w23],[w157,w30,w3,w1,w23,w65],[w110,w30,w138,w3,w1,w23],[w127,w3,w1,w23,w65],[w30,w3,w1,w111,w23,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 36 [3179681047680974479,17734038640166445670,1145030855584284432,3166841920755212065,2265186857613992159,34814]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w118,w110,w30,w3,w1,w23],[w158,w3,w1,w23,w113],[w30,w3,w159,w1,w23,w113],[w30,w3,w159,w23,w113],[w30,w122,w3,w1,w23,w113],[w122,w3,w1,w23,w113],[w30,w3,w160,w1,w23,w113],[w110,w5,w3,w1,w19,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 36 [7225381005900119951,2368687088184177734,11486429265914891768,4953936628955429887,612458712770012148]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w5,w3,w160,w1,w19,w161],[w122,w5,w3,w1,w23,w113],[w131,w5,w3,w162,w19,w113],[w118,w131,w2,w11,w102,w19],[w2,w11,w3,w130,w19,w113],[w118,w2,w5,w1,w130,w19],[w118,w131,w5,w1,w132,w19],[w119,w131,w5,w3,w1,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 13 [13096287334668433072,174865193093561]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w41,w29,w2,w1,w163,w113],[w118,w120,w2,w102,w19],[w120,w2,w3,w132,w19,w113],[w2,w11,w35,w19,w135,w113],[w118,w2,w11,w132,w19],[w118,w2,w11,w19,w135],[w119,w2,w11,w3,w19,w113],[w133,w2,w11,w3,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 50 [13166871143857567055,16972918469659573944,16049455800170313407,18354905985103814333,1095205043029634923,13740957413454696123,13781030225807343288,29618914400759]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w134,w2,w3,w19,w135,w113],[w2,w11,w164,w19,w135,w113],[w118,w144,w2,w30,w1,w19],[w118,w2,w30,w140,w19],[w118,w2,w30,w1,w19,w135],[w118,w2,w30,w1,w19,w165],[w118,w2,w30,w142,w1,w19],[w118,w2,w30,w142,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 28 [1047969881174224827,12819980884112645995,10025872528116332990,11208067915823672078,30]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w118,w2,w124,w30,w1,w19],[w118,w2,w30,w152,w1,w19],[w124,w5,w166,w1,w19,w113],[w118,w2,w5,w102,w136,w19],[w118,w5,w102,w136,w19],[w118,w2,w5,w48,w132,w19],[w118,w5,w48,w132,w19],[w118,w2,w5,w48,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 46 [11185527200557404011,63208290816474576,15177020361626288363,13381232000451066301,11175103443315850718,13312495425716870414,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w118,w119,w2,w5,w1,w19],[w118,w133,w2,w5,w1,w19],[w118,w2,w167,w1,w19,w135],[w118,w2,w5,w142,w19,w135],[w5,w3,w136,w132,w19,w113],[w5,w3,w136,w137,w19,w113],[w5,w3,w136,w19,w135,w113],[w133,w5,w3,w48,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 21 [1943780010812542875,13381936032513404907,10084600387575954163,31868]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w119,w11,w5,w3,w19,w113],[w133,w5,w3,w142,w19,w113],[w147,w133,w5,w3,w19,w113],[w133,w11,w5,w3,w19,w113],[w168,w5,w169,w102,w19,w113],[w5,w3,w169,w96,w19,w113],[w5,w3,w169,w19,w135,w113],[w134,w5,w138,w3,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 4 [196164031]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w11,w5,w164,w138,w19,w135],[w118,w134,w5,w3,w19,w135],[w134,w170,w3,w19,w135,w113],[w28,w127,w3,w102,w1,w19],[w91,w28,w127,w3,w1,w19],[w115,w5,w171,w102,w19],[w5,w171,w172,w19,w113],[w173,w126,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 9 [3683534506501386927]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w173,w5,w3,w174,w1,w19],[w126,w175,w5,w3,w1,w19],[w175,w5,w3,w174,w1,w19],[w175,w127,w5,w3,w1,w19],[w5,w176,w3,w1,w172,w19],[w177,w5,w176,w3,w1,w19],[w5,w3,w140,w172,w19,w125],[w126,w5,w3,w1,w172,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 2 [1037599]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w5,w3,w174,w1,w172,w19],[w178,w5,w3,w174,w1,w19],[w5,w3,w174,w1,w19,w135],[w5,w3,w174,w152,w1,w19],[w30,w138,w3,w1,w31,w135],[w127,w5,w3,w140,w1,w19],[w127,w5,w3,w140,w19],[w127,w5,w3,w1,w172,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 14 [12745151570485835039,10028472873098727656]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w127,w177,w5,w3,w1,w19],[w179,w127,w5,w3,w102,w19],[w127,w5,w3,w1,w19,w135],[w127,w5,w3,w1,w19,w165],[w127,w5,w3,w142,w1,w19],[w127,w5,w3,w142,w19],[w127,w5,w3,w152,w1,w19],[w180,w5,w3,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 14 [7133666456722443052,12389939901894692491,92]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w181,w167,w3,w19,w135,w113],[w182,w5,w3,w19,w135,w113],[w42,w183,w149,w35,w19,w113],[w149,w35,w184,w1,w19,w113],[w168,w185,w5,w3,w135,w113],[w185,w5,w138,w3,w19,w135],[w5,w164,w138,w48,w19,w135],[w186,w5,w3,w1,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 2 [97005791]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w5,w26,w138,w1,w19,w135],[w187,w5,w164,w138,w19,w135],[w188,w5,w164,w138,w1,w19],[w118,w185,w5,w3,w19,w135],[w118,w167,w5,w3,w142,w19],[w185,w167,w3,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 37) (nx := stop_x_4) (decHints stop_P 7 [7132799916917371807]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)))) ++ (((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14))) ++ ((stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17)) ++ (stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14))) (LevelN_append (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17)) (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 166 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w30,w3,w20,w19,w23,w65,w113],[w30,w3,w20,w23,w65,w113],[w118,w5,w20,w19,w23,w65],[w5,w3,w20,w19,w23,w189,w113],[w121,w5,w3,w20,w19,w23,w113],[w5,w3,w20,w19,w23,w190,w113],[w110,w5,w3,w20,w19,w23,w113],[w118,w2,w30,w20,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 113 [6558913962647826655,10596395655220280943,17358174338725912155,13327758460468563981,1123354433859481871,16081235998891847923,1121411631709882624,16354368013740191971,10336040244941616511,15994250607858668989,1040187330963713916,3449013168766277621,1005480828003672820,6773659825190743876,3198696982346423695,17494446883148972046,14296897752146145029,439130220184258]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w121,w2,w30,w3,w20,w19,w113],[w118,w5,w20,w19,w83],[w118,w121,w2,w5,w20,w19],[w124,w5,w3,w20,w19,w113],[w86,w5,w3,w102,w19,w23,w113],[w91,w86,w5,w3,w19,w23,w113],[w86,w131,w5,w3,w102,w19,w113],[w91,w86,w131,w5,w3,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 102 [14043939969065042143,15452121310160353223,3198337554366054637,11492159269874134486,14832340924528187333,16860869043084656087,13835594404614095846,1796943226085576151,7308706393460948406,573575964560058613,6630903782572948163,3584604388569399519,987]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w118,w86,w2,w5,w102,w19],[w86,w5,w3,w132,w19,w113],[w86,w2,w5,w3,w19,w135,w113],[w86,w2,w5,w3,w19,w145,w113],[w191,w86,w5,w3,w19,w23,w113],[w191,w86,w131,w5,w3,w19,w113],[w118,w191,w86,w2,w5,w19],[w192,w86,w5,w3,w19,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 109 [11219607937900822751,12471327374655711,17992665260766501804,12915158098888071979,6682140477241375549,7492514148278882125,17329635019424591999,13833355683752492935,576354146794276851,18070074820386305235,12415716309423652616,12398017989846014875,11212692705031943807,11181483203054443499,17711900162814554591,9421837]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w86,w30,w3,w19,w23,w65,w113],[w86,w30,w3,w23,w65,w113],[w86,w149,w3,w19,w23,w65,w113],[w41,w86,w5,w19,w23,w65,w113],[w86,w5,w3,w19,w23,w189,w113],[w121,w86,w5,w3,w19,w23,w113],[w86,w5,w3,w19,w23,w190,w113],[w110,w86,w5,w3,w19,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 61 [5473484468439822559,6598633227994583311,6562009707311075102,1222091991011095999,6909381582320367024,6886273969187508473,17541794736148541689,13092139029543342155,3405862560614138613,5827470815985103092,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w192,w86,w131,w5,w3,w19,w113],[w86,w131,w5,w3,w19,w193,w113],[w86,w131,w194,w5,w3,w19,w113],[w86,w131,w5,w3,w19,w189,w113],[w121,w86,w131,w5,w3,w19,w113],[w118,w86,w2,w30,w19,w65],[w121,w86,w2,w30,w3,w19,w113],[w121,w41,w86,w2,w5,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 36 [11488949942278371007,14019472771406638929,1957989325975634146,12637930422720914112,16087686554116461041,336]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w118,w121,w86,w2,w5,w19],[w86,w124,w5,w3,w19,w113],[w118,w131,w5,w1,w19,w23,w65],[w195,w5,w3,w1,w19,w23,w113],[w5,w3,w1,w163,w23,w113],[w196,w30,w3,w1,w23,w113],[w118,w2,w11,w1,w19,w23,w65],[w2,w11,w3,w102,w19,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 86 [1147269355188892646,8138908440912592903,14352791673130583653,17600896257898122741,17849933896278602818,6578650043431732290,1220774553234136060,4967648452685987068,982338628069555888,3022952240338912496,33275867]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w118,w2,w30,w1,w19,w23,w65],[w121,w2,w30,w3,w1,w23,w113],[w30,w3,w1,w23,w83,w113],[w118,w2,w30,w1,w23,w65],[w110,w2,w30,w3,w1,w23,w113],[w118,w2,w149,w1,w19,w23,w65],[w110,w2,w149,w3,w1,w19,w113],[w2,w5,w1,w19,w111,w23,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 79 [13790855634951389021,5475936533158388473,17600319939636738495,5480674966588326413,11461147450656857924,14033338674396154614,7129729026792538658,13815071965586258623,2526515121600048117,17777590994534644780,17973599060314021901,18316065888383655754,7453]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w2,w5,w1,w19,w111,w65],[w118,w2,w5,w102,w1,w19,w23],[w118,w121,w2,w5,w1,w19,w23],[w118,w110,w2,w5,w1,w19,w23],[w5,w3,w1,w132,w19,w23,w113],[w2,w5,w3,w1,w19,w123,w113],[w124,w5,w3,w1,w19,w23,w113],[w41,w30,w1,w23,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 83 [18311401828374285815,2161199149821599627,16353926906405334845,18050213030477025759,13381196813776957232,8997146371909729289,17424954087159100799,2160249909969567560,12950804080901805581,17874701136707002189,18110015954052349703,6554225051266424699,16471900116217938162,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w30,w3,w1,w23,w189,w113],[w121,w30,w3,w1,w23,w113],[w154,w30,w3,w1,w23,w65,w113],[w154,w3,w1,w23,w65,w113],[w30,w3,w1,w23,w197,w113],[w198,w30,w3,w1,w23,w113],[w30,w3,w1,w23,w65,w125],[w115,w30,w3,w1,w23,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 140 [5530176406054650434,17600667560090815935,3125254334557699357,1151880068978263074,3521733604868940273,17775669375000520185,2521204346677356045,4768836768936390596,1017237702978052674,13904230265029136196,18229482961363991588,3323623480103407090,7706188786834296098,2157805803617254943,2653220780660297518,13093320986896969951,5119477]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w30,w138,w3,w1,w23,w65],[w118,w30,w3,w1,w23,w65],[w30,w3,w199,w1,w23,w65,w113],[w30,w3,w102,w1,w23,w113],[w91,w30,w3,w1,w23,w113],[w30,w3,w1,w23,w190,w113],[w110,w30,w3,w1,w23,w113],[w30,w3,w1,w161,w23,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 132 [2157522387252438562,2368693244010762078,2873823426427887096,7073151564456845810,5329059247314182694,16127324974023712991,13030285658432257988,16449948080234547384,5022727188826419137,6576462670860671835,13904219238834324916,17879536270333755636,2159164645287706141,5756127283230400478,2170159825989946383,16275848653271523807,18177771579552494665,4963517628655726863,17660]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w200,w30,w3,w1,w23,w65],[w201,w5,w1,w19,w65,w113],[w157,w5,w3,w1,w19,w23,w65],[w121,w5,w138,w3,w1,w19,w23],[w110,w5,w138,w3,w1,w19,w23],[w5,w3,w1,w19,w111,w23,w65],[w118,w121,w5,w3,w1,w19,w23],[w118,w110,w5,w3,w1,w19,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 65 [2238560181354226143,4970923843578217550,883905928175412476,8133469005021569503,4606315964180054514,1006169648487449086,12686069374375818791,15887003865290306759,16131018618273775656,111606241]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w5,w3,w199,w1,w19,w161,w65],[w200,w5,w3,w199,w1,w19,w65],[w5,w3,w152,w1,w19,w23,w113],[w5,w3,w160,w1,w19,w23,w113],[w110,w30,w5,w3,w1,w23,w113],[w110,w5,w3,w1,w19,w161],[w202,w5,w3,w152,w1,w19,w113],[w118,w131,w2,w194,w5,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 51 [13627312546566361028,17883565490513388272,18121460649621053426,5976804042127307644,6071683662132565060,1096563168500613343,40033328]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w131,w195,w5,w3,w1,w19,w113],[w131,w5,w3,w1,w19,w163,w113],[w131,w5,w3,w1,w163,w113],[w118,w131,w2,w11,w1,w19,w65],[w131,w2,w11,w3,w102,w19,w113],[w118,w131,w2,w30,w1,w65],[w118,w131,w2,w5,w102,w1,w19],[w118,w121,w131,w2,w5,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 55 [18320462225264825212,8966946890505214947,15807386135273605295,13970860904039182545,14033816646639074338,16071580940641475330,2791121533555898353]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w2,w5,w3,w1,w130,w19,w113],[w131,w5,w3,w1,w132,w19,w113],[w41,w2,w5,w1,w19,w163,w113],[w2,w5,w3,w162,w19,w113],[w118,w196,w2,w30,w1,w19],[w118,w120,w2,w1,w19,w65],[w120,w2,w3,w102,w19,w113],[w2,w11,w35,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 140 [17722191371321678833,18280427388925603613,4792075576630279965,15939863888526963167,17603338610893643067,13398594914424405789,5718229278021892956,9071077990317406704,9042432194563091470,12818025951750663980,11669559951242981054,12992636597837114306,18356305854181634302,9941337870359587754,13481227395426978288,16985501409476342239,13619082879155786992,4586347082616037212,18041290299984029172,4898649022565122115]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w118,w2,w11,w102,w19],[w2,w11,w3,w132,w19,w113],[w2,w11,w3,w19,w135,w113],[w118,w198,w2,w30,w1,w19],[w126,w2,w30,w1,w19,w65],[w2,w127,w3,w1,w19,w65],[w2,w30,w127,w1,w19,w65],[w118,w2,w30,w1,w19,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 199 [10588202113328870735,13384339371241499547,2257693330579766974,16135160514299738544,4247139337729129969,13384344818226343693,13384401086624541438,12741736393760169662,2157474625951219131,17428844735547203519,13601922900891216381,12933141814637501,10020011969298494255,13816968580492877627,2079272084964438507,2462480706342928930,18143822788243407404,1021229686111478288,7116298929262435826,17388153803991335462,1221082300035436304,2455853019001790990,13961770362843873836,14591908130543382050,9042416802532339938,3311886382618045419,48]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w118,w2,w30,w1,w19,w197],[w118,w63,w2,w30,w1,w19,w65],[w118,w2,w30,w102,w1,w19],[w118,w91,w2,w30,w1,w19],[w118,w2,w30,w1,w19,w189],[w118,w121,w2,w30,w1,w19],[w2,w30,w3,w1,w19,w135,w113],[w2,w124,w30,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 127 [2369670119340867807,17494182322909621292,4968071558850600802,8581879333007229,11208189666191506732,15046399348811992043,9029203540663908535,3209941059442499453,7719780543765584654,16944282750042399474,16096693891102863906,2457977099594692610,16080058321605697986,1796938987969437056,4953041408284684719,17778153934698860347,38702902073]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w2,w30,w3,w152,w1,w19,w113],[w2,w5,w35,w1,w19,w135,w113],[w2,w5,w35,w152,w1,w19,w113],[w41,w2,w124,w5,w1,w19,w113],[w124,w5,w138,w3,w1,w19],[w118,w124,w5,w3,w1,w19],[w118,w2,w5,w1,w136,w19,w65],[w118,w5,w1,w136,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 71 [9170119644592020976,16078681210371479547,2288384506975025922,15891088064507766380,18353029840309306982,14829230830022355824,1058605308023737847,11235127565889774112,16965339869998145515,964367]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w118,w2,w5,w48,w102,w19],[w118,w2,w203,w5,w1,w19,w65],[w118,w2,w204,w1,w19,w65],[w118,w2,w5,w1,w132,w19],[w118,w5,w1,w132,w19],[w118,w2,w5,w1,w19,w135],[w118,w2,w124,w5,w1,w19],[w118,w2,w5,w152,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 218 [17992266534310854555,16112683395380764437,16112718579915930882,13310874402350022402,13472993316072964329,14393517358669601691,1147164462464564925,8138542994273545911,15937871817455140331,13458943300202175453,18071396834099292153,12744608464551903005,16131220605959795406,9012034853450415618,8985235177380748187,15789510007254097819,16983630251873382903,11215087570744482715,11212751383413365725,3312881095656447868,2218292881819139312,18216147808123288335,12750274244981735312,17352347034705846251,13524199390311538608,17995755271382339833,14296250940199121040,11199157361945929975,3416264950995672219,11203830036284801784,43799238697609648,635035]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w2,w5,w3,w102,w136,w19,w113],[w5,w3,w102,w136,w19,w113],[w2,w5,w3,w48,w132,w19,w113],[w5,w3,w48,w132,w19,w113],[w2,w5,w3,w48,w19,w135,w113],[w119,w2,w5,w3,w1,w19,w113],[w119,w5,w3,w1,w19,w113],[w205,w5,w3,w1,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 89 [13847988534106054492,13309174853700181213,3310303088271749944,17560588099184966608,13047736446947651885,15047579541203532595,13763808696526943165,17603935097973497299,12632864908376240429,2158623865712663307,3765872602677108623,62910727058297332,6417055046642437620,12778197998404]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w133,w2,w5,w3,w1,w19,w113],[w133,w5,w3,w1,w19,w135,w113],[w133,w5,w3,w1,w19,w113],[w2,w167,w3,w1,w19,w135,w113],[w2,w5,w164,w1,w19,w135,w113],[w206,w207,w5,w3,w19,w65,w113],[w5,w208,w138,w1,w19,w209,w65],[w120,w5,w138,w3,w102,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 50 [3312537615113367839,18019711191593705216,7569973983724923149,17766946550769498035,16098413668275782413,16085528082118407824,17294027077179519762,13527602621866609610,655927603416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w118,w120,w5,w3,w102,w19],[w120,w5,w3,w19,w210,w113],[w120,w5,w3,w19,w135,w113],[w168,w5,w169,w1,w19,w65,w113],[w5,w35,w3,w169,w102,w19,w113],[w5,w3,w169,w102,w19,w113],[w168,w11,w5,w35,w102,w19,w113],[w11,w5,w35,w3,w96,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 81 [16180119516107814223,13522897587269437617,1004734517972274107,5832596422044798089,16365171817850309515,17525961037694154930,14835189172909268954,6892181654046749791,17135558572721812282,16130471908391182080,15669714450]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w11,w5,w3,w96,w19,w113],[w11,w5,w35,w3,w19,w135,w113],[w211,w5,w3,w102,w19,w113],[w168,w11,w5,w3,w19,w135,w113],[w11,w5,w138,w3,w19,w135],[w118,w11,w5,w3,w19,w135],[w134,w5,w3,w19,w135,w113],[w11,w5,w164,w3,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 99 [13527425618778377233,1359862493889296991,14322346983018721599,14715712755527824182,10059296175240182124,13527461925784530425,12752236675298460463,14632064566403510520,16121673856603175052,14722546148786814705,17358296900934165452,157058345642963501,1309984263457944783]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w30,w212,w3,w102,w1,w19,w113],[w91,w30,w212,w3,w1,w19,w113],[w28,w30,w138,w3,w102,w1,w19],[w28,w127,w3,w1,w19,w65],[w118,w28,w30,w3,w102,w1,w19],[w118,w91,w28,w30,w3,w1,w19],[w213,w5,w1,w19,w65,w113],[w126,w5,w64,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 30 [5921657515671667232,2451403913415548706,7071492746764153313,571797839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w24,w175,w5,w3,w1,w19,w113],[w24,w5,w3,w1,w172,w19,w113],[w24,w5,w3,w1,w19,w135,w113],[w24,w5,w3,w152,w1,w19,w113],[w185,w30,w3,w102,w19,w113],[w115,w5,w171,w1,w19,w65],[w30,w5,w171,w102,w19,w113],[w115,w214,w5,w3,w102,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 92 [1857241290590097631,9437488303582731147,1568872344464867119,18361986150263470257,2095171084255158620,17372008579784450783,13100753672598011795,17372838653349710008,17405158335081216269,2296784207486693712,8078986014]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w214,w5,w3,w172,w19,w113],[w25,w5,w176,w3,w1,w19,w65],[w25,w126,w5,w3,w1,w19,w65],[w25,w5,w3,w174,w1,w19,w65],[w25,w127,w5,w3,w1,w19,w65],[w115,w175,w5,w3,w1,w19],[w175,w30,w5,w138,w3,w1,w19],[w118,w175,w30,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 43 [17370790779516178673,14065278961950874125,16929822476444062201,3314527139142419743,3312823096840395938,3312823097053208498,48961695825090]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w198,w126,w5,w3,w1,w19],[w198,w5,w3,w174,w1,w19],[w198,w127,w5,w3,w1,w19],[w30,w5,w176,w3,w102,w1,w19],[w91,w30,w5,w176,w3,w1,w19],[w5,w3,w1,w172,w19,w125],[w126,w30,w5,w3,w102,w1,w19],[w115,w5,w3,w102,w1,w172,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 68 [2190669862760096479,13574380006775107426,2459464996470579100,12413890715597939388,16297956098798592735,1000631584972469535,2512755485940091665,9051128153432485119,13268412656936206671,533907640]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w115,w5,w3,w1,w172,w19],[w215,w5,w3,w102,w19,w113],[w181,w30,w3,w102,w19,w113],[w13,w5,w3,w172,w19,w113],[w168,w5,w3,w1,w172,w19,w113],[w168,w30,w5,w3,w1,w135,w113],[w30,w5,w3,w174,w102,w1,w19],[w63,w5,w3,w174,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 69 [1228748160133625407,12879367917084602763,10055149681414053138,10016107121966134033,944943582561459229,13308649069838540049,16140175692286202680,17452257296454971698,81]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w5,w3,w174,w102,w1,w19],[w121,w5,w3,w174,w1,w19],[w30,w5,w138,w3,w1,w172,w19],[w5,w138,w3,w1,w172,w19],[w30,w5,w138,w3,w1,w19,w135],[w30,w5,w138,w3,w152,w1,w19],[w127,w5,w3,w1,w19,w197],[w30,w127,w5,w3,w102,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 84 [2269141367135859823,5905660876056121845,16108121475431740127,11322653229364146738,13369933180144115613,18203795318611431640,10059293404078771043,14463647698388977934,9436223054944611829,2506800896191664272,8030813084100799986,9003859898292909811,3046466358172]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w91,w30,w127,w5,w3,w1,w19],[w179,w127,w5,w3,w1,w19,w65],[w216,w127,w5,w3,w1,w19,w65],[w63,w127,w5,w3,w1,w19,w65],[w127,w5,w3,w102,w1,w19],[w91,w127,w5,w3,w1,w19],[w127,w5,w3,w1,w19,w189],[w121,w127,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 82 [5921658599477162719,3311167031269425375,3665927566733057187,139645763236861178,17591868293966138637,17388288809457458260,16112925689981481773,13929401641866820658,16125153843945084146,2460706072836306210,16084321514134056095,16112925242828455474,2070561184992055090,50502287906]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w118,w30,w5,w3,w1,w172,w19],[w118,w5,w3,w1,w172,w19],[w118,w30,w5,w3,w1,w19,w135],[w118,w30,w5,w3,w152,w1,w19],[w5,w3,w48,w172,w19,w113],[w30,w5,w3,w140,w172,w19,w113],[w5,w217,w1,w19,w65,w113],[w149,w212,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 70 [11280158657405896655,15049639832568055631,9288877145294682288,934981500698570224,580735598448917263,1781368864541584632,1239353018316423409,6565759825508183539,71580672]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w5,w212,w3,w1,w19,w135,w113],[w5,w212,w3,w152,w1,w19,w113],[w28,w5,w138,w3,w218,w102,w19],[w118,w28,w5,w3,w218,w102,w19],[w219,w5,w3,w102,w19,w113],[w28,w13,w5,w3,w19,w135,w113],[w28,w5,w3,w1,w96,w19,w113],[w28,w5,w35,w3,w1,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 27 [12876296066329277403,17352607652051205298,14829532303059831632,203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w28,w5,w138,w3,w48,w102,w19],[w28,w5,w138,w3,w1,w19,w135],[w28,w5,w138,w3,w152,w1,w19],[w118,w28,w5,w3,w48,w102,w19],[w118,w28,w5,w3,w1,w19,w135],[w118,w28,w5,w3,w152,w1,w19],[w181,w5,w3,w19,w135,w113],[w220,w5,w3,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 50 [17681020190176813279,3675773547276340564,17709772503147207628,3312600646960525060,12682439177506148116,1084542124601588924,873236320469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w5,w3,w221,w19,w222,w113],[w5,w3,w221,w19,w135,w113],[w5,w3,w223,w19,w135,w113],[w13,w167,w5,w3,w19,w135,w113],[w224,w42,w5,w3,w102,w19,w113],[w91,w224,w42,w5,w3,w19,w113],[w224,w225,w42,w5,w3,w19,w113],[w226,w224,w42,w5,w3,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 38 [16414719165741158641,2075522557835284243,4818574721738329292,4818656102642990274,284853825449456]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w224,w5,w227,w3,w1,w19,w113],[w224,w5,w3,w1,w96,w19,w113],[w224,w5,w3,w1,w19,w135,w113],[w224,w5,w3,w152,w1,w19,w113],[w228,w5,w35,w102,w1,w19,w113],[w91,w228,w5,w35,w1,w19,w113],[w42,w5,w3,w96,w19,w113],[w42,w149,w35,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 35 [4382315618391241165,12759185634037460273,18104386920623848379,8086631469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w42,w229,w5,w19,w65,w113],[w95,w149,w35,w1,w19,w113],[w229,w95,w5,w1,w19,w113],[w183,w149,w5,w35,w1,w19,w113],[w149,w35,w230,w1,w19,w65,w113],[w231,w149,w35,w1,w19,w65,w113],[w183,w149,w35,w1,w19,w113],[w121,w149,w35,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 48 [9009862076396001,1224916096021241346,4912854033293033231,3312029048954928124,482566069738498868,2107056]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w121,w229,w5,w1,w19,w113],[w5,w3,w48,w96,w19,w113],[w5,w35,w3,w48,w135,w113],[w5,w3,w58,w1,w96,w19,w113],[w5,w3,w1,w96,w19,w31,w113],[w29,w183,w149,w3,w1,w19,w113],[w149,w3,w232,w19,w65,w113],[w149,w3,w1,w19,w163,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 77 [13527437538424351488,5833059887417707713,2142799826198262203,1004509129023998896,14748269509841103995,15345123388011758029,5570737493631104091,2368645218055445278,136439829447708151]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w149,w233,w3,w1,w19,w113],[w228,w5,w3,w1,w19,w135,w113],[w228,w5,w3,w152,w1,w19,w113],[w168,w234,w5,w3,w102,w19,w113],[w168,w185,w5,w3,w102,w19,w113],[w168,w5,w3,w48,w135,w113],[w185,w5,w138,w3,w102,w19],[w5,w138,w3,w48,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 83 [17992126029114338116,2277429402631388116,18000240160184858293,13097224743020366642,14128166062460878856,4930540353984316214,11024826579162282939,10827462248677280512,14744573589510696441,628739730656967609,2416685279]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w5,w138,w3,w1,w19,w31,w135],[w29,w5,w138,w3,w1,w19,w135],[w167,w5,w138,w3,w1,w19,w135],[w235,w5,w138,w3,w1,w19,w135],[w5,w164,w138,w1,w19,w135],[w118,w185,w5,w3,w102,w19],[w118,w5,w3,w48,w19,w135],[w118,w167,w5,w3,w1,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 92 [3312471052331070175,5735949150327524500,17988217698266092999,16109640999182821645,17946579311863123104,13525486143954461741,11592190197247722207,13527609383249972732,700461233888407769,11208223187672760475,9389898843375722376,14739380268067175343,1130648735022037896,955571473273632896]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w185,w5,w3,w19,w135,w113],[w167,w5,w3,w48,w19,w135,w113],[w5,w164,w3,w48,w19,w135,w113],[w236,w5,w3,w1,w19,w135,w113],[w237,w167,w5,w3,w19,w135,w113],[w238,w5,w3,w1,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 40 [1247776037120298035,6065773719270081247,18281012230104695519,14713608256163406893,11474529395900952052,6618943197836017083]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))))) ++ ((((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))) ++ ((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28)))) ++ (((stop_d_6_29 ++ stop_d_6_30) ++ (stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33))) ++ ((stop_d_6_34 ++ stop_d_6_35) ++ (stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))) (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_29 stop_l_6_30) (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33))) (LevelN_append (LevelN_append stop_l_6_34 stop_l_6_35) (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 310 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w5,w3,w20,w19,w23,w65,w113],[w131,w5,w3,w20,w19,w65,w113],[w2,w30,w3,w20,w19,w65,w113],[w118,w2,w5,w20,w19,w65],[w121,w2,w5,w3,w20,w19,w113],[w86,w5,w3,w1,w19,w23,w65,w113],[w86,w131,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 281 [17320662957684650767,11458018377165921254,8444519184650334476,8030449264354066815,17514265008992563440,9186311446882899248,17822955379604123093,17318100747010129865,1237130056388641225,17427659599218808769,5711959700926452169,17401633741004426772,6622244594443377431,17401782019632958494,1004840143999097623,7411224835806687076,7039133323190761063,8192048256605734759,15554725540168431131,7630025739606269,13897935581774791094,8935616767785265091,16010258724999905307,9000714178342287309,5768510445945106139,8533693858775984,17662560389191106640,1436963854578144489,2013248684356137037,1500458452021360399,7490454794230215295,703]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w118,w86,w2,w5,w1,w19,w65],[w86,w2,w5,w3,w102,w19,w113],[w191,w86,w2,w5,w3,w19,w113],[w86,w5,w3,w19,w23,w65,w113],[w86,w131,w5,w3,w19,w65,w113],[w86,w2,w30,w3,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 276 [13126993216857189564,6968717679253318497,11815133917238972086,123286576080657372,13122189617175397915,16941393036384063166,18354911486287780635,756527200725986,6629383512443063099,3691609774655980380,4674644500822392748,5574330836812303867,12974292096277397727,17906219889303617423,15784305508004608827,12419903833752025915,6637933026610954415,16986100391414119355,17416267814516030145,17705549034551623434,17336028112120146957,17821200397948215189,12634135282952040593,18083939574594480881,4581840149811951375,15334811377450587639,10806773272036449780,1124760079699631899,10805599204996545271,17631442274667419999,13093322771898586539,6598328840709322161,410125732844138655,1221009557255484848,17478207312816569615,17325350448157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w41,w86,w2,w5,w19,w65,w113],[w118,w86,w2,w5,w19,w65],[w121,w86,w2,w5,w3,w19,w113],[w86,w5,w138,w3,w19,w65],[w118,w86,w5,w3,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 237 [16264003894032402203,12682166881508890096,15056350602840488881,6976603090396365023,7383202328891799084,1016664968774772583,16946178076048813035,16997428038679391020,13147994573921956278,1006040420974537854,3418512176706939701,3725516831728562430,4484234698626561339,6147417545825585439,702806863334298287,2158803180333424464,5661026732511483405,17771474610243037440,2204344240977122976,16355262472366612598,7599391607701277081,16719622996823541607,16096798413499139945,9259541985321575248,143188728]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w239,w5,w3,w102,w1,w19,w113],[w121,w239,w5,w3,w1,w19,w113],[w131,w5,w3,w1,w19,w23,w65,w113],[w196,w5,w3,w1,w19,w23,w113],[w2,w11,w3,w1,w19,w23,w65,w113],[w2,w30,w3,w1,w19,w23,w65,w113],[w2,w30,w3,w1,w23,w65,w113],[w2,w149,w3,w1,w19,w23,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 233 [1117158220401566193,3679690146333569304,987132541893333473,4552594138445155089,1594011501739523858,1644116440376209714,18038084630658223773,15122948961693933331,16073900671815871315,17374708270648915153,2268683643425618705,14247841092977424305,16099131777141948607,13257576707019227600,16536153244468800342,2259056452047429569,256435304293926330,1007609890861256507,18429895297632433213,17707238025528938341,6568868465866660827,8020166961054617380,6582893127396603326,6604517539332300276,3521549217916370463,2238567255953761721,6579140159359357182,18316384948586667867,18040290093930364720,2159122879969562384,4042330109]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w41,w2,w5,w1,w19,w23,w65,w113],[w118,w2,w5,w1,w19,w23,w65],[w2,w5,w3,w102,w1,w19,w23,w113],[w121,w2,w5,w3,w1,w19,w23,w113],[w110,w2,w5,w3,w1,w19,w23,w113],[w30,w3,w1,w19,w23,w65,w113],[w30,w3,w1,w23,w65,w113],[w149,w3,w1,w19,w23,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 281 [14142624027130077093,8610731370905391359,1017241479658585150,17514351752146706911,17815428645333962502,13775501855024430365,2157425016278162940,16959828301738413037,3415666900206554800,17360758841926360574,2260277023630708253,15316490315825623281,16275740612522729220,142637701532622322,10880048121312174559,771710986692678319,3422205740106113503,17473778718056849908,6173606056583748893,2503172315116598927,11864981568317972290,17591696004791672362,4774569998639341085,18150033495703085614,12888772118143164261,3450284951078837749,1221123268660621583,3443250263757891647,16132441555678072612,18430088963392742129,5553219566179402890,16088105943317143071,18311434813578475505,4550241994290798365,2253007214828724808,18023128683598331722,1093885491269160865,3405937338241467457,356059726368079175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w5,w35,w1,w19,w23,w65,w113],[w41,w5,w1,w19,w23,w65,w113],[w5,w138,w3,w1,w19,w23,w65],[w118,w5,w3,w1,w19,w23,w65],[w5,w3,w48,w1,w19,w23,w65,w113],[w5,w3,w199,w1,w19,w23,w65,w113],[w5,w3,w102,w1,w19,w23,w113],[w121,w5,w3,w1,w19,w23,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 295 [1029952172553552459,4995895286966469812,16479986119060245310,1089875517682868001,2157964136536550979,17009744644376497951,14501323003661000562,8565017442074465264,11669086182744826358,18023237079513630985,16077271141716195767,8414778505467230105,2269480922449311564,17304693642932414970,7138101998314569889,11669033367791869799,18023237079513630728,206900448655376157,12762941806689134720,16079257216591330354,1437422134913987569,1165855545211699487,18430087636720680895,6630917342806998154,1129555424945250300,1022581393539976147,4692604653782954271,18429045763619665935,3112254193851679536,14401157001349344316,206934762724116447,18140780463466156531,2157987281367015291,5956866684234719150,17585061946560525396,5768882489740353463,7898642261940294686]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w110,w5,w3,w1,w19,w23,w113],[w5,w3,w1,w19,w161,w23,w65],[w200,w5,w3,w1,w19,w23,w65],[w202,w30,w3,w1,w19,w65,w113],[w202,w41,w5,w1,w19,w65,w113],[w202,w5,w3,w48,w1,w19,w65,w113],[w202,w5,w3,w102,w1,w19,w113],[w202,w121,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 264 [16087173704453382431,2238851672951616977,5129393813352353009,6076574822160418607,17428726664352632308,4748337961068670461,12635349945015086581,4971217336862367558,17674171641204395551,14096512317091869817,4970923699264939343,8594968168567689172,5328285360793075908,1102190849597694452,5674461046159197254,15196548317387706303,2638121213147083847,14403149891780231744,6044994717483278927,3527519433198029637,6894163289990820651,13900377483364399815,3723366570785224634,15050985801868451756,4675803767627567040,8885865627537701918,3697701650498396795,6072098721320735221,28786461078985972]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w131,w2,w194,w5,w3,w1,w19,w113],[w131,w196,w5,w3,w1,w19,w113],[w131,w2,w11,w3,w1,w19,w65,w113],[w131,w2,w30,w3,w1,w65,w113],[w118,w131,w2,w5,w1,w19,w65],[w131,w2,w5,w3,w102,w1,w19,w113],[w121,w131,w2,w5,w3,w1,w19,w113],[w131,w194,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 198 [17455786082760257823,13259405797575225639,8897749404339872759,13045552691469672299,15552430586256905910,3238791339255693143,6176038723209855711,13190826707495769973,207095411562732317,2891097838727420717,15997594532709539419,4403945286775063988,1058545867901632551,16073026987509575344,2159044062034249730,3204306749166679613,3454311432351395314,2093593361824867070,3310211538189414492,207073320503508769,2590748394254943453,12389695846807106175,1491249389080891985,15064883559642767691,22836999504139543]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w131,w5,w138,w3,w1,w19,w65],[w118,w131,w5,w3,w1,w19,w65],[w131,w5,w3,w102,w1,w19,w113],[w121,w131,w5,w3,w1,w19,w113],[w195,w2,w5,w3,w1,w19,w113],[w2,w5,w3,w1,w19,w163,w113],[w196,w2,w30,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 296 [17009015243433496256,17014363437708995584,4968004921844734240,13846078618289840747,37671604875693003,2483878327732045416,13844746148358809471,2878217688551523781,12766353745670903823,16203948263035974322,7714179015406571797,7714951970351137761,1097383019178339073,1646586655434539248,15842392681585186847,18137034659388699571,13244444173271850104,206984494655583027,13500812078021723577,1004389972852825275,17595531791981001598,16130560102925348728,4824532998034405600,17496276693891751412,4827775383488147501,17999133092475154975,17704692132447476546,3543756966043819533,3450870226021102639,12948995579114676980,18176347070778949045,12733277844023237571,18162555150348433077,7740380512885521023,13092475249469635419,15064396790496170229,5320183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w41,w196,w2,w5,w1,w19,w113],[w118,w196,w2,w5,w1,w19],[w120,w2,w3,w1,w19,w65,w113],[w2,w11,w35,w1,w19,w65,w113],[w118,w2,w11,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 242 [11172857516606944623,15915966811281361771,1360011671979339959,8646062974478018803,16000723293779655951,7383202328992169852,14368574871758599783,14573504205616038125,8999030156024803559,14374470422754490943,8970303954352504503,16096646070141111990,2495548135759067872,4261447286614302752,3324705249633301067,17429970950957169071,12249988564527051053,4896608026585480987,305993133035092175,4895889715707743472,18306556612891102990,13543974583122641983,2227941570982623535,1004799493744159488,859039075710762045,17496131265958424576,8142147263181827128,16082049766324403435,1949697787288864274,10461297604531645419,13191020755343554496,964558]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w2,w11,w3,w102,w19,w113],[w30,w149,w3,w1,w19,w65,w113],[w2,w30,w64,w1,w19,w65,w113],[w24,w2,w30,w1,w19,w65,w113],[w198,w2,w30,w3,w1,w19,w113],[w2,w30,w3,w1,w19,w65,w125],[w115,w2,w30,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 256 [12682893200080976699,4296766044371663835,3310379436984752910,18140232126198386128,15797284989180066706,13191851648187317051,12699301783601525219,16069389840496376587,13671541843804490002,2286689231910581171,9570304560923120,8282725224040770895,16128004959839069999,2717273836115835567,13313285912412326942,2461962537925289397,11685330479217200924,1034462017238082090,2717029444121638322,2719117734305854898,6605561442914687915,12948891140859228686,2719069024486828730,2157802956035075855,3325014294543409918,2717035409009682767,6618868756970116338,12619338712182042578,15267850547335901735,140724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w2,w30,w35,w1,w19,w65,w113],[w41,w2,w30,w1,w19,w65,w113],[w2,w30,w138,w3,w1,w19,w65],[w118,w2,w30,w3,w1,w19,w65],[w118,w2,w30,w1,w19,w65],[w63,w2,w30,w3,w1,w19,w65,w113],[w2,w30,w3,w102,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 289 [17978267056841208331,3031195911576424208,17978125388454556320,14042963200655368841,15057996598323877105,1119692239780392207,2315564859953155117,2382141388709871648,4548933664077115871,14900372809885872377,10127507947162759726,10732691520565628706,1085641023864046082,2382141360056688417,2936952163875684866,10127511646022853260,17964615671817903138,10732804628259463060,2434564112409988124,2504197941210414364,13969933553077109440,3310757935553756974,9019586550143352288,3364965782095467231,9016526271805545821,16104068316375290591,2869957205375370018,5718718109547623983,14932599752351121188,4561510617306926084,5619519266175113420,12950307708569714828,5570140260023908531,15620692189443492747,8227505650393034231,146324543]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w121,w2,w30,w3,w1,w19,w113],[w63,w2,w5,w35,w1,w19,w65,w113],[w2,w5,w35,w102,w1,w19,w113],[w121,w2,w5,w35,w1,w19,w113],[w121,w41,w2,w5,w1,w19,w113],[w121,w2,w5,w138,w3,w1,w19],[w118,w121,w2,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 254 [15050797132077867743,199282839395254049,18166955334104187394,12826289306324643263,17712406981521355699,4896598035721191232,18070072056854068480,6677902548712299397,4392205802086780543,9654255798627614491,3888963270807170075,17677109090682807007,12839191201067634309,12347381074438060127,17599974253222249813,243120420546748995,10340817316717917023,12730281274455273478,15122856707903718666,16099083980084610112,13186200439196982562,7854315113916970736,17766810347667037597,13979432728218314423,7411190892807962734,10241994150019227750,15852776274918336134,2159054237831266524,2163451905884301055,1542]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w118,w2,w5,w48,w1,w19,w65],[w118,w63,w2,w5,w1,w19,w65],[w118,w2,w5,w102,w1,w19],[w118,w121,w2,w5,w1,w19],[w2,w5,w3,w1,w136,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 278 [8002323627317131407,8002332195357253564,18356428948969550047,1147041228353045293,15185061233497652919,13240599116665241269,12803914025334271438,18354896588388408078,16500832579507514224,3312086356891212574,13530462336513927971,11169186471287321294,562331794847448956,16941168419846140336,11212585388029244623,17995028421588989711,5736180722429538049,11212735992473256437,9007753202973213104,4840800325583503391,11215082646968072767,12463986503511030335,3358542027406107103,11176527523791941663,12691032914774728683,18032302805911011833,16112652387052380973,13606214233549898034,13599865284416945276,15199661718272523357,15203360405112827836,7655974725687590780,17855153344488520828,261442435285155,16096377302850379526,15834672464072238049,16959918882525345237,13388977061344513712,2275212749630732803,3506]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w5,w3,w1,w136,w19,w65,w113],[w2,w5,w3,w48,w102,w19,w113],[w2,w203,w5,w3,w1,w19,w65,w113],[w203,w5,w3,w1,w19,w65,w113],[w2,w204,w3,w1,w19,w65,w113],[w2,w5,w3,w1,w132,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 252 [13405531296264571723,1022586172358238755,3527078284421599455,16072849201548210987,12877410858165320242,899448044175203575,14249393317577772108,4297328994249006901,3665714262458970939,17578108980187870140,13096474104068174175,5832171106826506467,4268026159907675835,15217086653256675871,46084720904321851,11539117194942077706,1385716888522406410,18095383827419573035,4268018593696611323,12770876984431154097,4090869570434962355,12684603535669803916,14519388616236708789,12948890384693916136,14103901507369685941,13294410238624071098,16117360649306619325,12824786225881334290,11614206954974469597,14834252376190040845,16118940291652409850,12911254792554394674,3996584880502175]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w5,w3,w1,w132,w19,w113],[w2,w5,w3,w1,w19,w135,w113],[w2,w124,w5,w3,w1,w19,w113],[w124,w5,w3,w1,w19,w113],[w2,w5,w3,w152,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 293 [17356657124563604255,2250457864000615353,12824546258171277811,15986436374022189279,15830713248398523355,18290701026437422508,5993722791172186033,16119429869543832541,15797461749268200893,2198035566580447247,2283879231525958367,14748358571857838331,18282660908627982223,3310502050556533666,4818649356760637188,11255325887289372145,18090903407684693916,16085664877693057986,14754623897278281506,17672933701520121804,16118656912147943312,13334942799862412850,12722936893685042675,15804174901410509037,16092155175252115087,17776586369250842593,6553334638460515633,16105485742145629035,3311664616116805104,12907153646247157619,13056988367130680758,17703459094966566838,13669468766964151642,16072772780865483709,13669468696273180079,13628700985880433597,12951705700842790742,6554337649689998269,8996921961462509317,1383643986903905083,18388059775661441759,12839483464129982450,16078693647824986877,12685997828214754082,15107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w5,w35,w1,w19,w240,w65,w113],[w121,w5,w3,w1,w19,w240,w113],[w206,w5,w3,w241,w19,w65,w113],[w242,w5,w3,w241,w1,w19,w113],[w121,w5,w3,w241,w1,w19,w113],[w5,w35,w243,w1,w19,w65,w113],[w8,w42,w5,w35,w19,w65,w113],[w8,w95,w5,w35,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 219 [295868279168324162,8933869691911537184,12839202522664157947,17510262661570407178,3098597067349360640,13840882257305346577,12967850226322112518,7218691786778161937,5408823221454727953,3679968892539310411,7716566052801859840,1924760710315862784,1081741366761554959,7898642412958060768,144590314624299520,2172179919091540512,2449998583936254054,174233019715953191,42881492758560]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w121,w8,w5,w35,w1,w19,w113],[w118,w121,w8,w5,w1,w19],[w5,w3,w1,w19,w244,w65,w113],[w5,w245,w3,w1,w19,w65,w113],[w5,w35,w3,w1,w19,w209,w65,w113],[w5,w208,w3,w1,w19,w209,w65,w113],[w5,w138,w3,w1,w19,w209,w65],[w118,w5,w3,w1,w19,w209,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 211 [153210514422805099,2021759991470074624,13970199836935331004,14254420707202154955,15852686542109006795,11822477596455348704,4340347453734953487,8882319768035209907,11604734229337603067,12912682153926173199,8867851211845481138,1228370065062169723,15223225870620631570,17817048628573980156,14454864583569772496,8593676682098676720,2202419207007694944,11497946718567268831,16112178288692861433,3467194477510193921,578862111581277120,12488995304]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w120,w5,w138,w3,w1,w19,w65],[w118,w120,w5,w3,w1,w19,w65],[w120,w5,w3,w102,w19,w113],[w5,w35,w3,w169,w1,w19,w65,w113],[w5,w3,w169,w1,w19,w65,w113],[w168,w11,w5,w35,w1,w19,w65,w113],[w11,w5,w35,w3,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 249 [435772394281291456,16844018013970639200,2202991165334037025,5519993438119412447,6970653042638703346,16779429516622857728,11165024226982927089,12790936061692995624,75348617408354034,6120776972896252811,13527530347875519217,1288433091019731311,12617040725468635503,10677460014362537468,6120759385005175739,5040588109684656881,18249393886264942541,3144273811146477381,3946090467870160058,18028176557405500175,13236135424143797061,5039744332354535359,2160844768393760461,17594985144093691216,4486394281212039936,15065701021521859533,12956781257903101376,3313065642400996283,5971717053046025460,18189918979516849361,13479065738426265542,55068254139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w211,w5,w3,w1,w19,w65,w113],[w168,w11,w5,w3,w102,w19,w113],[w11,w5,w138,w3,w102,w19],[w118,w11,w5,w3,w102,w19],[w11,w5,w3,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 256 [3110757209859664427,13891282405789204538,13988862435941991620,3945835435534446822,15219570532956466315,14109201685772879296,18189976193510422214,17807070201861898386,6875990284649065585,17360162768222660090,16830789154314667309,17955715572350656001,13527567490077383826,13895224241713536000,10513986613528427445,6137836267184566416,11224932387604957593,10591266136957500527,2163979629213195913,18136030589926373864,15269660814131368237,842323215965542832,17525907918056620219,16407789876529607586,1360019956648193522,1135747337813736379,14049840792622580475,18090872786685983503,5971697399275663154,18138264797302356916,5971686226041954098,18090872786686000054,14349793647341362]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w30,w212,w3,w1,w19,w65,w113],[w28,w198,w30,w3,w1,w19,w113],[w28,w30,w3,w1,w19,w65,w125],[w28,w115,w30,w3,w1,w19,w65],[w28,w30,w12,w3,w1,w19,w65,w113],[w28,w30,w138,w3,w1,w19,w65],[w118,w28,w30,w3,w1,w19,w65],[w28,w30,w3,w102,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 112 [5971524799376515754,2484768370933968377,2454759400000498603,134894759836959004,9160897919830594088,3138465927964778269,17015422841086864620,18109782414533272300,5971535619420233757,2360452395250348588,16514133941010965970,17407870511176846626,16119840987502722384,48319826]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w28,w121,w30,w3,w1,w19,w113],[w224,w30,w3,w1,w19,w65,w113],[w246,w30,w5,w3,w19,w65,w113],[w239,w5,w64,w1,w19,w65,w113],[w198,w239,w5,w3,w1,w19,w113],[w198,w5,w3,w64,w1,w19,w113],[w115,w5,w3,w64,w1,w19,w65],[w247,w30,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 227 [16074661721506818987,17447255820550085633,2169226555435952737,16226805775408123410,8030183328660462769,5843208727130485014,1490991789649474087,2172108310448516594,2396182051739849185,13555293031700855827,17088465955131079708,13110026600636199547,3076710005634101794,12477983064824357857,2070578089215390379,13982557737485529634,2460571985519774752,2462940276070535933,3008723487051543521,768429028504040173,2480938041655959466,481]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w248,w24,w5,w1,w19,w65,w113],[w248,w198,w5,w3,w1,w19,w113],[w248,w115,w5,w3,w1,w19,w65],[w24,w25,w5,w3,w1,w19,w65,w113],[w24,w198,w5,w3,w1,w19,w113],[w24,w30,w5,w3,w102,w1,w19,w113],[w41,w24,w5,w1,w19,w65,w113],[w63,w24,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 152 [1307698979585318689,8949241931234274606,7201744110743327612,4569729883610094911,13916086383784577815,3103910418979138809,17371068832029022403,9579854686724415364,8970098514074491771,14789649612401355443,16106271186142149739,18160310167046070626,7124432498728227261,1502731195749467378,16222528963939184929,12831282575428366641,8136576818]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w24,w5,w3,w102,w1,w19,w113],[w121,w24,w5,w3,w1,w19,w113],[w185,w30,w3,w1,w19,w65,w113],[w30,w5,w171,w1,w19,w65,w113],[w249,w30,w5,w1,w19,w65,w113],[w214,w5,w3,w1,w19,w65,w125],[w115,w214,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 252 [5729976965895487548,6643806768277960632,9055751158485401856,17892534196412153244,13914065941994507140,9580109544621930696,17892610381176343435,1237006334894753325,15468458080379797747,16223493756390332118,3578755464284485217,3310657072613167889,336451039584598,3679840370221454129,17555276615640497937,1230082006384272941,2171054076725485341,8030183328677182641,5843208727130485014,1292799249148155063,15066457554305512434,1288681632515955143,10439095541406100753,17442805373078658847,2296505825240376877,3314318240182499777,123270]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w214,w30,w5,w3,w102,w19,w113],[w25,w5,w3,w1,w19,w65,w125],[w25,w115,w5,w3,w1,w19,w65],[w25,w30,w5,w138,w3,w1,w19,w65],[w118,w25,w30,w5,w3,w1,w19,w65],[w175,w30,w5,w3,w1,w19,w113],[w198,w30,w5,w3,w1,w19,w125],[w198,w115,w30,w5,w3,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 234 [10022025257058118417,2167162831954731743,1408249758913466735,1568874660855209757,17946265167232698609,13096773143206847199,1589519755494103224,17373136741807690002,5554280574452420433,2808666028091224687,872590849205531105,14959935493973852507,3310446851104100634,13335685493713400246,17744029632045391381,11609702119315064365,2158999943255567865,15787301614782458033,12764030243354508051,1715229073483161371,1287954800238014259,6622030877765344198,16138136832923722287,3322831749976756338,2025436490999341340,2220885674641468111,5409423215709527423,4804600127365409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w198,w115,w5,w3,w1,w19],[w198,w30,w5,w138,w3,w1,w19],[w118,w198,w30,w5,w3,w1,w19],[w30,w5,w12,w3,w1,w19,w65,w125],[w30,w5,w176,w3,w1,w19,w65],[w30,w5,w3,w102,w1,w19,w125],[w121,w30,w5,w3,w1,w19,w125],[w126,w30,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 303 [17085562546655391132,18361486634759561884,17396733387109164589,2509620169347439715,15272012271617703231,1563244012819968449,1288343890589127105,5747141183606432274,4550584159088029175,7072573318920351229,17204574027323215353,8277371799149014048,14007600849167854531,2764403269036893437,17464322447930542178,5112073909413527853,2666726910710472945,892327420125932047,17457907594754585126,2513841056096101933,2433670453498339228,139930821253690079,8277506238585063153,1252315092742557974,5598811897878679025,16108001569090359327,1855936243268437106,1302034083645034975,2480659799213874706,5977016634479219132,2479811183842053158,16078219175257989855,4549448161967893346,2747999456306081277,9803208945771106]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w115,w30,w5,w12,w3,w1,w19,w65],[w115,w30,w5,w3,w102,w1,w19],[w121,w115,w30,w5,w3,w1,w19],[w5,w250,w3,w1,w19,w65,w113],[w215,w5,w3,w1,w19,w65,w113],[w181,w30,w3,w1,w19,w65,w113],[w13,w30,w5,w3,w102,w19,w113],[w42,w30,w5,w3,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 271 [16078446558060680303,8587790061613469201,13913010346407319793,13914278828109066522,16073655357990350073,1212631442623894801,2221085976604577823,2494168662711278975,1279624693957128689,3112597756599575057,14393433729923261227,15141401842271800352,1378860912614711761,1079482584984005419,13889398445649147825,2169172473123246624,2475604932982678307,15556051188798260466,1378696449393291729,1017152906616189395,15065052924569902861,10031961721540227537,14250288423346822941,13051958738879559861,13309862992047634616,16767413603802854856,1297068242995589584,17371282180796379441,1230804480112934752,4386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w168,w30,w5,w3,w102,w1,w19,w113],[w30,w5,w3,w174,w1,w19,w65],[w5,w3,w174,w1,w19,w65],[w63,w30,w5,w138,w3,w1,w19,w65],[w30,w5,w138,w3,w102,w1,w19],[w121,w30,w5,w138,w3,w1,w19],[w30,w127,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 236 [15957061745841783887,17503009031886669514,17457907139219743440,17450673752313611821,17501799531991457747,3391106006434969389,10662623759641338354,3323453065684644143,5905661468653714975,17459492524284706335,5904872165056377414,4551238472415834354,4562697415038210809,16128500807488532265,2625550157526200706,17474775605556016415,11885143312597208900,18299527519270551305,6409047640507380447,17981748016482080143,17820541612788234285,6669840602719033716,17708383361520602204,7276064150053159453,17926384302528460175,10528844976095189037,5721873866789363186,2895235320286986791,17046134897626672418,13988514608800776940,17501767903204025537,8007994023365964308,2554349800358686195,2459460378956866242,38037001634527]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w127,w5,w3,w1,w19,w65],[w118,w63,w30,w5,w3,w1,w19,w65],[w118,w30,w5,w3,w102,w1,w19],[w118,w121,w30,w5,w3,w1,w19],[w30,w5,w3,w48,w102,w19,w113],[w30,w5,w3,w1,w172,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 270 [2362718258693522735,5698454868525359346,17996978203510975985,3313470361412267830,14686164656570966753,14969105075960288497,13614884982551293435,17481898574141804316,17997167160573502112,14880701545855309869,3312893372086316841,7274527143017766665,9028864516926673375,11276406733960044444,3446711640677371678,7273756361949710528,9851771860427117279,10088619216337931016,12740912177426408159,5720972018201854457,17551336491898681526,661450925009505124,16078359473804661405,10583288689295567649,37718059986871540,3153124260736388040,3112858911666543554,1554550137365377713,1319297341039428401,5832470174142297073,12793420396109377009,16221154501138913464,2751120832141050609,15066809119482765073,17372198917350758322,17369753694713864035,10583239419441045936,1092042521501457]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w5,w3,w1,w172,w19,w113],[w30,w5,w3,w1,w19,w135,w113],[w30,w5,w3,w152,w1,w19,w113],[w28,w228,w3,w1,w19,w65,w113],[w28,w5,w3,w232,w19,w65,w113],[w202,w5,w251,w1,w19,w65,w113],[w28,w149,w3,w1,w19,w65,w113],[w252,w5,w212,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 284 [3395064291285597231,15865949684045639964,11285089318688460562,8277366629299510031,8277565666171453692,16112925400647483165,2285594382094824082,1250080886845733661,15542715172553326833,13943419091379230642,7124444753144725273,1230506333696635667,17374271206672625743,14050157104933461810,16075793559742165233,3320158838256959090,17373131240751035215,16145144381285859618,3401080698106491664,3391473504958227186,2517809210141410040,11736711896231215839,16330661533512278690,12922019552981831619,6986557178094304444,13599199208767439956,16463240441847008076,729094701804966435,10583243894923995658,2255194834963726408,1101971554981663221,5412835149140571308,2181874032222704351,71580672]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w28,w5,w212,w3,w102,w1,w19,w113],[w5,w212,w1,w19,w253,w65,w113],[w63,w5,w212,w3,w1,w19,w65,w113],[w5,w212,w3,w102,w1,w19,w113],[w121,w5,w212,w3,w1,w19,w113],[w28,w204,w3,w1,w19,w65,w113],[w28,w5,w138,w3,w218,w1,w19,w65],[w118,w28,w5,w3,w218,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 148 [5833585645587092191,5229487603470610959,16453131351470944260,16124558132722483441,18338382937909801009,12459201028468575719,12741663861034154812,16127492232485851362,14108304015596967895,1136588890186761715,13650265085716680949,18185439835318075895,2468242712231063874,773124006504100693,4195778515651370349,11608613240405036874,17566573890920845073,10583226286568683821,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w28,w5,w3,w218,w102,w19,w113],[w219,w5,w3,w1,w19,w65,w113],[w254,w5,w3,w1,w19,w65,w113],[w28,w13,w5,w3,w102,w19,w113],[w28,w42,w5,w3,w19,w65,w113],[w28,w5,w35,w3,w102,w1,w19,w113],[w28,w5,w138,w3,w48,w1,w19,w65],[w28,w63,w5,w138,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 203 [1103658692500378895,6655261130504216818,5835738293344735228,16125997532102116623,14691021328235756434,3110669761634845199,13814707925566565173,14105873012364462015,14685069801310434483,3117426294567127883,12749607511627385643,13988396791939708860,14650477642327569347,15121032822342390495,15403933380545400832,15903936375990394352,18212011401941033200,14666918164014287696,89155630657244619,14684888960707088659,13020412071887457107,14055676487730335508,12830629964759748618,5716756368418549244,1147450953375034879,90174717]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w28,w5,w138,w3,w102,w1,w19],[w28,w121,w5,w138,w3,w1,w19],[w118,w28,w5,w3,w48,w1,w19,w65],[w118,w28,w63,w5,w3,w1,w19,w65],[w118,w28,w5,w3,w102,w1,w19],[w118,w28,w121,w5,w3,w1,w19],[w28,w255,w5,w3,w1,w19,w65,w113],[w28,w5,w3,w48,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 218 [10662623950598263519,11479663326481366269,14252093550899495881,16094841101544902869,3611310482968934433,17483782263854271757,13978082062920507380,463292414735281193,17653915989832632672,1075275505096434399,3432010935152344863,576606587367661040,9008029600228373976,143920703399776287,13836120526393569311,4361792442835525507,2277585048359006208,13383944785565123056,951136876656263673,2158810675104722701,14542626583130332979,14419431910930499025,13582865684662226381,16083231624621153724,13557477343387383458,18163475746373259964,14641606781612396288,1582188384565445579,942877131082085647,1138084892029149131,14649279465977065710,203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w28,w5,w256,w3,w1,w19,w65,w113],[w28,w5,w3,w1,w19,w135,w113],[w28,w5,w3,w152,w1,w19,w113],[w181,w5,w3,w1,w19,w257,w65,w113],[w5,w3,w1,w19,w257,w65,w113],[w258,w181,w5,w3,w1,w19,w65,w113],[w258,w5,w3,w1,w19,w65,w113],[w181,w5,w3,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 270 [16212026616823947051,12986572488262816141,10180303683436913405,14050156833474724987,3311326461014249281,3310887755816558569,18306936837902748506,17451196833544590560,3709976784060481564,9435655996446928911,17357487694769487663,16210945275087239725,5022975796657061391,14051391306865165761,4781460467247691205,17584879008673838130,5527541590018105249,8897806708216986436,3750456480147488964,6654938377335780098,11617598891690934876,8867851211845480874,1307364458222062715,3688748656711087553,4588943016265429003,17708388800308120878,13970178534092311812,13895235919550422581,16382984233479310837,795730518028779697,7142133841924059952,446383802508067039]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w259,w5,w3,w1,w19,w65,w113],[w220,w5,w3,w1,w19,w65,w113],[w5,w3,w221,w102,w19,w113],[w13,w5,w3,w19,w135,w113],[w224,w5,w3,w43,w19,w65,w113],[w224,w42,w5,w3,w1,w19,w65,w113],[w224,w42,w5,w3,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 254 [3720865181660617906,1030234457048594362,1234581259286528194,8879589053456142341,4326917231506881531,14648868442612633931,13597700693675925262,1103657279981400064,1103647020688223733,17956378728157273877,80557575022248272,3461872836156588208,1815477409912860147,1505233814802674143,16081853106234143199,4225184790107862946,10024674388233871150,18204358435790516303,358653954260209536,12912874340067520991,2160093807468813816,5843437778489577379,1101979699371627776,6112710142420941826,4340456656426712149,17371228437527874379,11736339044888462109,14648807711871009086,6201258033662070577,1248916763855478545,1263232597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w224,w95,w5,w3,w1,w19,w113],[w224,w5,w35,w3,w102,w1,w19,w113],[w63,w224,w5,w3,w1,w19,w65,w113],[w224,w5,w3,w102,w1,w19,w113],[w121,w224,w5,w3,w1,w19,w113],[w228,w5,w35,w1,w19,w65,w113],[w168,w5,w35,w102,w1,w19,w113],[w168,w121,w5,w35,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 187 [5766034119002955643,6329762035197292547,2241435800738721261,12419914387930046966,2157983845198138576,17370559949353991363,16907375891956509,13560865982103665759,13849328276636643543,9168481656845961429,940662961357246686,17560343508905049148,12974724639116739357,3313578263665768119,6537736895344287563,7857297765784551667,5937526691670629789,16094508236017107458,3098576796669585074,4612497407239784625,1202813011606262497,69953]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w121,w5,w35,w3,w43,w19,w113],[w42,w5,w35,w3,w102,w19,w113],[w225,w42,w5,w35,w3,w19,w113],[w42,w5,w35,w19,w253,w65,w113],[w121,w42,w5,w35,w3,w19,w113],[w42,w5,w138,w3,w19,w65],[w118,w42,w5,w3,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 247 [1492012122464109037,1154352038004457733,17370665422430195712,12420041763312439361,1259651084645220795,13475069891438510131,1707672523600892347,18027335093044911313,13955546966520474716,2643912098822754570,11181859600400429791,12966405460018143505,2671959151255486957,10835679416979293889,6918345271412326510,2771551475290738530,12968555552561979881,2771800037877778841,33317951234928263,6945087642604301119,2402106363379840]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w5,w227,w35,w3,w1,w19,w113],[w95,w5,w35,w1,w19,w253,w113],[w149,w5,w35,w1,w19,w65,w113],[w149,w35,w1,w19,w65,w113],[w229,w5,w35,w1,w19,w65,w113],[w229,w5,w1,w19,w65,w113],[w121,w5,w35,w1,w19,w253,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 284 [567699139734664641,76565389765705731,1004755784467291651,12686641709375881342,17298327268421197572,816360218727398189,12682614062105539295,1221802294689023012,13021225940519161675,3314001572277825713,12732314008007324395,17370378462521897142,17415449454730743792,17343937669683514157,288811957957602093,121626879817947915,4774391946474993330,1305483464925735691,16073630400774452401,18361475532606933426,16365502571507465005,2355699273055282354,1490693344717861483,1102102861920121156,822753215304963263,16087151898403733936,13164222580855673282,14041947323215407894,79989402469728256,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w121,w5,w35,w138,w3,w1,w19],[w118,w121,w5,w35,w3,w1,w19],[w5,w35,w3,w48,w102,w19,w113],[w5,w35,w3,w1,w96,w19,w113],[w5,w3,w1,w96,w19,w113],[w5,w35,w3,w1,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 282 [7080203973829815663,7411194178458011372,7052749192427496416,7401209032487655888,6947865362556452971,1106777620990682080,3945523747713250757,14042167645508264625,1098615934089900306,2241591604420808881,4336387878999376372,12399169396229927185,1232032538838300943,8880262505072498703,1233085530180862225,17298641526998497551,1526153857951648912,3310460740440690449,6986789103850413916,4412908391215779244,17946590595733772303,18144383396771515536,14041961735260045553,4400523834685329682,6985398036184382843,3310492269765663425,11736118005333561250,3683304784960662800,14705148995954257937,3310454755740946892,77722222611992892,61]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w5,w35,w3,w152,w1,w19,w113],[w183,w149,w5,w3,w1,w19,w113],[w121,w149,w5,w3,w1,w19,w113],[w202,w149,w3,w1,w19,w65,w113],[w183,w149,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 233 [2512765551464358641,230546560436601099,17507795229306052623,17169977882902319,12733565930957091073,13165911974694580976,17497465850099578557,15553145964215622417,6579148760980828351,18261021122588163407,16194015035220490863,10528848647668234160,13113179532250525563,12684026267686602543,18064783561360846858,6775342219061277969,6892472669424629234,9884824780857672891,16464084903739260996,17614409670316478961,14142908278856733862,7740292541123412195,17811581476637454091,13165904851683478573,13818659180188128496,18277571496629775861,13813348247232277259,12731877017376960694,12033570776352085238,1142348218539956847]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w121,w149,w3,w1,w19,w113],[w168,w228,w5,w3,w102,w1,w19,w113],[w41,w228,w5,w1,w19,w65,w113],[w63,w228,w5,w3,w1,w19,w65,w113],[w228,w5,w3,w102,w1,w19,w113],[w121,w228,w5,w3,w1,w19,w113],[w168,w234,w5,w3,w1,w19,w65,w113],[w168,w5,w3,w260,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 195 [8284142033419858676,3404974978531259104,8069645974781767495,16144329285396440826,3313183426632491023,16333536534295448411,3544940699405385800,5756993075833861921,8500465471128324810,12878239617286387551,15692745484424708402,940562433116722391,16773009060399938812,10049213858428253680,8498899122892274571,12777318384936023903,48185062016101050,16315817288040607147,15501227336449152611,10055232146140573178,12393966401829404877,12685728515250433163,488393658826731528,1732]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w168,w229,w5,w1,w19,w65,w113],[w168,w121,w41,w5,w1,w19,w113],[w168,w121,w5,w138,w3,w1,w19],[w118,w168,w121,w5,w3,w1,w19],[w168,w185,w5,w3,w1,w19,w65,w113],[w168,w5,w3,w48,w102,w19,w113],[w168,w204,w5,w3,w1,w19,w65,w113],[w168,w5,w3,w1,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 214 [7720295798728303616,153757566286053954,296657308182758111,17295248910578707200,15697814194762834113,7351609135892652134,7351683964645219846,458811272088389120,721983341033039536,1780546723995901730,13780733620039909377,1156794944158635512,7786286110564135168,3128995602754726912,17631861566933844226,5600841705358208045,11284973634037957683,16658244440693797679,17946637930434710724,8211307782242331792,11889662718452]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w168,w5,w3,w152,w1,w19,w113],[w121,w247,w5,w3,w1,w19,w113],[w185,w5,w138,w3,w1,w19,w65],[w5,w138,w3,w48,w102,w19],[w204,w5,w138,w3,w1,w19,w65],[w5,w138,w3,w1,w19,w135]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 261 [125025407855686095,3386759760781193219,12478913279628931832,17848398072548630272,12684026267815124739,12327197636090834954,1233430880678498731,435943151225313536,2587615742057777504,11512009448214808562,13100073414251104249,3359618110588305419,14770599246157536395,4597322775538760088,842332078619007167,10376327197347451067,17960087301834071961,66586464443829395,10127503317943044588,11061526577983643545,18257546654835229151,3312838416349597490,3311696997721452373,15194913343138881309,5561378882751958515,11743751296389610847,3674197543608095535,11339838450547490143,1138444221208579276,10447442745077333193,11110113296858550220,2257462271090336505,651230816555868924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w5,w138,w3,w152,w1,w19],[w118,w185,w5,w3,w1,w19,w65],[w118,w255,w5,w1,w19,w65],[w118,w5,w3,w48,w102,w19],[w118,w204,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 240 [16077289820501698607,9435142624290129538,16149489289156002544,16090245662021640346,15057576308675757633,6918585066357038207,3179119137272135688,7867217388094261308,16576738731483361160,8511388945058627713,16728058415814866534,577279244479135746,6883908365232668808,9843971288211241393,6855870956218253903,12682473962150885553,10029101660445247931,9275164024010629019,9276020710331940872,3312547059544415262,17469265209792260221,11259574600894758,17925102672764582076,15056518203679978285,8810376]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w118,w5,w3,w1,w19,w135],[w118,w5,w3,w152,w1,w19],[w185,w5,w3,w102,w19,w113],[w261,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 210 [15419585912896163740,15922648629036155711,14740172578304675740,14757279128089517305,18090789476290853135,16118650878500081552,10354049127904507298,1138438448823709948,10447446305286454473,1119303901470755020,10447727995329745145,2230117481177485192,17506019650095317744,17428964101089718334,12540755448042309933,951157284976205320,3107751900713037916,13895224236546789212,17658365880342790357,938144849114977837,16121568290934623580,18140432090460306882,3311055807455405085,5835048694603637661,3112887473760054399,14393433729768887083,2644211943548537952,156425019872126498]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w5,w3,w48,w19,w135,w113],[w262,w5,w3,w1,w19,w65,w113],[w167,w5,w3,w1,w19,w135,w113],[w5,w164,w3,w1,w19,w135,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 310) (nx := stop_x_6) (decHints stop_P 191 [17429864024970703583,4948662079802547501,3823315243614074127,16088049936892116163,17580843808124247746,13245894803984536287,70722646054204219,1451554308529329379,1098934052170933051,5497782971760605954,2158838011287168268,16126488684030121156,13263060443429993682,1130669019118150397,4912850154347574011,18090753754973400111,18204358388864764685,12478896056066587949,15943269900774543133,12749764071388971249,10445328439270363871,13262884112000635615,1709029419648787197,14714097577531264204,1006853361695999180,18219610882777997275,16105150272385170733,67334366355009]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13)) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))) ++ ((stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19)) ++ (stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22))))) ++ ((((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ (stop_d_7_26 ++ stop_d_7_27))) ++ ((stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30)) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33)))) ++ (((stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36)) ++ (stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39))) ++ ((stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42)) ++ (stop_d_7_43 ++ (stop_d_7_44 ++ stop_d_7_45))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13)) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))) (LevelN_append (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 (LevelN_append stop_l_7_26 stop_l_7_27))) (LevelN_append (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30)) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36)) (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39))) (LevelN_append (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42)) (LevelN_append stop_l_7_43 (LevelN_append stop_l_7_44 stop_l_7_45))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 318 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w2,w5,w3,w20,w19,w65,w113],[w86,w2,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 212 [3582361818246369280,15842510064700487541,15843063104704206813,8463800222467620279,122073825276860400,6563979342976325616,15843062996912697727,12704783320611493877,1968548143504887217,125449994675206391,16131290240610474971,1108155537184120641,12104376875080534,1025589305162742688,16407492893894064973,23570433632313840,5886234619829942559,5565762276850717104,5581318057230757691,10516155514138694135,12948220423179221787,12952193588249705297,1025652980871967665,14939479774290137567,953]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w86,w2,w5,w3,w19,w65,w113],[w86,w5,w3,w19,w65,w113],[w239,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 260 [12950416542736780827,4273136852094137779,2674561706831592269,2256551581812865851,16787015783786320377,5931768453218890555,8463800220947562415,6598324370015385887,1521646162196689023,6598324567036993339,5887244572258580309,17561056634526332219,5962550380655140858,3835935432263136783,2159791699574326526,2177806070367985429,1977563548859994615,3582753630095110627,2950578430823177715,1375693976271265335,4571491657904730807,12825120358201785106,5509323015163675647,13052083458981282124,284090993798607125,2455043805171217694,4548092968070959697,1086792747915016688,4319021381657555222,22587284370055409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w2,w5,w3,w1,w19,w23,w65,w113],[w5,w3,w1,w19,w23,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 224 [1114571621624052255,8496592099751167475,2589762354634781783,12816982817578938655,13905461580038872702,6560044534464771263,9509924607318079551,13765826732193314650,265777360633550583,6136982696558326191,18281147787660836827,15201689242674616113,13905461713001469807,17888228395112790079,17888099874595053443,17346105495973806016,17374751000420698816,18311566780238217152,8620438410230960064,4586717183630132127,17631322197325710504,18068284608326221585,18166951486894765985,3759172037586915140,1437160512116929295,4832329359244205838,2157539841811750775,17848081385113548589,2304457623483793171,5556869624965701105,14254420457171454988,17374627813747606724,19]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w202,w5,w3,w1,w19,w65,w113],[w131,w2,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 201 [3131060946351814491,5854525804957054251,13238137272714097787,4346190572042914903,12102778395243689276,17679799921516109636,14215422855404149600,17687139128871041267,2158434508871582792,2158426404126276693,14147320407115383893,3026455504394170207,6264589590814722986,2243915994595591098,3410104371480752354,1691136303051428605,12641989600919101039,12844102464416216912,9363519968436698998,2715881531715886882,8409756200555434463,17455686202720116510,22848593699]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w131,w5,w3,w1,w19,w65,w113],[w196,w2,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 230 [189445078788873985,8156347759426904577,2287743121183412287,13941872509456629755,2467704816421074928,860611876172562930,7740319902761007135,4969756788927722047,8244726086398054929,2166880261325971935,8152630992119394879,17455690744299878385,12844115605090037277,18284527497383715830,2295465808591051553,13250116833600732595,2247856659539898877,17343559114406624691,1008164043694241144,16102430489379068814,11265575049357647537,1012093916171164101,6573913896539339637,16203770787419251167,12949356775566810618,16275740019641269693,4277260621014587226,17715819371980078043,5640032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w2,w11,w3,w1,w19,w65,w113],[w2,w30,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 226 [11529971695474129723,4268052362434722730,4313284188883435355,17955776894883576271,12698905184246119693,17502037817192808451,2178575892217581085,1946030982032372192,17357348069326434523,12803798675719404813,1144441225829090227,13668489756155067355,1007609205449530611,15797461718228066109,9176941288349872699,15618606156344893482,13774805502522427380,13564821315544151480,11393539981365812725,17428686539184492379,2937387297411301889,2905348817281497933,2931725650603408447,17449410664393994511,3188406827794722589,17964622457898857051,13991188246763265940,13315877202818964984,5731975101319290357,18176290953195366601,13564579236730298141,6013941]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w2,w5,w35,w1,w19,w65,w113],[w41,w2,w5,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 209 [1970983833039080971,6290250196378285911,1093907992353829727,16005228337495848868,2158559437738062863,9655259383716908911,6986225794187391839,6156151634391407445,15201152350115197791,5471624996234580725,9651464002896525407,17357822417768083893,17677954614219169669,17296143685583920949,17344683641810193025,792834402906714165,795961689391312651,5412185115885416448,13073750951318976447,16694313808682505974,16089984338602602929,8001761976248301553,17834115949447788213,7710643525409328001,17777237157155112303,9172442855647439702,30213440113964215]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w2,w5,w138,w3,w1,w19,w65],[w118,w2,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 244 [931203218661990400,1945584733095595756,16102456363261595543,13975266824467968993,7151601545457396767,66444378862747628,17419571522225229504,1147469021226065824,14951791067931653882,17867741208026049997,531953307424521071,121626902714583814,13182073433099451247,14288918586938417695,8027334241950256224,8025889551337619303,15420340271869030247,8192049578066339285,17831699388070004728,9065119460817784349,15423422104872178680,2160917598643007925,7910252589870085791,12715362699803558320,992722719597070176,14825880605038746588,3310869208077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w118,w2,w5,w1,w19,w65],[w2,w5,w3,w48,w1,w19,w65,w113],[w63,w2,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 246 [17352227926905584943,3420186799155142098,17829701409957933501,1977327291218751442,8187392939558812559,2287298589959901663,18239399387995184637,14780635658407555025,13956882961168986605,12682646100702670333,16085591428925994164,3106132665212557570,1481680007959100174,17524548171160329459,12683472728505864179,4268185092660192180,17357353127007763234,12683178561329131277,2295493560234128317,12698773283593712563,3727238019928617907,4324264540007281467,4299428786548749115,12685236845924245339,3602232845523990355,4310775789409734203,12745945278225838085,17562439715930772275,5757001441755216742,12746228728432665854,12969049573369443249,14980364212414570299,11897933743688516528,59]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w2,w5,w3,w102,w1,w19,w113],[w121,w2,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 224 [16082908138405875712,2247858076834201090,1946464865488076211,12408501039034018603,14698273441012449183,18099874947654541791,15038357850162174977,3599255555840737291,14992450033435884507,15807280340018639803,17415613276040999408,16262513763590143773,17446904300321047024,17518962671483869985,14932583955178707761,18068506592062487298,2247850083288620801,17851620292088114675,2246921495125130033,15794672682686942643,16293796050449203999,12324860279666179504,4223195959999262,12626955580392845327,17429458168704736754,15938131135697350173,12948106970839870809,5899819604131050218,13785803091242648287,15200496327646326543,265777265042457039,1563415285]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w5,w3,w1,w19,w240,w65,w113],[w5,w3,w241,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 235 [7345963629462355979,11706162089204014916,1091549372781128459,2306989658675881471,15177202409858534144,795737113950730762,4805395795199176880,1945755906508270339,3311307595068604848,18099886327511269969,12737389366902269876,4679240771817223856,1594075961111081227,12974841875817038266,6863757096621565428,3027493451610407166,481887359451832493,220688523625279595,3896421898986924827,2287741434539868163,871367049843043835,1210432419351809807,121609744156766224,17383048835536457755,7713376485097992688]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w8,w5,w35,w1,w19,w65,w113],[w118,w8,w5,w1,w19,w65],[w121,w8,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 222 [653830134853208843,481921101508506158,4679815104675491947,4679874362356671674,4681281766046085707,3310620831142444815,3310341488228958369,12689739062657708721,2313444689202315696,17362151916522572651,5899446591259609970,12682631081092038845,14794851565816377793,805596505400850097,17712659218603638960,15471501574418685393,822753215305679285,12743762763037716656,16149533332349619975,2051654503918237938,17307367087952858908,5849595374620176384,709827143969599488,1074865711403040925,986038171111448366,15744798671470]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w79,w5,w3,w1,w19,w65,w113],[w5,w3,w1,w19,w209,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 172 [4187840442418201264,6778726092853392171,18104386368973234039,5820142020413118387,17609022805361405959,6201252130988515280,1968604132712403939,3692760241414347600,440774297255895285,7052388751769662559,5039635594574437872,16403340382324307039,3773904287606775281,2512780942702206750,2157755298770846833,3615820537964842784,3653443128784728847,4756328092444778446,8881014881750567327,4956668014750728671,123660]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w120,w5,w3,w1,w19,w65,w113],[w11,w5,w35,w3,w1,w19,w65,w113],[w168,w11,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 258 [175969464278626993,12910454666871140865,3899540562486403890,871367033415269371,2157449274778241455,5052463403073920838,2158548808246432227,5447935790487056710,3313715970046038499,17524391406739321410,2159726009709176349,2178808844586791734,2512852658936812288,4680647761867296056,2250987069018936335,13100221577759113716,13682462453843778469,6885146275608588721,4382251690278841086,7052479744991768579,17420426038215536887,17064387138079010962,15447874271868759536,7807872721964185292,14837942104318228167,3402125109349233331,12712654597881184713,12476875383904758784,14439067538185910047,17969889643135376214,17358774988811710309,489311121747788333]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w11,w5,w138,w3,w1,w19,w65],[w118,w11,w5,w3,w1,w19,w65],[w11,w5,w3,w102,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 242 [10433039272030015488,11066698051995901449,17046961521396294367,17005621998195231247,18360348405664759835,11004015663435607248,16110216314350663936,10383895229313752161,3312847267285733520,11085080490670657746,14448894189023808649,13502318470759577041,2157725601123147249,9223405620846075062,9449360427734015496,13627641090220941192,14995681754821303793,6760454845725409285,578714407997932008,1018622243104103176,3136905994895392904,16427794103309906702,13546297696572366067,10588784969192947131,16121657609318244029,18139693217757248546,17450871569049116614,661966457752712419]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w28,w30,w3,w1,w19,w65,w113],[w239,w30,w5,w3,w1,w19,w65,w113],[w30,w5,w3,w64,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 232 [229108202120102378,5423656546446127380,7052427742601617697,17870810061343812894,17524314978842125101,2607515061346976557,9231801250246951391,8299570896484840159,16076163877651472193,9003854960726710273,5408842186776920385,1230748309473800927,5759278241464070879,1248325858281836819,12911241877435773231,15064610039796953617,1257619265549446654,2441269929757844085,8224135986349547836,17448832951548166146,1122507008086316829,16079467170298786351,11719113551064998385,2382916729398504463,17379147827450323498,2489518785361093300]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w248,w30,w5,w3,w1,w19,w65,w113],[w24,w30,w5,w3,w1,w19,w65,w113],[w24,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 263 [1305818351579184913,3247435075345604414,5697881551864074541,1171744185897798427,16135572192572399872,7705974589174649154,1306344616724939487,3072205359786500638,17087459778479856913,5976771671763382829,301162911141531426,1287781155245861058,4912855787289779698,17463680770894073634,2441270004031827741,2833364575726087666,12841174272552413786,6497236321188326226,13891168001880732283,2832977798572100640,2476852856506115570,15056201528867091039,2157881046397311055,16078456647740945729,10097762126263375426,10125268406738830047,10112919966915367391,2454988605222966799,17677298082367010895,5787488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w214,w30,w5,w3,w1,w19,w65,w113],[w25,w30,w5,w3,w1,w19,w65,w113],[w198,w30,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 232 [17442903349068376849,17429427734514349101,15190944248608409117,13038254147666821394,3679801471254273201,1239353456386315025,18415464143985178287,1230082006384305197,12258001306584801053,15191100151425012177,1279324596334612754,1382943932510117041,1616634972462153489,17370474881152521009,13050856475065258269,16079308562506240285,13547354539232727890,3310938559410727615,15054051420664605509,3310615299958157794,17443617773366145731,12335881774917829677,17421421851767468302,17749495182807601693,12339614466673139667,2382918682804412318,17420632741191291425,13912113054726919469,868113]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w30,w5,w3,w1,w19,w65,w125],[w115,w30,w5,w3,w1,w19,w65],[w30,w5,w12,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 284 [17470573207679590219,15289141790292111856,3310508624837217777,16631773203471122693,16112847222777237264,6560709996493074721,1250653923275057327,2534951216826224156,3310956954469908929,17504693236136022437,16223425030704521042,17396559637535128001,17996785427634307410,13963908925590983981,3408218818329377217,3120733913240033265,5697355887121773810,3453437315877515035,8180493172985258993,17398008090235973106,5845093222093808685,14924225305615085041,17148895116775390938,17705711580663403231,6581762355022159645,16090049879818993425,15564122371827634994,3084704203271000799,15061776559027131117,16135585200335868926,631403121837207906,12876723742844977168,7743691014958665522,1127357812873980683,2122872377125598198,16135551732331358410,1285990045688067122,17420417242010295597,16077038734266143250,120689]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w13,w30,w5,w3,w1,w19,w65,w113],[w30,w5,w35,w3,w1,w19,w65,w113],[w30,w5,w3,w1,w19,w253,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 247 [17375770434212078355,7124513374324536877,15140307078177693972,13038254220681265698,3684193750159994034,17447844523192296226,16096460944184398365,1302070319492769905,2097927756755096034,7346953626366242,1153328392813222426,1242216216554381102,11646718829177168351,17428689466698887499,5183943483290874406,3818720300068892945,1234319526178139409,13835656199306875425,2480166120265293352,8205315078530626015,14347900454365753594,12620689416703971106,2099259145627804327,16055945229085753633,2679391238698905378]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w168,w30,w5,w3,w1,w19,w65,w113],[w41,w30,w5,w3,w1,w19,w65,w113],[w30,w5,w138,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 262 [3072205359787032354,3309339587097206033,486951864900526383,12475225088864691904,2510508269913449133,2455061177359606389,1157463480269759199,1921366899654566058,5759362930402582347,1248325858281836819,2377901791644021039,8021459459506586335,17001404642240295197,13749735377191424223,860611880856706852,3313821522642149857,9668660291959086931,17379374411738382095,10552499086409075892,2373055215192514700,3179473100662072313,17527895756452985887,17428826099119287314,17064404528216682184,16127655805709118604,14285396530277827890,17924660570719474430,8426818723337948946,16324467585801451071,7124567214857024754,17744055770946162474,584894277730895901,53198419186]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w118,w30,w5,w3,w1,w19,w65],[w30,w5,w3,w48,w1,w19,w65,w113],[w63,w30,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 257 [16129129646558213314,5976923574651440738,16092194001236352284,5976930853882806401,18239408005508612636,2819288719149720365,15407521667139897544,14828965850494400549,6050750124010757165,2498083760567876895,15620134011340709151,15160011335843049701,10099539717882995957,10097828056696943330,10090084026060595935,16079627141703733727,8277445633646656273,1885780300370397969,3679690146375674667,1239353456386315025,2488519440466571855,1493686743655489953,1391362962310111774,15195447444492178129,2100399209506614769,1237695217211134378,14632507524433268509,3103740118195630081,3537137088219648811,5738976921562444051,9156340662113607162,2261615867721817619,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w30,w5,w3,w102,w1,w19,w113],[w121,w30,w5,w3,w1,w19,w113],[w202,w28,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 256 [634901001520996285,15542349121955487489,3248347534102834674,12768817846687595278,13672105014795206418,18228825623069766385,3437073773081721281,2098164086456450011,3665682419299455421,2174602675432045847,13931373013938729245,14655521710518185464,17497282312565291465,15072753380335210804,15311976029017280994,3255355900387499025,3251224822633202143,17497283291146686782,1925235699576848413,1376204687221466047,7859039404550983695,3430926914637979420,17428837569417063921,1233210779226467005,2030106242272272914,1279324599223415519,3311751031367340481,1150091427388372087,10197262573299026754,2085721712603619572,16085813879913783068,4486944484127689074,11597970099164963061,1146079759]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w28,w5,w3,w251,w1,w19,w65,w113],[w252,w28,w5,w3,w1,w19,w65,w113],[w28,w5,w212,w3,w1,w19,w65,w113],[w5,w212,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 299 [16478676083906167842,1117446995850574960,4560968797072085501,9365269691634934969,2373977319141023298,16212412808114621387,2038754622446717837,4921109739925011535,1138086113968085831,16210942563384500466,2073047556672773647,4341474722977935860,13906006499790648031,7706947539678745076,4903923307747721458,4632879118708683956,13623308805810178933,5460038469608059844,13423917737996238095,4921098434801191844,5452253634688585675,13965415663724793741,8277511635988705777,1081978039228898812,4341742008149167012,12974655301298904671,6863754886295793140,1104525198734902782,13054594145196531956,13043755317743932274,5820194183775124343,14212326629854987596,6869050784560393715,16658238622896838492,3593658059991048011,6201241579341159920,6866585483975188299,1104872163389222396,378358]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w263,w28,w5,w3,w1,w19,w65,w113],[w28,w5,w3,w218,w1,w19,w65,w113],[w28,w5,w12,w3,w1,w19,w65,w113],[w28,w13,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 258 [9430357072897176079,17586217693381643441,14667626943202788893,1099938364169112348,4844943080764346189,5093362749225552692,13027730445558564276,2374720560959706300,2374559132598579727,13029982220536037215,16482253570452010196,3313722285857426610,2376388691875782440,14635796699272843149,13597637069475893023,3732108890578138300,3819144004126376011,14684887153464519467,18031476903100419923,12830510082572632877,16212412808116781292,2374469164012981133,2160809401501135375,9430479668589087592,13989091622120311621,3732092295062994947,2440736304222304543,7070076515870973430,1065981960815094475,13321102206730288308,18383636279992634556,12867339522663849862,17055382211470827772,13223096047321492976,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w28,w5,w35,w3,w1,w19,w65,w113],[w28,w5,w3,w1,w19,w253,w65,w113],[w28,w168,w5,w3,w1,w19,w65,w113],[w28,w41,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 287 [12700279870132538129,4413795981343116624,6205384920840401951,17586297836357264565,18401462837969174848,15327078304088541984,2273628740403655864,1102049562370097615,5442633107157000442,8277400885710299723,12052970691570171981,4980789824070878368,13903376338932669940,5353274922898238479,18209112966232818634,1120602750838623008,4740161692788187390,334013305657773852,14363105868665496992,15501233764549705734,12874280903242800986,1090148962875682293,17932788225157647538,4766484263864114417,12989784993563624388,4627716640562607284,9365269832103906048,17843095650666935951,4921214258978406379,10181314718404317131,17435924365377933131,8066497452071394379,4949880368130208952,5174125118524]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w28,w5,w138,w3,w1,w19,w65],[w118,w28,w5,w3,w1,w19,w65],[w28,w5,w3,w48,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 250 [17433576953724402959,2301617654495473420,11596835027410809039,2895234276021358839,18167333953880518345,1147558060931948373,14776288648838053578,17205213888304301006,17029797732310064625,2250939927674288655,9727528384809895679,2178885696320044831,6196758734102055439,3311212814499378527,16528149257355476152,18396938765350204656,2073059146006845485,15933556384805441356,14222302726544748997,17423388043371463617,17740487974964965316,8795252721461104593,9476381773144034575,215539667430215261,4349863700195192796,2260028961662033183,215362572459912701,4368759687711964190,9430323112638013487,7927162807722898383,5425430489380000479,13020798412306636747,12848571773050669876,14749653040550882484,3313104373582212595,14667415785434762216,12811818281517248015,13596947590646067708,57222758932229628]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w28,w63,w5,w3,w1,w19,w65,w113],[w28,w5,w3,w102,w1,w19,w113],[w28,w121,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 251 [11723628560223187915,3117589551556858275,17599148921986468622,17704119222053172452,13011708337418082349,17931324573691739324,2074908050808884192,1404914133526061003,13799838190355136351,15903560257999151356,273804767177944571,13321492528230166588,17722244237110733015,5201090989104507691,2284155287832018227,12894687402370660800,17442368561917796029,16994107655449197856,2377723723558021334,18175569519353978827,17302768393058901820,16210945262700650241,18209435197355560333,13789776853722937645,2247892089495560444,13454427690322821616,12357027144616884447,589396164085537780,12686394890744034251,14542623333357103932,9118996134313982417,2201663152248492767,2376975822567206571,16136947994929705487,13771753870642498946,14636976630653460732,4256330255823375]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w181,w5,w3,w1,w19,w65,w113],[w5,w3,w1,w19,w264,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 185 [12186506407241102131,16094490928778179379,17706063423515521890,12945929153787422765,13236993772031249207,14246225440923655671,10516432942943903220,5056968100982944563,2175610115665017119,2177806372961661407,792827812481380363,4292738853052297227,17478297659133594510,792645758803369768,5353815544086929891,18050954102395273951,9538985428717552,3652609662294761474,13178377693483961118,4770210018138731314,14013864707739857730,531116809407552]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w5,w3,w221,w1,w19,w65,w113],[w13,w5,w3,w102,w19,w113],[w224,w5,w35,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 218 [13423882685257547787,5425449845468507636,5472142619203018289,1288921243833795537,12731688288955400704,13106366837307945728,13236993772031249207,3593674679921871895,16802355041040281800,2157770615223793891,3678926019948372867,4485183766427317243,16093100835374563339,2158843662420538816,13897917263719227234,12685244873000566325,16090868418683797680,2158668839433139745,528251844444492130,4679322479654645835,5427915206627152203,4680382892014395871,8409717031086410609,17632912654638795595,7058465195326118445,13207714301271296814,17627897520901012596,79044449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w224,w5,w3,w1,w19,w65,w113],[w168,w5,w35,w1,w19,w65,w113],[w5,w35,w3,w43,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 297 [11802317204605892427,5416489133486225227,17344692898948383923,2304543385230211937,13026016254111365046,13204822130848805060,10605401751714283765,2189310578943898639,2178743929044793179,1112923605021476383,3311206427515646922,16582089098636774234,16081899019034377329,2189302797318797218,11806980864023351925,5931894165715689749,4704873936486877970,1102067666971123476,17586750821034824022,17429301443362358301,296661541420205085,4684902446472950097,296661796723008223,11736182408099444501,5404349590504167184,13753672762387641521,1977391889276422996,9358423395956490243,8182492956342471709,5766614904319865205,12686657859796815952,15060512487016038833,17418285081274359294,5914150392160]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w42,w5,w35,w3,w1,w19,w65,w113],[w42,w5,w35,w3,w19,w65,w113],[w42,w5,w3,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 235 [1225070014533530061,17590797624247652353,16134178586462605633,7788044392966066594,17379392817745367857,1249492792813973360,16126596494214041858,15083109434753359010,12804209918031499548,15121449262742839634,5436157910561857022,8462591551673893343,14777634951122837282,8585374868781657581,18104328472213042161,6274420199922989085,8280481421993662231,15071105341106533361,17436299479785938430,8092937043423088992,9358310898314509119,17806738704191467006,16407730219763842931,1958493765185494897,4572055187458571071,506950647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w95,w5,w35,w3,w1,w19,w113],[w5,w35,w1,w19,w253,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 192 [16415624901099994685,4752370915679129600,2158551408881777981,17295888635788217097,5425452922460025133,8084433512688470865,1152978065040477680,12889088859849202775,5769129217481508643,1492012339643354320,12889032840180334619,813756253828149428,5472142615336676107,17437953849868425985,822777413938932525,72463800152751825,12689737159685114670,1204344611240014337,482003088145329652,822763454517480203,107]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w5,w35,w138,w3,w1,w19,w65],[w118,w5,w35,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 226 [8279564905236842102,7642435257156111104,14288902122939311135,12689746724029598820,6917541319727493121,2264219630545355257,27223234660745724,4753058983473280539,33226142064312752,17301424875702862326,4751865089126046529,14044083109672985631,7214614923673209956,821544584520014592,33316757358106230,822486797140473355,1946030603765180086,9655719468848323328,17902017180604304235,2332970191781355603,12826452606235378096,11763362504886]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w5,w35,w3,w48,w1,w19,w65,w113],[w63,w5,w35,w3,w1,w19,w65,w113],[w5,w35,w3,w102,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 269 [1491833947809952945,3110582934129809089,1369150434336387888,17376278463939802895,2310628569697550835,15065701021538844946,1157712168605389779,4679747017012076525,15262980685418528769,1282704645038403859,2012860480895185791,229980634144838093,5697951925982523696,1274993756618772254,3313486592096854272,17428679581889650506,3313754202243706895,9430511170451341474,17419500463279025177,14640626071375813165,8897721144454602557,3310474491681943601,1858521199236101066,12682203637446847644,11109801601257222144,4412685072568359680,1428730366637446175,15109595145943719485,189210742017292]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w121,w5,w35,w3,w1,w19,w113],[w149,w5,w3,w1,w19,w65,w113],[w149,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 288 [1025976552288632381,4752374989538147584,17634605268445765181,17293825727425247789,4679592887566319917,16079352731244908875,70829297867872930,234084784577380367,16171680593780068608,17654297653611802099,72350832381696813,1430884981984517,3099351394362984971,12772072179541062320,18089670504484704117,13236293568076409851,18252063775592075223,1948863408846342924,17847584023051886619,18162919638046359488,15040913478829935491,1148688105931341791,793956105358020572,792827806173540528,7710638307448827915,12733559266851409931,16284488474578251958,792646088798178301,14042113651261505563,16072057391986476018,2166195205349299138,482078721515380491,121609331823128683,1139423259942498331,3310346596212846619,7713537998315322700,27403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w121,w5,w3,w1,w19,w253,w113],[w168,w228,w5,w3,w1,w19,w65,w113],[w228,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 259 [17501154306988946932,12716758963671045917,16089516347686419215,3310186089991244145,12321860332794277916,12042057367171234480,71504208427092831,12478911681965068035,824685682612100896,15032343757192615632,2482150946242732582,2837023848723423967,486951869201150555,15501233764511655616,2834499261639292458,2457028013080929886,3635146665976035163,2356123902825081740,8502711414140119584,14180163045999821435,2835873638739561508,6855842889586910706,13213323206055388658,2735288471323538869,17447659836327641740,3030766810071788589,6856663223079444727,17406939619056692727,17704367193371232117,16080598209515362589,411902737353482897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w168,w5,w3,w260,w1,w19,w65,w113],[w168,w41,w5,w1,w19,w65,w113],[w168,w5,w138,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 252 [2320317164967569191,14011388300211782064,14321929271983941110,16627890158178140678,7831040633269452832,3310399448471331295,13601679182175956156,3310781488458051056,2604965422430159980,16071959350230691876,792834401639268417,4905739415419138059,13767305550548611249,12685350430422601748,14042013680461159169,7450836932226192413,7261505098846488300,2441116208102164044,10575004712901672969,11598499672240423654,27223249045068022,11022165322284627483,145810682754327008,688937425033555995,17018532960175888626]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w118,w168,w5,w3,w1,w19,w65],[w168,w5,w3,w48,w1,w19,w65,w113],[w168,w63,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 247 [8279318591926199494,13146684019204712847,11598560582310431590,9655726542676167542,13117578848648326594,7401115587782533121,6967596895957945088,13164051444890869856,18429537864039969280,3110632744475210312,2662458556551016451,488289621535749826,12466082980245274882,17783266694520053612,7812626883965388317,3705455507218223839,9170226228219785906,13898867323940560707,5642802991069135670,14038528644053649999,13836965464502218774,8212066996162583254,1976049755144285357,2307744827996903106,113536108]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w168,w5,w3,w102,w1,w19,w113],[w168,w121,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 196 [16122232169442361260,15682342161866421698,12697555770675804883,4306249849390674609,14612433440007258115,2210452679387445961,3312047537839595372,1108161221074156662,12682330067624975046,63527447977390512,12514784261759310619,2102607926665663199,18206934817069270720,13465686846576707087,17486169702437059343,246639880723143725,7876795983421440015,12466784926892382674,12487687897023113936,487796486471884717,2159583633109952192,17429117672236123526,14042031138478087213,4757701626565782543,82]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w247,w5,w3,w1,w19,w65,w113],[w121,w41,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 180 [3583319329382379520,2234898891003331248,7744796233251310504,5407797837678996475,17428942705354627916,17632076459417475969,12736041159288156973,17705936412890019504,7712044973288448129,1946874500406620336,1946030077087166640,6714287286918755504,7713321587624607563,5268631335918922507,8033875106679879311,549417158929150189,2163367051420281600,274722876056145667,15478882710874554477,5440895210886455046,9081403009555986929,2215623620872225503,7993247]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w5,w138,w3,w48,w1,w19,w65],[w63,w5,w138,w3,w1,w19,w65],[w5,w138,w3,w102,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 253 [7868073256746815,11067264992193124635,10567747058362427648,10993164410688576286,3404590418695395596,10385340186158433257,11249761590215020688,11065354805777219374,10511288901627794143,14523314923392220822,10511569809678733200,16804049070175394075,12682613645567967730,2160147683639036305,12819817525479137060,16883881760572090609,12689894753022516881,689527796162693377,12896507753425113241,10610256392101042974,13127422383228071417,13268132028067881439,11039434566027686641,233915801822364080,17942816020615924480,17986583009555128115,1948096916089945907]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w121,w5,w138,w3,w1,w19],[w118,w5,w3,w48,w1,w19,w65],[w118,w63,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 253 [17296389298265338873,4588374142833916211,70916192992179187,3314311100820883948,16167480235219872984,10417085620162342385,17418409489981187312,9837208118424799624,11466815192711505920,12803738150993862282,614949354274130049,16730453561965408896,924046621795909635,2401367889150526,9344974995715900136,9261667833031983112,14459079609486307208,12857747195639953540,18325014949631994097,16764925108815564712,2164136657296066004,9601543013923324344,12803734630134504494,4035052503240280193,12965865424083190495,612630837019654144,9687110893594745630,136]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w118,w5,w3,w102,w1,w19],[w118,w121,w5,w3,w1,w19],[w185,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 209 [18099716200762167196,9230981229612103731,17419870156858445775,4563263642757259309,3312427216539613317,17329885490407546631,121790706938285651,15194955996093775899,9285628551291551631,9793588554543780272,4577133867760059711,3310407138813116421,9225727031579365168,16167105922518315743,9259678108115217905,8408286495254459184,11867743746435294003,18104386368765737547,5502075254983882675,12962286874836798539,4076284390238596596,5412821757171891998,18194294231253835580,13631822409898945837,2174662355499302015,2158547155610892515,129863994212]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w255,w5,w3,w1,w19,w65,w113],[w5,w3,w48,w102,w19,w113],[w204,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 233 [12962254927381766773,12874982105640282930,889377343115852594,8431213838317933762,3614470730153927139,514504741215073566,1968548143522061058,4292458065255280119,13487420942709748275,3328691047515574203,356790282050761439,806994196983774415,12813549887214712035,16079253336554982651,4590289501535583698,6788018512094880435,1383674851614850255,11791324861601745095,4013728899286540595,8897762642999881807,3755426775340347585,4033194249152322316,5899495546149360095,9176961861905413563,15195017676225770931,14470873967628509970,16131393376239953656,3755422813854579857,483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w5,w256,w3,w1,w19,w65,w113],[w5,w3,w1,w19,w135,w113],[w5,w3,w152,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 318) (nx := stop_x_7) (decHints stop_P 209 [33109929425872753,10583416371966522651,4482595614052442900,12771383785672588095,18157312170575014658,1496615747176316851,80566985967060300,123006442229757211,1589510307160391139,14049277842679602741,10511299250735951347,17695451914326695743,14048996367605620674,11741943048853192031,16138981264093843935,16109643954123767474,18257470809469679330,18434042364945210669,3401241311961887701,18089303837360332282,17580115580801464879,15923988373260399522,18288978437497814479,16366908028715458432,3416312310537858549,6787540308892549874,17883517949043520223,8863333518146579757,3463072673980691214,36872328377282382]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27))) ++ ((stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30)) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)))) ++ (((stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36)) ++ (stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39))) ++ ((stop_d_8_40 ++ (stop_d_8_41 ++ stop_d_8_42)) ++ (stop_d_8_43 ++ (stop_d_8_44 ++ stop_d_8_45))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27))) (LevelN_append (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30)) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36)) (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39))) (LevelN_append (LevelN_append stop_l_8_40 (LevelN_append stop_l_8_41 stop_l_8_42)) (LevelN_append stop_l_8_43 (LevelN_append stop_l_8_44 stop_l_8_45))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 126 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w2,w5,w3,w1,w19,w65,w113],[w8,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 199 [12875895905145757882,8903388245508927922,15708396610358081903,1881926436335513999,13735752362778164219,8571695270565771191,18062261481697673036,12732162036359949032,17761928034018881713,13832792095530819377,17829743191393759410,2241451149034982279,17411442971280083699,17518751273170468657,2158102877088898849,2303581792533184491,2206968472387133939,17343555885930295344,13166185944567558219,13884791991934122767,13406103432348828868,12684934472223948448,12685244898776648448,12689743796030533856,121609744157216513,17838594345829724187,5899668361480101755,7744210827504918013]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w11,w5,w3,w1,w19,w65,w113],[w30,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 182 [11646083445661344442,12910398682631975850,5490102879881788215,11724535491277370563,12618570616679817102,14275832351549944243,12806477804312049855,7938502484248179170,18186062181301346099,16412838857514399261,13970050572827799457,17352896081802686654,17488743109232631069,12887800423215213383,3818981791564248311,13040093233317621243,3408182980830899980,9196562415049045189,5184645370125196960,15123047952320885887,3257495951892094459,16092194004470201167,16089109470670814929,3815078708013166817,5186826451782857551,5340692254518932783,5979459989754008399,3815344171358942511]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w28,w5,w3,w1,w19,w65,w113],[w5,w12,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 168 [2161568658742725370,7934762782465919822,3167705704638702047,10208151404891258719,8903048982163230587,17639561031643613295,2160296578968587398,2160568798275395502,16275989390921162702,12648070236149446879,17901561257468609783,16095652991316471581,6883462656713263864,10164308768525894911,8053839452142170591,4193763914537826520,10312727591690937115,8206663508274703603,3687095569743083327,12969020794338488755,879542559247137599,1954052180876148267,16083407786191466523,16390639136139326881,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w13,w5,w3,w1,w19,w65,w113],[w5,w35,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 209 [2173953419568718643,16083260206241493683,4013827943929952497,13890003689144070924,17622359816132362416,16363017788784055581,5899699015146479089,16357267408675353265,3594629014070800561,3705947505774759467,17365615761161401099,12564927473495077343,800505658626407087,16569219889373421323,4460249053034577087,8592839464093611039,16077271997882546167,2161430811987618603,8880269480654926847,12979369707787121695,8126599821095990239,800245569589397324,17568736465716756238,8120837711823380289,206913850274218719,16087407758411026870,17569025103020414097,206951461367701313,4414077216488898424,1055]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w5,w3,w1,w19,w253,w65,w113],[w168,w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 215 [18284362699415158795,206896769410391939,837863803338944697,1136910350629122234,13766108909603385599,482079430273970367,121609331823128683,12732432817456349211,17343391859066235649,16072057391986445169,16136677908098710274,12752905495740071025,795813325278589111,8552536562372463692,16122937219804954479,1961116555865455874,1011970723329809195,12536739330818800557,13190045807991113595,16097538188614004912,12494672987278408657,8205389160533587743,844415082225671037,15501233764729806622,17343664390858846074,18073423673248391469,16076578332478488877,16117554524131016049,15552932812521698578,30596231674]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w41,w5,w3,w1,w19,w65,w113],[w5,w138,w3,w1,w19,w65],[w118,w5,w3,w1,w19,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 215 [437657354840879280,806191623845186315,12735457895421959947,13869814766404046783,795813342525567152,12731869688524114956,2157435109202046977,17347144308652818430,16131064824093207821,17357066525363539664,49734033104171053,121790819977923339,8001491018832723311,1006293790926237885,15050991531858124781,17429156434747519166,1984945600881953579,9358441671374790427,18167296534194911985,13393921623946641345,12613228155251044529,17527941563348676795,16083464471458028348,2248408091144092178,13971515225924694252,12734068653711212768,2241415596327529456,2242544112453361149,12732156907446096893,12759505933708423345,13920051677909242864,14849176473024966427,15876302764123225549,1086176011982643679]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w5,w3,w48,w1,w19,w65,w113],[w63,w5,w3,w1,w19,w65,w113],[w5,w3,w102,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 226 [11759893813696511903,15122839246500670963,9880320278172081663,4075663081677058531,2173887398309727027,17429804812172636367,13552140149708803976,13813445724520264369,5490102880880032575,3594632394747688131,3709310173528110287,5636412893871180019,3678089815399545402,12912350865800703475,4013828749244708791,1962426784237798156,16077335216650313499,2158334589559238881,5740113219938280373,3310627324544869050,13335967346123283249,14856023534784719089,12176131623961616179,1998765843645004431,17429691004081830845,13669264727102791197,2158036425188827087,3394378409738096543,16225906297472626171,2512862886045100827,3413213177082865589,768795999483]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w121,w5,w3,w1,w19,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 126) (nx := stop_x_8) (decHints stop_P 49 [17431095426354753147,1129060692455582493,13110505916558342832,67570739311195866,5849607480782368243,11357428646271193823,3463039480374432479,493665150810664975]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ stop_d_9_7)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 stop_l_9_7)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w5,w3,w1,w19,w65,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 59 [18026678335008907359,11586349723532327608,17797538718011619916,17348410841599901087,3106341077562182888,18157153790647776895,10317459959732440107,545017471221967]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6338912717477253888
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 42) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127651__k13

theorem PEqualNP.Outside.V_meta_127651__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6338912717477253888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6338912717477253888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127651__k13.upper, PEqualNP.Outside.V_meta_127651__k13.lower⟩
