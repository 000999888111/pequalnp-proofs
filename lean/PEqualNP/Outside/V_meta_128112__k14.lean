import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128112__k14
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
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xfcfcfcfcfcfcfcfc
def w6 : Nat := 0xffffffff00000000
def w7 : Nat := 0xf000f000f000f00
def w8 : Nat := 0xff000000ff0000
def w9 : Nat := 0xeeeeeeeeeeeeeeee
def w10 : Nat := 0xaaaaaaaa88888888
def w11 : Nat := 0xa0a0a0a0a0a0a0a
def w12 : Nat := 0xfcfcfcfc00000000
def w13 : Nat := 0x3300330033003300
def w14 : Nat := 0xfff0fff0fff0fff0
def w15 : Nat := 0x2222222222222222
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0x5050505050505050
def w18 : Nat := 0xffffccccffffcccc
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0xfafafafafafafafa
def w21 : Nat := 0xa0a0a0a08080808
def w22 : Nat := 0xfc00fc00fc00fc
def w23 : Nat := 0xf0f00000f0f0000
def w24 : Nat := 0x3333000033330000
def w25 : Nat := 0xfc00fcfcfc00fcfc
def w26 : Nat := 0xaa00aa00aa00aa00
def w27 : Nat := 0xa0a0a0a0a0a0a0a0
def w28 : Nat := 0xcececececececece
def w29 : Nat := 0xa8a8a8a8a8a8a8a8
def w30 : Nat := 0xfc00fc00fc00fc00
def w31 : Nat := 0x3030000ffff0000
def w32 : Nat := 0x5500550055005500
def w33 : Nat := 0xffffffffcccccccc
def w34 : Nat := 0xfcfc0000fcfc0000
def w35 : Nat := 0xcc00cc00cc00cc00
def w36 : Nat := 0xccffccccccffcccc
def w37 : Nat := 0xaaaa8888aaaa8888
def w38 : Nat := 0xaaaaaaaaa8a8a8a8
def w39 : Nat := 0xaaa0aaa0aaa0aaa0
def w40 : Nat := 0x5555000055550000
def w41 : Nat := 0xfcfffcfc00ff0000
def w42 : Nat := 0xf000f000f000f000
def w43 : Nat := 0xcc00cc00cc00cc
def w44 : Nat := 0x5555444455554444
def w45 : Nat := 0xffccffccffccffcc
def w46 : Nat := 0xe0e0e0e0e0e0e0e
def w47 : Nat := 0xeeee0000eeee
def w48 : Nat := 0xeeee0000eeee0000
def w49 : Nat := 0xfcfffcfcfcfffcfc
def w50 : Nat := 0xffffff00ffffff00
def w51 : Nat := 0xfffcfffcff00ff00
def w52 : Nat := 0xa8a8a8a888888888
def w53 : Nat := 0xffffffff00ff0000
def w54 : Nat := 0x303030300000000
def w55 : Nat := 0xc0c0c0c0c0c0c0c0
def w56 : Nat := 0xafaaafaaafaaafaa
def w57 : Nat := 0xff00ff00000000
def w58 : Nat := 0xfffffffffcfcfcfc
def w59 : Nat := 0x3030303fcfcfcfc
def w60 : Nat := 0xecececececececec
def w61 : Nat := 0xcfcccfcccfcccfcc
def w62 : Nat := 0xffffeeeeffffeeee
def w63 : Nat := 0x30f030f030f030f0
def w64 : Nat := 0xa0aaa0aaa0aaa0aa
def w65 : Nat := 0xff000000ff000000
def w66 : Nat := 0xf0fff0f0f0fff0f0
def w67 : Nat := 0xffff0f00ffff0f00
def w68 : Nat := 0xfffcfffcfffcfffc
def w69 : Nat := 0xfcfcfcfcfc00fc00
def w70 : Nat := 0x5544554455445544
def w71 : Nat := 0xaa00aa00aa00aa
def w72 : Nat := 0x3232323232323232
def w73 : Nat := 0x3333333300000000
def w74 : Nat := 0xff00ffff00000000
def w75 : Nat := 0xbabababababababa
def w76 : Nat := 0xf0c0f0c0f0c0f0c0
def w77 : Nat := 0xeeaaeeaaeeaaeeaa
def w78 : Nat := 0xfa00fa00fa00fa00
def w79 : Nat := 0x5f005f005f005f00
def w80 : Nat := 0xff000000ff00
def w81 : Nat := 0xfcfcfcfc
def w82 : Nat := 0x1111000011110000
def w83 : Nat := 0xcf00cf00cf00cf00
def w84 : Nat := 0xddccddccddccddcc
def w85 : Nat := 0x8888888888888888
def w86 : Nat := 0xff00ff00fc00fc
def w87 : Nat := 0xaaa0aaa088808880
def w88 : Nat := 0xee00ee00ee00ee00
def w89 : Nat := 0xc0c0c0c0c0c0c0c
def w90 : Nat := 0xe0e0e0e0e0e0e0e0
def w91 : Nat := 0xfffff0f0fffff0f0
def w92 : Nat := 0xaaaa0000aaaa
def w93 : Nat := 0xf0ff0000f0ff0000
def w94 : Nat := 0xddddccccddddcccc
def w95 : Nat := 0xaaaaaaaa00000000
def w96 : Nat := 0xfcccfcccfcccfccc
def w97 : Nat := 0xfaaafaaafaaafaaa
def w98 : Nat := 0xa0f0a0f0a0f0a0f0
def w99 : Nat := 0xf0f0c0c0f0f0c0c
def w100 : Nat := 0xcccc0000cccc0000
def w101 : Nat := 0xfefefefefefefefe
def w102 : Nat := 0x3333222233332222
def w103 : Nat := 0xefefeeeeefefeeee
def w104 : Nat := 0xf0ffe0eef0ffe0ee
def w105 : Nat := 0xfc00fc00fcfcfcfc
def w106 : Nat := 0x3330333033303330
def w107 : Nat := 0x202020202020202
def w108 : Nat := 0x44cc44cc44cc44cc
def w109 : Nat := 0xaaaaaa00aaaaaa00
def w110 : Nat := 0xaaa8aaa8aaa8aaa8
def w111 : Nat := 0xa8aaa8a8a8aaa8a8
def w112 : Nat := 0xa8a8a8a8aaaaaaaa
def w113 : Nat := 0xaaaa0000aaaa0000
def w114 : Nat := 0xffff0a0affff0a0a
def w115 : Nat := 0x1111eeee1111eeee
def w116 : Nat := 0x300030003000300
def w117 : Nat := 0x202020200000000
def w118 : Nat := 0x1100110011001100
def w119 : Nat := 0x4c4c4c4c4c4c4c4c
def w120 : Nat := 0xcfcfcccccfcfcccc
def w121 : Nat := 0xafafaaaaafafaaaa
def w122 : Nat := 0xfcfc0000fcfc
def w123 : Nat := 0xa0a08080a0a0808
def w124 : Nat := 0x303000003030000
def w125 : Nat := 0xaa02aa02aa02aa02
def w126 : Nat := 0x3000300030003000
def w127 : Nat := 0x5000500050005000
def w128 : Nat := 0x1010101010101010
def w129 : Nat := 0xa2a2a2a2a2a2a2a2
def w130 : Nat := 0xeeeecccceeeecccc
def w131 : Nat := 0xf5f50000f5f50000
def w132 : Nat := 0xfcfcfc00fcfcfc00
def w133 : Nat := 0x2220222022202220
def w134 : Nat := 0xf0f0f0f00000000
def w135 : Nat := 0xf0fcf0fcf0fcf0fc
def w136 : Nat := 0xffff0000fcfc0000
def w137 : Nat := 0xfffffcfcffff0000
def w138 : Nat := 0xeecceecceecceecc
def w139 : Nat := 0xdd00dd00dd00dd00
def w140 : Nat := 0xf030f030f030f030
def w141 : Nat := 0xaaeeaaeeaaeeaaee
def w142 : Nat := 0xf500f500f500f500
def w143 : Nat := 0x3200320032003200
def w144 : Nat := 0x1300130013001300
def w145 : Nat := 0x5040504050405040
def w146 : Nat := 0x1050105010501050
def w147 : Nat := 0xf0f0a0a0f0f0a0a
def w148 : Nat := 0xf0ffc0ccf0ffc0cc
def w149 : Nat := 0xffffcfccffffcfcc
def w150 : Nat := 0xe0eee0eee0eee0ee
def w151 : Nat := 0xcece0000cece
def w152 : Nat := 0x3f3300003f330000
def w153 : Nat := 0xf0f0f000f0f0f00
def w154 : Nat := 0x3333330033333300
def w155 : Nat := 0xffffffffff00ff00
def w156 : Nat := 0xf3f3f3f3f0f0f0f0
def w157 : Nat := 0xaa00aaaaaa00aaaa
def w158 : Nat := 0x3030300ffffff00
def w159 : Nat := 0x2200220022002200
def w160 : Nat := 0x7700770077007700
def w161 : Nat := 0xbbbbaaaabbbbaaaa
def w162 : Nat := 0x2323222223232222
def w163 : Nat := 0xefeeefeeefeeefee
def w164 : Nat := 0xf5f5f4f4f5f5f4f4
def w165 : Nat := 0xf0f0e0e0f0f0e0e
def w166 : Nat := 0xffffceceffffcece
def w167 : Nat := 0x1100ff001100ff00
def w168 : Nat := 0xc0ccc0ccc0ccc0cc
def w169 : Nat := 0xcfcc0f00cfcc0f00
def w170 : Nat := 0xf0f0fff0f0f0fff0
def w171 : Nat := 0xfff00000fff00000
def w172 : Nat := 0xff00cc00ff00cc00
def w173 : Nat := 0xfcfc00fcfcfc00fc
def w174 : Nat := 0x303030003030300
def w175 : Nat := 0xa8a8aaaaa8a8aaaa
def w176 : Nat := 0xa8aaa8aaa8aaa8aa
def w177 : Nat := 0xff00fc00ff00fc00
def w178 : Nat := 0xfffc0000fffc0000
def w179 : Nat := 0x2aa020202aa0202
def w180 : Nat := 0xfffffffff0f0f0f0
def w181 : Nat := 0xccffccffcccccccc
def w182 : Nat := 0xff33ff33ff00ff00
def w183 : Nat := 0xaa00aaaa00000000
def w184 : Nat := 0xa000a0a0a000a0a
def w185 : Nat := 0x2200222222002222
def w186 : Nat := 0xffff000000000000
def w187 : Nat := 0x8a8a8a8a8a8a8a8a
def w188 : Nat := 0xffaaffaaffaaffaa
def w189 : Nat := 0xfcf0fcf0fcf0fcf0
def w190 : Nat := 0xeee0eee0eee0eee
def w191 : Nat := 0xace0ace0ace0ace
def w192 : Nat := 0x7530753075307530
def w193 : Nat := 0xec00ec00ec00ec00
def w194 : Nat := 0xfffffcfcfffffcfc
def w195 : Nat := 0x5555505055555050
def w196 : Nat := 0xf3f3f0f0f3f3f0f0
def w197 : Nat := 0xcccceeeecccceeee
def w198 : Nat := 0x5500ff005500ff00
def w199 : Nat := 0xffff2222ffff2222
def w200 : Nat := 0xe0e0eeeee0e0eeee
def w201 : Nat := 0x4545444445454444
def w202 : Nat := 0xf0ffa0aaf0ffa0aa
def w203 : Nat := 0xfcffccccfcffcccc
def w204 : Nat := 0xfaffaaaafaffaaaa
def w205 : Nat := 0xcfcc0000cfcc
def w206 : Nat := 0xafafaeaeafafaeae
def w207 : Nat := 0xf5f5c4c4f5f5c4c4
def w208 : Nat := 0x5555aaaa5555aaaa
def w209 : Nat := 0xfdfdccccfdfdcccc
def w210 : Nat := 0x3333020233330202
def w211 : Nat := 0x8800880088008800
def w212 : Nat := 0x3f003f003f003f00
def w213 : Nat := 0x3300ff003300ff00
def w214 : Nat := 0xf0000000f000000
def w215 : Nat := 0x3300000033000000
def w216 : Nat := 0xcc00ff00cc00ff00
def w217 : Nat := 0x300ff000300ff00
def w218 : Nat := 0x3ff000003ff0000
def w219 : Nat := 0xfff0fff000000000
def w220 : Nat := 0xf0f0f0f0c0c0c0c
def w221 : Nat := 0xfcfffcfffcfcfcfc
def w222 : Nat := 0xfc00fc00000000
def w223 : Nat := 0xfff0fff0ccc0ccc0
def w224 : Nat := 0xaa00aa00880088
def w225 : Nat := 0x2222222200000000
def w226 : Nat := 0xff03ff03ff00ff00
def w227 : Nat := 0xfffcfffc00000000
def w228 : Nat := 0xff00fffffc00fcfc
def w229 : Nat := 0x2222222220202020
def w230 : Nat := 0x2020202aaaaaaaa
def w231 : Nat := 0x2020202a8a8a8a8
def w232 : Nat := 0xeeeeeeeecccccccc
def w233 : Nat := 0x88aa88aa88aa88aa
def w234 : Nat := 0x50f050f050f050f0
def w235 : Nat := 0x7500750075007500
def w236 : Nat := 0x4444444444444444
def w237 : Nat := 0xf0c0f0c0f0c0f0c
def w238 : Nat := 0x22aa22aa22aa22aa
def w239 : Nat := 0x7070707070707070
def w240 : Nat := 0x3333303033333030
def w241 : Nat := 0xaaaaa0a0aaaaa0a0
def w242 : Nat := 0x5454545454545454
def w243 : Nat := 0xf5f5f0f0f5f5f0f0
def w244 : Nat := 0xffffa0aaffffa0aa
def w245 : Nat := 0x505040405050404
def w246 : Nat := 0x5500770055007700
def w247 : Nat := 0x3131000031310000
def w248 : Nat := 0xcece0000cece0000
def w249 : Nat := 0xefee0f00efee0f00
def w250 : Nat := 0xf0f00000f0f00000
def w251 : Nat := 0xc0c0f0f0c0c0f0f0
def w252 : Nat := 0xccccffccccccffcc
def w253 : Nat := 0xaaa00000aaa00000
def w254 : Nat := 0xaa008800aa008800
def w255 : Nat := 0xaaaaa8a8aaaaa8a8
def w256 : Nat := 0xa8a8a8aaa8a8a8aa
def w257 : Nat := 0x303030303000300
def w258 : Nat := 0x88aa888888aa8888
def w259 : Nat := 0xfafafafaf8f8f8f8
def w260 : Nat := 0xff00ff00fffcfffc
def w261 : Nat := 0xaaaaaaaa02020202
def w262 : Nat := 0xa8aaa8aaa8a8a8a8
def w263 : Nat := 0xaa22aa22aa22aa22
def w264 : Nat := 0xfcfcfcfc00fc0000
def w265 : Nat := 0xeecceeeecccccccc
def w266 : Nat := 0xfdfdfdfd00000000

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1302123111085380114
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 5208492444341520456
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12876550765177647794
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,4,5,7],[0,2,3,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8246779703540740722
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7422608395875804930
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17294086455919964160,3,[0,1],false) := mkSlice (w := 12) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(17294086455919964160,3,[0,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,8,9,10,13,14],[0,2,3,4,5,6,7,11,12,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4,10,5,7,11,8,6,9,19,13,12,14],[16,20,23,27,24,22,15,25,21,26,28,29,31,17,18,30]]
def s6_d_2 : List (List Nat) := [[w15,w19,w235],[w15,0xba30ba30ba30ba30,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w15,w19,w32,w3],[w15,w19,w187,w3],[w15,w19,w26,w3],[w15,w19,w75,w3],[w15,w13,w32,w2],[w15,w75,w2,w3],[w19,w235,w1,w0],[w19,w1,w84,w3],[w234,w32,w1,w0],[w235,w1,w0,w2],[w1,0xba30ba30ba30ba30,w0,w3],[w1,w0,0xdcfcdcfcdcfcdcfc,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [0x4343]) s6_cfg (s6_l_2) s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w118,w1,w0,w2,w3],[w159,w1,w0,w2,w3],[w15,w19,w1,w2,w3],[w15,w19,w1,w3],[w15,w13,w1,w2,w3],[w15,w32,w0,w2,w3],[w15,w26,w0,w2,w3],[w15,w1,w9,w2,w3],[w19,w32,w1,w0,w3],[w19,w187,w1,w0,w3],[w19,w26,w1,w0,w3],[w19,w1,w75,w0,w3],[w19,w1,w0,w83,w3],[w13,w32,w1,w0,w2],[w234,w26,w1,w0,w3],[w234,w1,w0,w3],[w32,w26,w1,w0,w2],[w32,w0,w9,w2,w3],[w233,w1,w0,w2,w3],[w187,w1,w0,w2,w3],[w26,w0,w9,w2,w3],[w1,w75,w0,w2,w3],[w1,0xbbaabbaabbaabbaa,w0,w2,w3],[w1,w0,0xdcdcdcdcdcdcdcdc,w2,w3],[w1,w0,w139,w2,w3],[w1,w0,w84,w2,w3],[w1,w0,w60,w2,w3],[w1,w0,w88,w2,w3],[w1,w0,w138,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 70 [0x370364a110090020,0xb40b001231506007,0xb00800710e01a622,0x10923b01e1808024,0x202002502020]) s6_cfg (s6_l_3) s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 29 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w15,w1,w0,w2,w3],[w19,w1,w0,w2,w3],[w19,w1,w0,w3],[w13,w1,w0,w2,w3],[w17,w1,w0,w2,w3],[w32,w1,w0,w2,w3],[w27,w1,w0,w2,w3],[w26,w1,w0,w2,w3],[w1,w0,w9,w2,w3],[w1,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 29) (nx := s6_x_4) (decHints s6_P 172 [0x1518b00420021511,0xb29b271a60e190b1,0x22002611e00e12a,0xbb0020e03b24b26e,0xcb41e18002b1a1e1,0x1e05b070e13e0db3,0xe00e212eb12e011,0xe013fb11e020e022,0x81e01b0096b01b1,0x3e00e2120c11e05b,0xc2e0141c10e02202,0x1b2e00b7b01b3c02,0x1516b7b0e15112b0,0x6e01e13004c20021,0x8e01]) s6_cfg (s6_l_4) s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 10 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 10) (nx := s6_x_5) (decHints s6_P 24 [0xb0190057000b1381,0x1e0a0016403]) s6_cfg (s6_l_5) s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 3906369333256140342
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x2e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 2523743150452122374
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(361700864190383365,3,[1,3],false),(4222189076152335,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,8,9,13],[0,3,4,5,6,7,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,6,3,8,7,4,5]]
def s9_d_3 : List (List Nat) := [[0xf0e0f0e0f0e0f0e,w1,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[0xee00ee00ee00ee,w1,w0,w2,w3],[0x3322332233223322,w1,w0,w2,w3],[w70,w1,w0,w2,w3],[w1,w0,w2,w3,0xffeeffeeffeeffee],[w1,w0,w2,w188,w45],[w0,w9,w2,w3,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 7 [0x220e1040]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w1,w0,w9,w2,w3],[w1,w0,w2,w5,w3],[w1,w0,w2,w3,w188],[w1,w0,w2,w3,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 45 [0x24324e05000e10e0,0x24e053e213e217e0,0x30265e07131260e,0x17e20e18]) s9_cfg (s9_l_4) s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 4 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 4) (nx := s9_x_5) (decHints s9_P 18 [0x3221722082e01040,0x2e21]) s9_cfg (s9_l_5) s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1446803456761533460
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x1e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 5063812098665367110
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x1e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1388818726782374726
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(361700864190383365,3,[1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,6,8,9,12],[0,3,4,5,7,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1]]
def s12_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 7 [0x5e200e100fe0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1315071157585580608
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (5787213827046133840,3,[1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3674993371882992384,3,[0,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(5787213827046133840,3,[1,3],false),(3674993371882992384,3,[0,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,9,12],[0,1,2,3,4,5,7,8,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 (Nat.pow 2 13 - 1) 3 13 (Nat.pow 2 13) (mkRep 13 3) (Nat.pow 2 39 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,0,3,4,8,7,2,6,28,5,37,29,39,38,49,40],[42,48,50,67,56,86,15,20,22,23,30,32,52,51,76,92],[18,10,11,45,58,60,9,17,80,21,53,63,57,59,73,31],[78,47,41,81,55,54,19,79,24,27,69,66,87,85,16,84],[34,33,68,61,12,14,13,43,25,35,74,65,91,88,89,64],[90,113,96,110,112,111,44,75,46,62,70,72,82,83,77,100],[97,107,102,104,101,119,118,122,116,26,36,71,94,106,123,215],[140,210,178,95,121,93,99,105,98,103,143,164,117,127,133,125],[120,124,137,157,183,208,193,126,156,194,128,135,172,197,141,139],[168,179,129,132,134,130,131,158,165,144,147,114,108,149,151,174],[160,212,155,109,159,217,171,173,185,190,219,214,202,209,196,115],[200,163,201,177,198,191,186,167,153,169,175,181,142,138,161,146],[145,150,148,182,188,152,189,162,166,176,192,180,187,184,203,205],[154,195,206,170,199,207,204,136,211,213,216,218]]
def s13_d_2 : List (List Nat) := [[w191,w13,w17],[w190,w13,w17],[w13,w17,w192],[w13,w98,w75],[w13,w90,w97],[w17,w83,w84],[w17,w88,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 7 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w43,w11,w13,w17],[w43,w144,w1,w2],[w43,w143,w1,w2],[0xec00ec00ec00ec,w144,w1,w2],[0x4cc04cc04cc04cc,w143,w1,w2],[w11,w146,w0,w3],[w11,w145,w0,w3],[0xa2a0a2a0a2a0a2a,w145,w0,w3],[w191,w13,w1,w2],[w191,w17,w0,w3],[0xe0a0e0a0e0a0e0a,w146,w0,w3],[w190,w13,w1,w2],[w190,w17,w0,w3],[w146,0x8a0a8a0a8a0a8a0a,w0,w3],[0x10f010f010f010f0,w1,w60,w3],[w144,0x80cc80cc80cc80cc,w1,w2],[0x1f001f001f001f00,w0,w77,w2],[w19,0x32fa32fa32fa32fa,w1,w3],[w19,w13,w17,w32],[w19,w13,w98,w1],[w19,w17,w84,w3],[w63,w72,w1,w3],[w63,w79,w1,w0],[w63,w1,0xba00ba00ba00ba00,w0],[w63,w1,w0,0xdf00df00df00df00],[w63,w1,w0,w78],[w63,w1,w60,w3],[0x3100310031003100,w17,w0,w3],[w143,w1,w2,0xff32ff32ff32ff32],[0x3222322232223222,w1,w76,w3],[w72,w70,w2,w3],[w72,w1,w76,w3],[w72,0xaabaaabaaabaaaba,w2,w3],[w72,w77,w2,w3],[w72,0xefaaefaaefaaefaa,w2,w3],[w13,0x5010501050105010,w1,w2],[w13,w17,w1,w140],[w13,w17,w141,w2],[w13,w17,w0,w142],[w13,w17,w28,w3],[w13,w17,w9,w42],[w13,w32,w75,w2],[w13,w192,w1,w2],[w13,w27,w141,w2],[w13,0xa0e0a0e0a0e0a0e0,w1,w2],[w13,0xa0eca0eca0eca0ec,w1,w2],[w13,w1,w90,w42],[w13,w1,w140,w20],[w13,w1,w2,0xfa32fa32fa32fa32],[w13,w1,w2,0xfabafabafabafaba],[w13,w9,w2,w97],[w145,w0,0xf5f4f5f4f5f4f5f4,w3],[w17,w32,w0,w83],[w17,w192,w0,w3],[w17,w35,w28,w3],[w17,w0,0xce00ce00ce00ce00,w3],[w17,w0,0xce0ace0ace0ace0a,w3],[w17,w0,w88,w42],[w17,w0,w142,w45],[w17,w0,0xf5c4f5c4f5c4f5c4,w3],[w17,w0,0xfdccfdccfdccfdcc,w3],[w17,w9,w96,w3],[0x5444544454445444,w0,w2,w78],[w32,0x5f4c5f4c5f4c5f4c,w0,w2],[w70,w79,w0,w2],[w70,w0,w2,w78],[w70,0xcdcccdcccdcccdcc,w2,w3],[w70,w60,w2,w3],[w70,0xecfcecfcecfcecfc,w2,w3],[w79,w1,0xb0f0b0f0b0f0b0f0,w0],[w79,w1,w0,0xd0c0d0c0d0c0d0c0],[w79,w1,w0,w76],[w79,w0,w77,w2],[w98,w75,w0,w3],[w98,w0,w97,w3],[w1,w0,w42,0xfac8fac8fac8fac8],[w1,w0,w76,w78],[w1,w83,w84,w2],[w1,w83,w2,w96],[w1,w84,w88,w2],[w1,0xeccceccceccceccc,w76,w3],[w1,w60,w76,w3],[w1,w60,0xf0e0f0e0f0e0f0e0,w3],[w1,w88,w2,w96],[w75,w0,w90,w3],[w0,w90,w97,w3],[w0,0xeaaaeaaaeaaaeaaa,w2,w78],[w0,w77,w2,w78],[w0,w77,w2,0xfe00fe00fe00fe00],[0xeca0eca0eca0eca0,w9,w2,w3],[w60,w77,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 7) (nx := s13_x_2) (decHints s13_P 30 [0x70039205903220e6,0x745941141135700]) s13_cfg (s13_l_2) s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3 : 91 = s13_d_3.length := by decide +kernel
def s13_d_4_0 : List (List Nat) := [[0x32003200320032,w72,w1,w2,w3],[w43,w11,w13,w1,w2],[w43,w11,w17,w0,w3],[w43,w72,w1,w2,w3],[w43,w13,w17,w1,w2],[w43,w13,w27,w1,w2],[w43,w13,w1,w2,w20],[w43,w79,w1,w0,w2],[w43,w1,w0,w2,w78],[w43,w1,w60,w2,w3],[0xec00ec00ec00ec,w1,w60,w2,w3],[0x4cc04cc04cc04cc,w1,w0,w2,w78],[0x504050405040504,w70,w0,w2,w3],[w11,w63,w1,w0,w3],[w11,w13,w17,w0,w3],[w11,w17,w35,w0,w3],[w11,w17,w0,w3,w45],[w11,w70,w0,w2,w3],[w11,w1,w0,w76,w3],[w11,w0,w77,w2,w3],[0xa2a0a2a0a2a0a2a,w1,w0,w76,w3],[w191,w1,w0,w2,w3],[0xafa0afa0afa0afa,w1,w0,w42,w3],[0xe0a0e0a0e0a0e0a,w0,w77,w2,w3],[w190,w1,w0,w2,w3],[0xfcc0fcc0fcc0fcc,w1,w0,w42,w2],[0x1000100010001000,w1,w0,w2,w3],[w128,w13,w1,w2,w3],[w128,w1,w35,w2,w3],[w128,w1,w0,w90,w3],[w128,w75,w0,w2,w3],[w146,w63,w1,w0,w3],[w146,w1,w0,w2,w3],[w146,w0,w77,w2,w3],[0x10f010f010f010f0,w1,w0,w2,w3],[w118,w17,w0,w2,w3],[w118,w27,w0,w2,w3],[w118,w1,w0,w88,w2],[w118,w1,w84,w2,w3],[w144,w79,w1,w0,w2],[w144,w1,w0,w2,w3],[w144,w1,w60,w2,w3],[0x1f001f001f001f00,w1,w0,w2,w3],[0x2030203020302030,w1,w0,w2,w3],[0x20a020a020a020a0,w63,w1,w0,w3],[0x22ee22ee22ee22ee,w1,w9,w2,w3],[w126,w17,w1,w0,w3],[w126,w1,w0,w83,w2],[w126,w1,w0,w20,w3],[w126,w1,w2,w96,w3],[w19,w13,w17,w1,w3],[w19,w13,w32,w1,w2],[w19,w13,w1,w83,w2],[w19,w13,w1,w42,w2],[w19,w13,w1,w20,w3],[w19,w17,w32,w0,w3],[w19,w17,w1,w35,w3],[w19,w17,w75,w0,w3],[w19,w17,w0,w9,w3],[w19,w98,w1,w0,w3],[w19,w1,0xcacacacacacacaca,w0,w3],[w19,w1,w35,w20,w3],[w19,w1,w0,w90,w3],[w19,w1,w84,w2,w3],[w19,w1,w2,0xfc30fc30fc30fc30,w3],[w19,w1,w2,w96,w3],[w63,w17,w1,w0,w3],[w63,0x8a0a8a0a8a0a8a0a,w1,w0,w3],[w63,w27,w1,w0,w3],[w63,w1,0xbafabafabafabafa,w0,w3],[w63,w1,w0,w20,w3],[0x3100310031003100,w1,w0,w2,w3],[w143,w72,w1,w2,w3],[w143,w1,w0,w2,w78],[w143,w1,w0,w2,w3],[0x3222322232223222,w1,w0,w2,w3],[w72,w13,w1,w2,w3],[w72,w1,w35,w2,w3],[w72,w1,0xcd00cd00cd00cd00,w2,w3],[w72,w1,w2,w3,0xff32ff32ff32ff32],[w72,w1,w2,w3,w45],[0x32fa32fa32fa32fa,w1,w0,w2,w3],[w13,w127,w1,w0,w2],[w13,w17,w32,w0,w2],[w13,w17,w1,w0,w42],[w13,w17,w9,w2,w3],[w13,w32,w27,w0,w2],[w13,w32,w1,w84,w2],[w13,w32,w1,w9,w2],[w13,w79,w1,w0,w2],[w13,w27,w9,w2,w3],[w13,w98,w1,w0,w2],[w13,w1,w141,w2],[w13,w1,w75,w2,w3],[w13,w1,w0,w42,w20],[w13,w1,w0,w2,w142],[w13,w1,w0,w2,w78],[w13,w1,w0,w2,w97],[w13,w1,w28,w2,w3],[w13,w1,w90,w2,w3],[w13,w1,w60,w2,w3],[w13,w1,w88,w9,w2],[w13,w1,w9,w42,w2],[w13,w1,w42,w2,w96],[w13,w1,w140,w2],[0x4500450045004500,w1,w0,w2,w3],[0x4c004c004c004c00,w79,w1,w0,w2],[0x4e4e4e4e4e4e4e4e,w0,w9,w2,w3],[w127,w98,w1,w0,w3],[w127,w1,w0,w2,w45],[w127,w0,w2,w97,w3],[0x5010501050105010,w1,w0,w2,w3],[w145,w70,w0,w2,w3],[w145,w1,w0,w76,w3],[w145,w1,w0,w2,w3],[w17,w32,w98,w0,w3],[w17,w32,w0,w42,w3],[w17,w32,w0,w2,w45],[w17,w70,w0,w2,w3],[w17,w1,w0,w83,w3],[w17,w1,w0,w42,w45],[w17,w1,w0,w140,w3],[w17,w1,w0,w76,w3],[w17,w1,w0,w96,w3],[w17,w141,w0,w2,w3],[w17,w35,w9,w2,w3],[w17,w0,w28,w3],[w17,w0,w84,w2,w3],[w17,w0,w90,w9,w3],[w17,w0,w88,w2,w3],[w17,w0,w77,w2,w3],[w17,w0,w9,w42,w3],[w17,w0,w42,w97,w3],[w17,w0,w142,w3],[0x5444544454445444,w1,w0,w2,w3],[w32,w27,w0,w2,w45],[w32,w1,0xaaccaaccaaccaacc,w0,w2],[w32,w1,w0,w83,w2],[w32,w1,w0,w88,w2],[w32,w75,w0,w2,w3],[w32,w0,w2,0xf5a0f5a0f5a0f5a0,w3],[w32,w0,w2,w97,w3],[w70,w27,w0,w2,w3],[w70,0xa0b0a0b0a0b0a0b0,w0,w2,w3],[w70,w0,w2,0xf5f4f5f4f5f4f5f4,w3],[w70,w0,w2,w20,w3],[w79,0x80cc80cc80cc80cc,w1,w0,w2],[w79,w1,w35,w0,w2],[w79,w1,w0,0xdfccdfccdfccdfcc,w2],[w79,w1,w0,w2,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 91) (nx := s13_x_3) (decHints s13_P 315 [0x617c606c60f1150f,0xb208c06d62b1ba03,0x70f79232037b03,0x9b19c64b7d0b158b,0xcbc5441480f1ac51,0xe0b0fa0f90f06c7,0x1190f5bbab00ab11,0x81092cc8d008d00,0x11dc1e0dc110e2f0,0xcbec0c0fb1f0cb0,0xf07e1cbdb0ad9d8e,0xbcd10ab0bd10ecc1,0xb0dd080bb11dc00d,0x7fb0b0edeb00d0fe,0xb11f2feb11e0f003,0xbd001160f0c11fbe,0xb0115b011cb01100,0xd1f1b8c3e0ecce05,0x1c0e04b1e0c0fa,0xb0f5b1c4e06b007d,0x1002b3ba2c4e06b,0x3c113c0003f11f0f,0xb1e1adae14bcfca0,0xd9b5e11b0e10d112,0x112d2e1db0b1d7,0xbe1f4e12da0f5b0d,0x1cd0101f0114bac0,0x3c0c0fc1f008dad,0xc00f00f1f00f00fd,0xdd1f0f1cc8b0c00f,0x13d00f1102f00f1]) s13_cfg (s13_l_3) s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[0x5f4c5f4c5f4c5f4c,w1,w0,w2,w3],[w192,w1,w0,w2,w3],[0xa080a080a080a080,w1,w0,w76,w3],[w27,w1,w0,w76,w3],[w27,w141,w0,w2,w3],[w27,w35,w9,w2,w3],[w27,w0,w84,w2,w3],[w27,w0,w88,w2,w3],[w27,w0,w77,w2,w3],[0xa0b0a0b0a0b0a0b0,w1,w0,w2,w3],[0xa0e0a0e0a0e0a0e0,w1,w0,w2,w3],[0xa0eca0eca0eca0ec,w1,w0,w2,w3],[w98,w1,w0,w42,w3],[w98,w1,w0,w2,w45],[w1,0xba00ba00ba00ba00,w0,w2,w3],[w1,0xbaaabaaabaaabaaa,w0,w2,w3],[w1,w75,w35,w2,w3],[w1,0xbafabafabafabafa,w0,w2,w3],[w1,0xc800c800c800c800,w0,w2,w78],[w1,w35,w0,w2,w78],[w1,w35,w28,w2,w3],[w1,w35,w90,w2,w3],[w1,w35,w60,w2,w3],[w1,w0,0xcd00cd00cd00cd00,w2,w3],[w1,w0,0xce00ce00ce00ce00,w2,w3],[w1,w0,0xce0ace0ace0ace0a,w2,w3],[w1,w0,w83,w42,w2],[w1,w0,w83,w20,w3],[w1,w0,0xd0c0d0c0d0c0d0c0,w2,w3],[w1,w0,0xdcccdcccdcccdccc,w2,w3],[w1,w0,0xdfccdfccdfccdfcc,w2,w3],[w1,w0,0xe000e000e000e000,w2,w3],[w1,w0,0xe0a0e0a0e0a0e0a0,w2,w3],[w1,w0,w90,w42,w3],[w1,w0,0xe0f0e0f0e0f0e0f0,w2,w3],[w1,w0,w193,w2,w3],[w1,w0,0xeca0eca0eca0eca0,w2,w3],[w1,w0,0xecfcecfcecfcecfc,w2,w3],[w1,w0,w88,w42,w2],[w1,w0,0xef00ef00ef00ef00,w2,w3],[w1,w0,0xefaaefaaefaaefaa,w2,w3],[w1,w0,w42,w20,w45],[w1,w0,w140,w20,w3],[w1,w0,w76,0xfaeafaeafaeafaea,w3],[w1,w0,w76,w20,w3],[w1,w0,w2,w142,w45],[w1,w0,w2,0xf5c4f5c4f5c4f5c4,w3],[w1,w0,w2,w78,0xfeccfeccfeccfecc],[w1,w0,w2,w78,w45],[w1,w0,w2,0xfa32fa32fa32fa32,w3],[w1,w0,w2,w97,w45],[w1,w0,w2,0xfabafabafabafaba,w3],[w1,w0,w2,0xfac8fac8fac8fac8,w3],[w1,w0,w2,0xfaeafaeafaeafaea,w3],[w1,w0,w2,0xfdccfdccfdccfdcc,w3],[w1,w0,w2,0xfeccfeccfeccfecc,w3],[w1,w0,w2,0xfeeefeeefeeefeee,w3],[w1,w0,w20,w96,w3],[w1,w84,w9,w2,w3],[w1,w193,w60,w2,w3],[w1,w60,w2,w3,w45],[w1,w60,w2,w3,0xffecffecffecffec],[w1,w9,w2,w96,w3],[w75,w0,w9,w2,w3],[w0,0xe0a0e0a0e0a0e0a0,w77,w2,w3],[w0,w77,w2,w20,w3],[w0,w77,w2,0xfefafefafefafefa,w3],[w0,w9,w2,w97,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 91) (nx := s13_x_3) (decHints s13_P 183 [0x12fb1f9d01f10e0,0x1f8c003d0022f3d0,0xf0f004c100100101,0x3c06d11d1f0e100,0xfed1121f001100e1,0x14c00e19b11ed131,0xdc09c001d001181,0x6b10f1101011e01,0x120f2d0e1011f110,0x5d4d003b032f01,0x10080f11ac05d60f,0x17b115d8b115d41f,0x132f0e012c0e10,0x8d0e011011e0e1f1,0xd1122f1fd30f114c,0x4cab020f10d140ff,0xe0f0031f0e0f5c00,0x10f1c051f]) s13_cfg (s13_l_3) s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4 : 218 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := [[w43,w11,w1,w0,w2,w3],[w43,w13,w1,w2],[w43,w17,w1,w0,w2,w3],[w43,w27,w1,w0,w2,w3],[w43,w1,w0,w2,w20,w3],[0xfa00fa00fa00fa,w1,w0,w2],[w11,w13,w1,w0,w2,w3],[w11,w17,w0,w3],[w11,w1,w35,w0,w2,w3],[w11,w1,w0,w2,w3,w45],[w237,w1,w0,w3],[w128,w19,w1,w0,w2,w3],[w128,w1,w0,w9,w2,w3],[w128,w1,w0,w2,w3],[w118,w32,w1,w0,w2,w3],[w118,w1,w0,w9,w2,w3],[w118,w1,w0,w2,w3],[w238,w0,w2,w3],[w126,w19,w1,w0,w2,w3],[w126,w1,w0,w42,w2,w3],[w126,w1,w0,w2,w3],[w19,w13,w1,w2,w3],[w19,w17,w1,w0,w3],[w19,w32,w1,w0,w2,w3],[w19,w1,w75,w0,w2,w3],[w19,w1,w35,w2,w3],[w19,w1,w0,w83,w2,w3],[w19,w1,w0,w9,w2,w3],[w19,w1,w0,w42,w2,w3],[w19,w1,w0,w2,w3],[w19,w1,w0,w20,w3],[w63,w1,w0,w2,w3],[w63,w1,w0,w3],[w72,w1,w0,w2,w3],[w72,w1,w2,w3],[w13,w17,w1,w0,w2,w3],[w13,w32,w1,w0,w2],[w13,w27,w1,w0,w2,w3],[w13,w1,w0,w42,w2],[w13,w1,w0,w2,w20,w3],[w13,w1,w9,w2,w3],[w106,w1,w2,w3],[w119,w1,w2,w3],[w127,w32,w1,w0,w2,w3],[w127,w1,w0,w42,w2,w3],[w127,w1,w0,w2,w3],[w17,w32,w0,w2,w3],[w17,w1,w35,w0,w2,w3],[w17,w1,w0,w42,w3],[w17,w1,w0,w2,w3,w45],[w17,w0,w9,w2,w3],[w32,w27,w0,w2,w3],[w32,w98,w1,w0,w2,w3],[w32,w1,w0,w84,w2,w3],[w32,w1,w0,w9,w2,w3],[w32,w1,w0,w42,w2,w3],[w32,w1,w0,w2,w3],[w32,w1,w0,w2,w45],[w70,w1,w0,w2,w3],[w70,w0,w2,w3],[0x5550555055505550,w0,w2,w3],[w79,w1,w0,w2],[w79,w1,w0,w2,w3],[w239,w1,w0,w3],[w160,w1,w0,w2],[w27,w1,w35,w0,w2,w3],[w27,w1,w0,w2,w3,w45],[w27,w0,w9,w2,w3],[w98,w1,w0,w2,w3],[w129,w0,w2,w3],[0xaa88aa88aa88aa88,w0,w2,w3],[w39,w0,w2,w3],[w1,w141,w0,w2,w3],[w1,0xaafaaafaaafaaafa,w0,w2,w3],[w1,0xb0b0b0b0b0b0b0b0,w0,w2,w3],[w1,w75,w0,w2,w3],[w1,0xc8c8c8c8c8c8c8c8,w2,w3],[w1,w35,w0,w2,w20,w3],[w1,w35,w9,w2,w3],[w1,0xcc44cc44cc44cc44,w2,w3],[w1,0xccc0ccc0ccc0ccc0,w2,w3],[w1,w0,w28,w2,w3],[w1,w0,w83,w2,w3],[w1,w0,w61,w2,w3],[w1,w0,w139,w2,w3],[w1,w0,w84,w2,w3],[w1,w0,w90,w9,w2,w3],[w1,w0,w90,w2,w3],[w1,w0,0xeaeaeaeaeaeaeaea,w2,w3],[w1,w0,w60,w2,w3],[w1,w0,w88,w9,w2,w3],[w1,w0,w88,w2,w3],[w1,w0,w77,w2,w3],[w1,w0,w138,w2,w3],[w1,w0,w9,w42,w2,w3],[w1,w0,w9,w2,w3],[w1,w0,w42,w2,w97,w3],[w1,w0,w42,w2,w96,w3],[w1,w0,w42,w2,w3],[w1,w0,w42,w2,w45],[w1,w0,w42,w20,w3],[w1,w0,w140,w2,w3],[w1,w0,0xf050f050f050f050,w3],[w1,w0,0xf0a0f0a0f0a0f0a0,w2,w3],[w1,w0,w76,w2,w3],[w1,w0,w76,w3],[w1,w0,w2,0xf300f300f300f300],[w1,w0,w2,w142,w3],[w1,w0,w2,w78],[w1,w0,w2,w78,w3],[w1,w0,w2,w97,w3],[w1,w0,w2,w20,w3,w45],[w1,w0,w2,w30,w3],[w1,w0,w2,w96,w3],[w1,w0,w2,0xff0cff0cff0cff0c],[w1,w0,w2,0xff88ff88ff88ff88],[w1,w0,w2,0xffa0ffa0ffa0ffa0],[w1,w0,0xf0faf0faf0faf0fa,w3],[w1,w0,0xf8f8f8f8f8f8f8f8,w3],[w1,w0,w189,w3],[w1,0xcceecceecceeccee,w2,w3],[w1,w60,w2,w3],[0xaeaeaeaeaeaeaeae,w0,w2,w3],[w0,w77,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 218) (nx := s13_x_4) (decHints s13_P 1306 [0x5e013f2e02310eb0,0x61f11072455e023f,0x1067f07333f11c4f,0xe4f15bc007c1d4f,0x101fe06c49077f11,0x52f0042f3d00106e,0x5f5e1f4f2e1230f,0x187f030f35ccc5e1,0x5f0bb1cc1ec015f0,0xe1cbbd15c97f0012,0xf110c41f111e007f,0x14d0e10c14d0e143,0xf000bfb1e1a7f008,0xe01b0063f004b053,0xb0e01bb7f11804b0,0xe08b6e002fe100a2,0xc7f1002c73f003b0,0xe06b7b03b0e02c18,0x11ad3e00b83f15,0x1e09dfc01c9b0e01,0x193f6b2e12d101e1,0x9c1d1e1ac101e101,0x135f62f8cd7f81c,0xfc1d180f1001f45f,0x55f00e12d0e10c11,0x9c0d1014e000ffb,0x1ad1003b4e00e1,0x3e0141f1ac3e143f,0x14e03e109d08b73f,0x1e1f1e11e00e100e,0xb0d100101e165f7b,0xe0150fe7f1000e19,0xf7e070fbb02ff1f7,0x104fe0fd60f03fd1,0x2fcd7e1f7f003c7e,0x1dc68df0f5e15d91,0xf0b016ba10118be,0xab71c20f30f10f04,0x31f0e013e01010e0,0xe051f0a3f40f0e0,0xb105b01fc020f21f,0x1521f4c11f0072f2,0x3f082f010e012e01,0x4e0c3f0ab71f40fb,0xd09b0113c17b009d,0xe010e010d3f71f45,0x51f1e010f4c1e012,0xe082f1e0e3f0b92f,0x3f12e06e1be0de1a,0x191f104f1181f11f,0xe181f0808f0191f1,0xe100102e140fa1f2,0xe114f1e1a75f101,0x101e1b2f20fa2f1d,0xcc24f185ffb0150f,0xe100e100119c70f1,0x2f4e195f1134f100,0xa1f11abc2f6b44fb,0x54f1a2f5c100d2f0,0x4e100e10164fc2f,0xe1a5f10f24fac3e1,0xc5f118f134fab5f1,0x4f10e00e1004e12b,0x1000e181f0e121f7,0x1031f1e04b00114f,0xe1053f51f3e063f0,0x3e01b2f1f3f104f2,0x1f1e013e00e104e1,0xa2f74f0e028fd5fa,0xd2f3e01012e01101,0xdf5fe5f4e0138f11,0xa0f48f06f7e054fb,0xe18e0ee100fe058f,0x4fe178f7d68f16f1,0x6f26f9e105b88f00,0xafe000fe111fbc3,0x6f0046f0198f0be1,0x66ff1f184f156f2,0x5f174fa8f00136f0,0xe186f1001e176fe,0x96f114c84f2e10e0,0x181f08cb8f01e12b,0xe104fa3fd5f80fae,0xe12e000fe15e005f,0xfd4f1e02e12e005f,0xe0161f11c8f3e0c4,0x9e14e00e11e013f4,0x3e1002e104e12e0,0x143f10c11e00e14e,0x62f00d8f8e135f2e,0x6f8e0ee183f55f11,0xd00d22f11002f11a,0xf84f001010e0b6fc,0x6f0e00e106d0e024,0xee1ae06e15e0fbc,0x2f15f1e1f4f7e18e,0x1f8f13d00e8f1e14,0xce045f093f65f62f,0xe109e10e073f03b,0xe15e00e100e1ae0,0x6e063f05e10015e0,0x1f04b0e075fc5f,0x5f010e018c1109f0,0x6f41f00fe14d3e1a,0xfb1f0094f14d92fc,0x1e15e0110e01e1d6,0xf46fde13e01e10e0,0xb0019f1e172f7c66,0xf6e01b00e3f12e05,0x4f3e053f0e0b5f96,0xf4e0e6f01bf2f119,0x29f7e085feca6f56,0xe15e00e11e050f11,0x111e01e1002e1000,0x82f0007f134f1f6f,0x6f1d6f8e2fa4f94f,0xe10e0110e00e10e,0x195f91f11e01e100,0x12e0c3f02c01101e,0xa1f17f101e17e06e,0xed6e01101c2fb4f,0x107b27f4e1010e,0xf1003e1dd71fb4f1,0xf7e033fe4f61f139,0xe06e1ce06e1be023,0x6fd2f149f1101e1d,0xf05fe0164fcb37f7,0x100fe047fdb69f59,0x3e105f1e15e002fe,0xe1052f25f3d079f0,0x1c1fb0f99f89f07f,0xc57fb6f3c0a9f0be,0x1f1e1f6f6e10d3f6,0xf32f0a4f0f3f0e19,0x12f0f5fae10b3f17,0xb9f057f137fb4f,0x7f0e1de010e08e1,0xc9f1a4f144f27f0,0xee0ee1ce02c08b0e,0xe1ae06e101fe06e1,0xe15e007fe12e000f,0xe12e000fe15e002f,0x1c0f90fe9fd9f05f,0xf0aff9f07fe003fe,0x5e0e0fd0]) s13_cfg (s13_l_4) s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5 : 124 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := [[w71,w1,w0,w2,w3],[w43,w1,w0,w2,w3],[0xf000f000f000f0,w1,w0,w2,w3],[w11,w1,w0,w2,w3],[w89,w1,w0,w2,w3],[w7,w1,w0,w2,w3],[w15,w1,w0,w2,w3],[w19,w1,w0,w2,w3],[w13,w1,w0,w2,w3],[w236,w1,w0,w2,w3],[w17,w1,w0,w2,w3],[w32,w1,w0,w2,w3],[w85,w1,w0,w2,w3],[w27,w1,w0,w2,w3],[w26,w1,w0,w2,w3],[w1,w55,w0,w2,w3],[w1,w35,w0,w2,w3],[w1,w0,w9,w2,w3],[w1,w0,w42,w2,w3],[w1,w0,w2,w20,w3],[w1,w0,w2,w5,w3],[w1,w0,w2,w3,w188],[w1,w0,w2,w3,w45],[w1,w0,w2,w3,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 124) (nx := s13_x_5) (decHints s13_P 662 [0x11e08d2e0c2f04e1,0xe14e01182f2e1a2f,0xe0f0f0e02e17e07,0x794e0e3f0e013e01,0x10e0c1f4e02ce036,0x3fe03e14e042f7e0,0x3e100e122f3e1010,0xc5e1bc8e186f0e10,0x3f2e164f6e1467c6,0x2e0d2f02e10e0110,0x8e17e010ee10016f,0xe142f111e00e120f,0xf2e103e11e01e10e,0x103e1ab10e08e152,0x2f3e11e04e10e05e,0xb0e02e1bbb0f32fe,0x110b1040f81e0dbc,0xd0f001dd110c110,0xfbeb0e0ed0100e10,0xdb3e05c0e01011e0,0x7d1b0e05b4e010e0,0x24e0eb2e02b2e0a4,0xe13e052f3e04b0,0xe14e02e101ae03c,0xd3e1bb0e101e18e0,0x1bc7e11c1e100e16,0x1a32c3bdd2e16b2e,0x30f10f9d2e01e17b,0xf1fad1e16d8c005c,0xb0e1fc10019b01e1,0xd0f110010e0116,0xe04e10101d2b002d,0xf01e101f2e154f12,0x6e12e01000f2e014,0x33f11f4e15e013e0,0xe1b2f04e1b1f01e1,0x1fcce1fd110d41f1,0x83f7e11b970f8b1e,0x5e102e19c7e100e1,0xf0e03e11e03e10e0,0xd5e02e1013e01051,0x4f013fee00e17e04,0x8b0e0dc1e0bd0104,0x1e093f18e03b6ccd,0x118e0ed5e050f60f,0x11c0e1fd12e0110,0xdc00b1e100e19b1e,0xf1e131f21f5b0e0,0xf5ccc1e0a3f4cbba,0xd3f110171f010071,0x172f116dd1f1191f,0xfb3f001d100117b1,0xfb01100dbec0047,0xe02e10e04b0092f0,0x2e15d1010c07fe10,0x17d761fcdf2f1e0f,0xe181fa1f3e172f1e,0x14d3e1009fe1501,0x100e106f1101e14e,0x6fe09c3e03e13e01,0xf1e01e12e0c3f010,0x102d2e02c7c61f70,0xce080f0ac2e002f0,0x2e062f023f2e092f,0x4e13dee10e090f01,0xf4e012f5e02e1e1f,0xe13e010c0]) s13_cfg (s13_l_5) s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 24 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 24) (nx := s13_x_6) (decHints s13_P 24 [0x90f9ecbb7c4bda0f,0xbc7dbccb0f6eb30f,0x53d0fcb6c2dd5c]) s13_cfg (s13_l_6) s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 4631459937267368006
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,6,14],[0,3,4,5,7,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s14_d_3 : List (List Nat) := [[0xee00ee00ee00ee,w1,w0,w2],[w46,w1,w0,w3],[w15,w236,w2,w3],[w1,w0,w2,0xff88ff88ff88ff88],[w1,w0,0xf8f8f8f8f8f8f8f8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 5 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w15,w1,w0,w2,w3],[w236,w1,w0,w2,w3],[w85,w1,w0,w2,w3],[w1,w0,w9,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 10 [0x5140130622]) s14_cfg (s14_l_3) s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 14 [0x3e11e01e11e04532,0x1e0]) s14_cfg (s14_l_4) s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 17144339483352428012
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,8,10,11,13,14,15],[0,1,4,9,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x7e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1302455386935345222
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,8,[0,1,2,4],false) := mkSlice (w := 8) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (5787213827046133840,3,[1,4],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (3689292520605548544,4,[0,2,3],true) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,8,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(5787213827046133840,3,[1,4],false),(6124988953138320640,4,[1,2,4],false),(217020518514230019,4,[0,3,4],false),(14355442858917939,3,[0,2,4],false),(3689292520605548544,4,[0,2,3],true),(4222189076152335,4,[0,1,4],false),(67555025218437360,4,[0,1,4],false),(17294086455919964160,4,[0,1,4],false),(16557098929935,4,[0,1,3],false),(1095216660735,4,[0,1,2],false),(18374686483949813760,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
  · exact s16_s_4
  · exact s16_s_5
  · exact s16_s_6
  · exact s16_s_7
  · exact s16_s_8
  · exact s16_s_9
  · exact s16_s_10
  · exact s16_s_11
  · exact s16_s_12
  · exact s16_s_13
  · exact s16_s_14
  · exact s16_s_15
  · exact s16_s_16
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(10,[]),(6,[]),(14,[]),(12,[]),(16,[]),(8,[]),(15,[]),(4,[]),(7,[]),(10,[(2,2,1)]),(1,[(1,0,1)]),(1,[(1,0,3)]),(0,[(2,3,0)]),(0,[]),(4,[(1,0,1)]),(1,[]),(0,[(1,0,1)]),(0,[(2,2,1)]),(1,[(1,1,3),(2,4,0)]),(13,[]),(1,[(1,1,3)]),(0,[(0,0,3)]),(0,[(2,0,1)]),(12,[(1,0,1)]),(0,[(1,0,3)]),(2,[]),(1,[(1,0,1),(1,3,4)]),(0,[(2,3,1)]),(15,[(2,0,2)]),(0,[(2,2,1),(2,0,1)]),(3,[(2,0,1),(1,0,1)]),(9,[]),(3,[(1,0,1),(1,0,3)]),(0,[(2,3,1),(1,0,4)]),(3,[(1,0,3)]),(0,[(2,2,1),(2,3,0)]),(3,[(2,0,2)]),(0,[(2,2,1),(2,3,4)]),(1,[(1,0,1),(1,0,3)]),(3,[(1,0,1),(2,0,1),(1,0,3)]),(2,[(1,0,1)]),(3,[(1,1,3)]),(3,[(0,0,3)]),(3,[(1,0,1)]),(1,[(1,0,1),(2,4,3)]),(3,[(1,0,2)]),(3,[(2,0,3)]),(3,[(1,1,3),(2,4,0)]),(1,[(1,2,3)]),(3,[]),(3,[(2,0,3),(1,1,4)]),(3,[(2,2,1),(0,1,2)]),(3,[(1,0,1),(1,3,4)]),(12,[(2,2,0)]),(3,[(2,3,1),(1,0,4)]),(3,[(2,0,1),(1,0,3)]),(3,[(1,1,2)]),(12,[(1,0,2)]),(10,[(2,2,0)]),(3,[(0,0,3),(1,1,4)]),(15,[(1,1,2)]),(3,[(2,0,1)]),(3,[(1,1,2),(1,0,3)]),(0,[(2,2,1),(1,0,4)]),(3,[(2,3,0),(1,1,3)]),(3,[(1,0,1),(2,0,3)]),(3,[(1,0,3),(2,4,1)]),(0,[(2,0,1),(2,3,0)]),(0,[(1,0,1),(2,3,0)]),(3,[(1,0,1),(2,3,0),(1,1,5)]),(0,[(2,2,1),(2,0,1),(2,3,0)]),(12,[(1,0,1),(1,0,2)]),(3,[(1,0,1),(2,3,0)]),(1,[(1,1,2)]),(1,[(1,0,3),(1,1,3)]),(3,[(1,1,2),(1,0,1),(1,0,3)]),(0,[(0,0,3),(2,2,4)]),(3,[(1,0,1),(1,2,4)]),(1,[(1,0,3),(2,4,2)]),(4,[(2,1,0)]),(3,[(1,0,1),(2,4,2)]),(0,[(2,2,1),(0,0,3)]),(1,[(1,0,1),(2,4,2)]),(1,[(1,0,1),(1,2,4)]),(3,[(2,2,3),(2,2,1)]),(3,[(2,3,0)]),(3,[(1,1,2),(2,3,0)]),(3,[(1,1,2),(2,0,3)]),(3,[(1,1,2),(0,0,3)]),(3,[(2,0,2),(1,1,4)]),(3,[(1,0,1),(2,3,4)]),(3,[(1,0,1),(2,4,3)]),(3,[(1,0,1),(0,3,4)]),(2,[(1,0,1),(1,0,3)]),(4,[(2,0,1)]),(0,[(2,2,1),(2,0,4)]),(3,[(1,1,3),(2,4,2)]),(3,[(1,1,2),(1,0,1)]),(3,[(2,0,3),(1,2,4)]),(0,[(1,0,1),(2,3,4)]),(0,[(2,2,1),(1,0,4),(2,0,1)]),(11,[(1,0,2)]),(3,[(2,3,1),(2,0,2)]),(3,[(2,3,1)]),(2,[(2,0,1)]),(3,[(2,3,1),(1,0,3)]),(3,[(2,0,2),(1,1,3)]),(3,[(2,3,0),(1,1,4)]),(1,[(1,0,3),(2,4,1)]),(0,[(2,0,1),(2,3,4)]),(0,[(0,0,3),(2,3,0)]),(0,[(1,0,1),(2,0,1)]),(2,[(2,0,1),(1,0,3)]),(1,[(1,0,2),(1,0,1)]),(0,[(2,0,1),(0,0,3)]),(0,[(0,0,3),(2,2,4),(1,0,3)]),(2,[(1,0,3)]),(1,[(1,0,2)]),(0,[(2,3,0),(1,1,4)]),(4,[(0,0,1)]),(0,[(0,0,3),(2,4,1)]),(1,[(1,1,3),(2,4,2)]),(1,[(1,1,2),(1,3,4)]),(1,[(1,2,3),(1,1,3)]),(0,[(2,2,1),(2,0,4),(2,0,1)]),(1,[(1,1,2),(1,2,3)]),(1,[(1,0,2),(1,2,3)]),(1,[(1,1,2),(2,4,3)]),(3,[(1,1,3),(2,4,0),(2,0,2)]),(3,[(1,1,2),(1,0,1),(2,0,3)]),(3,[(1,1,2),(2,0,3),(1,1,5)]),(3,[(1,1,2),(0,0,3),(1,1,5)]),(0,[(1,0,1),(0,0,3)]),(3,[(1,0,1),(1,0,3),(2,5,1)]),(3,[(2,0,2),(1,1,3),(0,2,5)]),(10,[(1,1,2)]),(3,[(0,2,3),(0,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,6,14,16,17,20,25,28],[0,3,4,5,7,8,9,10,11,12,13,15,18,19,21,22,23,24,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 138 138 (Nat.pow 2 23 - 1) 9 23 (Nat.pow 2 23) (mkRep 23 9) (Nat.pow 2 207 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,10,11,15,9,19,14,20],[13,12,16,27,24,18,32,21,26,22,17,29,30,31,39,138],[23,139,141,34,41,40,45,177,161,151,145,160,36,140,165,166],[146,159,149,150,154,157,176,178,181,163,25,167,156,148,158,147],[153,179,52,162,54,195,206,28,169,155,144,142,143,180,172,175],[170,168,171,164,186,58,194,192,38,240,247,75,152,174,188,183],[242,185,191,193,196,199,239,201,202,246,64,285,243,235,291,241],[244,257,258,261,267,270,37,33,173,273,209,222,187,224,189,225],[182,184,207,212,210,211,219,226,203,228,229,245,190,248,259,265],[293,269,298,307,35,71,72,200,216,223,221,263,68,227,205,215],[236,214,281,220,218,300,230,237,256,268,275,76,73,47,59,254],[264,271,295,198,197,266,278,282,238,286,301,232,234,233,204,208],[213,231,296,272,279,77,250,297,262,260,69,274,277,80,299,290],[70,306,49,314,315,319,381,383,53,43,44,46,50,85,101,94],[111,102,82,304,217,255,294,109,280,96,79,292,284,302,249,251],[252,100,276,283,95,287,305,303,349,81,74,105,374,388,318,312],[316,313,317,309,48,332,55,51,397,393,391]]
def s16_d_3 : List (List Nat) := [[w7,w115,w1,w5],[w7,0x1313020213130202,w44,w4],[w1,w60,w104,w4],[w1,w48,w104,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w205,w11,w56,w0,w4],[w47,w7,w82,w1,w5],[0x1100ee001100ee,w115,w1,w0,w2],[w11,w7,0x5055404450554044,w0,w4],[w11,w7,0x5455444454554444,w0,w4],[w11,w7,0x5555454455554544,w0,w4],[w11,w7,0x5f554c445f554c44,w0,w4],[w11,w7,0x5f554f445f554f44,w0,w4],[w11,w64,w0,w148,w4],[w11,w1,w0,w104,w4],[w11,0xafaa8f88afaa8f88,w0,w4,w18],[w11,w56,w0,w4,w149],[w11,w56,w0,w67,w18],[0xa0acfce0a0acfce,w7,w1,w0,w4],[w46,w1,w0,w249,w4],[w46,w1,w0,w104,w4],[w7,w115,w1,w0,w2],[w7,w210,w1,w28,w4],[w7,w102,w1,w28,w4],[w7,w44,0x5f5f4e4e5f5f4e4e,w0,w4],[w7,w1,w28,w94,w4],[w7,w1,w28,w209,w4],[w7,w1,w48,w5,w62],[w7,w48,w9,w5,w16],[0x1100ee001100ee00,w115,w1,w0,w2],[w167,w15,w9,w2,w16],[0x1110fff01110fff0,w0,w9,w2,w16],[w115,w15,w1,w2,w3],[w115,w1,w0,w2,w14],[w115,w1,w2,w5,w3],[0x1313020213130202,w44,w2,w3,w4],[0x3131cece3131cece,w1,w0,w2,w3],[0x6565666665656666,w0,w2,w3,w4],[w27,w1,w0,w104,w4],[w1,w0,w28,0xcfce0f00cfce0f00,w4],[w1,w0,w28,0xf0ffc0cef0ffc0ce,w4],[w1,w0,w90,w104,w4],[w1,w0,w48,w2,w104],[w1,w61,w148,w5,w4],[w1,w9,w249,w5,w4],[w1,w9,w104,w5,w4],[w56,0xc0cec0cec0cec0ce,w0,w28,w4],[w56,w0,w28,w4,w67],[w0,w150,w2,w204,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 19 [0xc234c7c6c4c04c33,0x37c2d27c2d2d6c4]) s16_cfg (s16_l_3) s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4 : 44 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w92,w46,w9,w5,w3,w4],[w151,w11,w7,w1,w0,w4],[w151,w7,w1,w0,w28,w4],[w151,w247,w1,w0,w2,w3],[w151,w1,w0,w2,w131,w3],[w205,w11,w7,w1,w0,w4],[w205,w1,w56,w0,w2,w4],[w47,w11,w7,w1,w0,w4],[w47,w46,w7,w1,w0,w4],[w47,w7,w82,w1,w0,w2],[w47,w7,w40,w1,w0,w2],[w47,w7,w1,w0,w2,w93],[w47,w7,w1,w9,w5,w4],[w47,w82,w15,w1,w2,w3],[w47,w82,w1,w0,w2,w14],[w47,w82,w1,w2,w5,w3],[w47,w1,w94,w9,w2,w3],[0xef00ee00ef00ee,w1,w0,w103,w2,w4],[w245,w11,w44,w0,w3,w4],[w11,w7,w24,w1,w0,w114],[w11,w7,w24,w1,w0,w16],[w11,w7,w210,w1,w0,w4],[w11,w7,w102,w1,w0,w4],[w11,w7,0x3b3b0a0a3b3b0a0a,w1,w0,w4],[w11,w7,w40,w1,w0,w18],[w11,w7,w44,w1,w0,w4],[w11,w7,w44,w0,w4],[w11,w7,w44,w0,w4,w18],[w11,w7,w64,w0,w4,w18],[w11,w7,w37,w0,w4,w18],[w11,w7,w1,w161,w0,w4],[w11,w7,w1,w0,w94,w4],[w11,w7,w1,w0,w93,w18],[w11,w7,w1,w0,w148,w4],[w11,w7,w1,w0,w131,w18],[w11,w7,w1,w0,w207,w4],[w11,w7,w1,w0,w203,w4],[w11,w7,w1,w0,w209,w4],[w11,w7,w1,w0,w4,w166],[w11,w7,w1,w0,w4,w149],[w11,w7,w1,w0,w4,w62],[w11,w7,w1,w0,w114,w18],[w11,w7,w1,w0,w67,w18],[w11,w7,w1,w0,w16,w18],[w11,w7,w56,w0,w4,w18],[w11,w7,w0,w9,w4,w16],[w11,w99,w44,w0,w3,w4],[w11,w99,w37,w0,w3,w4],[w11,w44,w0,w20,w3,w4],[w11,w1,w0,w61,w4,w67],[w11,w56,w0,w61,w4],[w11,w56,w0,w4,w67],[0xe00eeee0e00eeee,w7,w1,w0,w2,w4],[0xe0e0c0c0e0e0c0c,w1,w130,w5,w3,w4],[w46,w7,w82,w1,w0,w4],[w46,w7,w1,w0,w48,w4],[w46,w7,w1,w0,w4,w62],[w46,w7,w0,w9,w4,w16],[w46,w23,w0,w9,w3,w16],[w46,w1,w0,w103,w3,w4],[w46,w121,w0,w9,w3,w4],[w46,w9,w5,w3,w4,w16],[w7,0xf00efee0f00efee,w1,w0,w2,w4],[w7,w82,w1,w9,w5,w4],[w7,0x3033202230332022,w1,w0,w2,w4],[w7,w247,w1,w0,w28,w4],[w7,0x3233222232332222,w1,w0,w2,w4],[w7,w102,w1,w61,w2,w4],[w7,w102,w1,w9,w2,w4],[w7,0x5055404450554044,w1,w0,w2,w4],[w7,0x5455444454554444,w1,w0,w2,w4],[w7,w40,w1,w0,w28,w4],[w7,w44,w64,w0,w2,w4],[w7,w44,w1,w0,w164,w4],[w7,w44,w56,w0,w2,w4],[w7,0x5555454455554544,w1,w0,w2,w4],[w7,0x5f554c445f554c44,w1,w0,w2,w4],[w7,0x5f554f445f554f44,w1,w0,w2,w4],[w7,w64,w0,w28,w4],[w7,w1,0xaaaaefeeaaaaefee,w0,w2,w4],[w7,w1,0xc0cec0cec0cec0ce,w0,w28,w4],[w7,w1,w0,w248,w28,w4],[w7,w1,w0,w28,0xcfcecfcecfcecfce,w4],[w7,w1,w0,w28,w93,w4],[w7,w1,w0,w28,w131,w4],[w7,w1,w0,w28,w4,w114],[w7,w1,w0,w28,w4,w67],[w7,w1,w0,w28,w4,w16],[w7,w1,w0,w28,w4,w166],[w7,w1,w0,0xcfcfcececfcfcece,w4],[w7,w1,w0,w94,0xfdfdfcfcfdfdfcfc,w4],[w7,w1,w0,w48,w2,w62],[w7,w1,w0,w2,w202,w18],[w7,w1,w0,w2,w104,w4],[w7,w1,w0,w2,w204,w18],[w7,w1,w0,w2,0xfaffeaeefaffeaee,w4],[w7,w1,w0,w2,0xfcffeceefcffecee,w4],[w7,w1,w0,w2,0xfeffeeeefeffeeee,w4],[w7,w1,w0,w164,w4,w18],[w7,w1,w0,w5,w203,w4],[w7,w1,w61,w5,w4,w149],[w7,w1,w94,w9,w2,w4],[w7,w1,w48,w9,w5,w4],[w7,w1,w9,w5,w4,w62],[w7,w56,w0,w28,w4],[w7,w0,w48,w9,w2,w16],[w7,w0,w9,w2,w202,w4],[w7,w0,w9,w2,w204,w4],[w7,w0,w9,w2,w244],[w7,w9,w5,w4,w16],[w165,w15,w1,w9,w3,w4],[w165,w1,w0,w103,w3,w4],[w167,w15,w1,w9,w2,w4],[w167,w1,w0,w9,w2,w16],[w167,w0,w9,w2,w16],[0x1111222211112222,w208,w1,w0,w2,w3],[w115,w1,w0,w9,w2,w3],[w115,w1,w0,w2,w3],[0x2020222220202222,w201,w0,w2,w3,w4],[w15,w1,w48,w2,w3,w62],[w15,w1,w9,w2,0xff00ee00ff00ee00,w4],[w15,w48,w9,w2,w3,w16],[w162,w1,w9,w2,w3,w4],[w162,w1,w103,w2,w3,w4],[w162,w121,w9,w2,w3,w4],[w210,w1,w28,w2,w3,w4],[w102,w1,w28,w2,w3,w4],[w102,w1,w48,w9,w2,w3],[0x4544454445444544,w1,w0,w2,w4,w67],[w201,w0,w103,w2,w3,w4],[w246,w44,w1,w0,w2,w4],[w198,w0,w9,w2,w16],[w40,w1,w9,w5,w3,w91],[w44,0x5f5f4e4e5f5f4e4e,w0,w2,w3,w4],[w44,0xa0a0a2a2a0a0a2a2,w0,w2,w3,w4],[w44,w206,w0,w2,w3,w4],[w44,w0,w164,w20,w3,w4],[w195,w1,w9,w5,w3,w4],[w208,w1,w0,0xddddeeeeddddeeee,w2,w3],[0x8a8a88888a8a8888,w0,w103,w2,w3,w4],[w64,w1,w0,w2,w148,w4],[w37,w206,w0,w2,w3,w4],[w1,0xafaa8f88afaa8f88,w0,w2,w4,w18],[w1,w56,w0,w2,w4,w149],[w1,w56,w0,w2,w67,w18],[w1,w0,w248,w2,w3,w166],[w1,w0,w200,w2,w3,w16],[w1,w0,w150,w163,w2,w4],[w1,w0,w150,w2,w93,w4],[w1,w0,w48,w2,w14,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 44) (nx := s16_x_4) (decHints s16_P 392 [0x4c533ecd0f6370df,0xbc9906c9d574c0e3,0x15426c00f4d13d6c,0x8b002f10f20e0f02,0x7cfca5fa5fad8b55,0xf22b20ff0f35d30,0xb007c05d532b08b3,0x80df32b006d01f02,0xf32b11f07d52b07,0x8d662338d56602b4,0xc2af30e1207c337d,0xc0c8e33af0e30c0,0xc8d6e321f334c7d,0xf326312f8b0e0c7d,0xc2039614260a5f50,0x353350e306d3306,0xa5f8b630f01f037c,0x11f035332b05530e,0x303e3fc003f0f003,0xf306331f370f60f,0xf2e0f66d980df337,0xd3f32610f602af21,0x3880df0e3e0fa5f3,0x20e539d0d41f221e,0x3355355330e9bbbb,0xd2dc063cc233bbbd,0xf0038b0d8b1dcd30,0xc5e321f60f33af3a,0x9905e3223dd332d,0x3669dc03c1e31e93,0xeded25410e36690e,0xfed470df334af4af,0x3d1e237f37fb5fb5,0x9d4d100f3d12d80f,0x1100ed13d5af251f,0xb500323110f11e0f,0xe237f470df2e00e1,0x1f57511ad5161f11,0xd057d20f315d0e55,0xd53dd0e3bbd0f538,0x4]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w1,w0,w9,w249,w2,w4],[w1,w0,w9,w2,w104,w4],[w1,w0,0xef00ee00ef00ee00,w103,w2,w4],[w1,w0,w163,w2,w4,w67],[w1,w0,w2,w104,w4],[w1,w0,w2,0xf5f0f7f0f5f0f7f0,w4,w18],[w1,w28,w94,w2,w3,w4],[w1,w28,w2,w209,w3,w4],[w1,w61,w5,w4,w67],[w1,0xdddddcdcdddddcdc,w9,w2,w3,w4],[w1,w48,w2,w5,w3,w62],[w1,0xeeeee0e0eeeee0e0,w9,w5,w3,w4],[w56,w0,w150,w9,w2,w4],[w56,w0,w9,w2,w4,w67],[w0,w200,w9,w2,w3,w16],[w0,w48,w9,w2,w14,w16],[w0,w9,w2,0xfefe5454fefe5454,w3,w4],[w0,w9,w2,0xfefef0f0fefef0f0,w3,w16],[w48,w9,w2,w5,w3,w16],[w9,w20,w5,w3,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 44) (nx := s16_x_4) (decHints s16_P 53 [0x1f50f22fcd12f2cc,0x40f71f23346af554,0x6d2030f2030531e9,0xd00f03e31ebb5e3,0x322b5f81f72e39b1,0xdc2b5fb5f]) s16_cfg (s16_l_4) s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ s16_d_5_1)
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append s16_l_5_0 s16_l_5_1)
def s16_x_5 := toC16 s16_d_5
set_option maxHeartbeats 0 in
theorem s16_n_5 : 170 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w92,w46,w0,w9,w2,w3,w4],[w92,w7,w0,w9,w2,w4],[w92,w0,w9,w2,w101,w3,w4],[w92,w9,w2,w5,w3,w4],[w151,w11,w1,w0,w2,w3,w4],[w151,w1,w0,w28,w2,w3,w4],[w205,w7,w1,w0,w2,w4],[w47,w11,w1,w0,w2,w3,w4],[w47,w46,w1,w0,w2,w3,w4],[w47,w7,w1,w0,w9,w2,w4],[w47,w7,w1,w0,w2,w4],[w47,w82,w1,w0,w9,w2,w3],[w47,w82,w1,w0,w2,w3],[w47,w15,w1,w9,w2,w3,w4],[w47,w40,w1,w0,w9,w2,w3],[w47,w40,w1,w0,w2,w3],[w47,w1,w0,w2,w20,w3,w4],[w47,w1,w0,w2,w101,w3,w4],[w47,w1,w9,w2,w5,w3,w4],[w107,w7,w1,w0,w4],[w245,w44,w1,w0,w2,w3,w4],[w245,w1,w0,w2,w3,w4,w18],[w123,w1,w0,w2,w3,w4,w18],[w11,w7,w24,w1,w0,w4],[w11,w7,w40,w1,w0,w4],[w11,w7,w64,w0,w4],[w11,w7,w1,w0,w28,w4],[w11,w7,w1,w0,w61,w4],[w11,w7,w1,w0,w9,w4],[w11,w7,w1,w0,w93,w4],[w11,w7,w1,w0,w131,w4],[w11,w7,w1,w0,w4,w114],[w11,w7,w1,w0,w4,w67],[w11,w7,w1,w0,w4,w16],[w11,w7,w1,w0,w4,w18],[w11,w7,w56,w0,w4],[w11,w99,w1,w0,w3,w4,w18],[w11,w24,w1,w0,w2,w3,w114],[w11,w24,w1,w0,w2,w3,w16],[w11,w24,w1,w0,w20,w3,w4],[w11,w210,w1,w0,w2,w3,w4],[w11,w102,w1,w0,w2,w3,w4],[w11,0x3b3b0a0a3b3b0a0a,w1,w0,w2,w3,w4],[w11,w40,w1,w0,w2,w3,w18],[w11,w44,w1,w0,w2,w3,w4],[w11,w44,w0,w2,w3,w4],[w11,w44,w0,w2,w3,w4,w18],[w11,w37,w0,w2,w3,w4,w18],[w11,w1,w161,w0,w2,w3,w4],[w11,w1,w0,w94,w2,w3,w4],[w11,w1,w0,w2,w131,w3,w18],[w11,w1,w0,w2,w207,w3,w4],[w11,w1,w0,w2,w209,w3,w4],[w11,w1,w0,w2,w3,w4,w166],[w11,w1,w0,w2,w3,w4,w62],[w11,w1,w0,w2,w3,w114,w18],[w11,w1,w0,w2,w3,w16,w18],[w11,w1,w0,w20,w3,w4,w18],[w11,w0,w9,w2,w3,w4,w16],[0xd0d0c0c0d0d0c0c,w1,w0,w94,w2,w3,w4],[0xe0e0c0c0e0e0c0c,w1,w0,w130,w2,w3,w4],[w46,w7,w1,w0,w9,w4],[w46,w7,w1,w0,w4],[w46,w23,w1,w0,w9,w3,w4],[w46,w82,w1,w0,w2,w3,w4],[w46,w40,w1,w0,w2,w3,w4],[w46,w1,w0,w48,w2,w3,w4],[w46,w1,w0,w9,w20,w3,w4],[w46,w1,w0,w9,w101,w3,w4],[w46,w1,w0,w2,w3,w4,w16],[w46,w1,w0,w2,w3,w4,w62],[w46,w1,w9,w5,w3,w4],[w46,w0,w9,w2,w3,w4,w16],[w7,w147,w1,w0,w4],[w7,w147,w1,w0,w4,w16],[w7,w82,w1,w0,w9,w2,w4],[w7,w15,w0,w2,w4,w16],[w7,w24,w1,w0,w2,w16],[w7,w102,w1,w0,w2,w4],[w7,0x4544454445444544,w1,w0,w2,w4],[w7,w40,w1,w0,w9,w2,w4],[w7,w40,w1,w0,w2,w18],[w7,w40,w1,w0,w5,w4],[w7,w44,w1,w0,w2,w4],[w7,w44,w1,w0,w2,w4,w18],[w7,0x5f5500005f550000,w1,w0,w2],[w7,w64,w1,w0,w2,w4,w18],[w7,w64,w0,w9,w2,w4],[w7,w29,w1,w0,w4],[w7,w37,w1,w0,w2,w4,w18],[w7,w1,w56,w0,w2,w4,w18],[w7,w1,w161,w0,w2,w4],[w7,w1,w0,w197,w2,w4],[w7,w1,w0,w28,w4],[w7,w1,w0,w61,w163,w2,w4],[w7,w1,w0,w61,w2,w4,w16],[w7,w1,w0,w61,w2,w4,w149],[w7,w1,w0,w94,w2,w4],[w7,w1,w0,w150,w9,w2,w4],[w7,w1,w0,w150,w2,w4],[w7,w1,w0,0xeceeeceeeceeecee,w2,w4],[w7,w1,w0,w48,w9,w2,w4],[w7,w1,w0,w130,w2,w4],[w7,w1,w0,w9,w163,w2,w4],[w7,w1,w0,w9,w2,w93,w4],[w7,w1,w0,w9,w2,w4,w67],[w7,w1,w0,w9,w2,w4,w16],[w7,w1,w0,w9,w2,w4,w62],[w7,w1,w0,w163,w2,w4],[w7,w1,w0,w2,w93,w18],[w7,w1,w0,w2,w202,w4],[w7,w1,w0,w2,w202,w4,w16],[w7,w1,w0,w2,w148,w4],[w7,w1,w0,w2,w148,w4,w18],[w7,w1,w0,w2,w204,w4],[w7,w1,w0,w2,w203,w4],[w7,w1,w0,w2,w4,w199],[w7,w1,w0,w2,w4,w244],[w7,w1,w0,w2,w4,0xffffafaaffffafaa],[w7,w1,w0,w2,w4,w149],[w7,w1,w0,w2,w4,w62],[w7,w1,w0,w2,w67,w18],[w7,w1,w0,w2,w244],[w7,w1,w0,w2,w16,w18],[w7,w1,w0,w93,w5,w4],[w7,w1,w0,w243,w4],[w7,w1,w0,w5,w4,w67],[w7,w1,w0,w5,w4,w16],[w7,w1,w61,w5,w4],[w7,w1,w9,w5,w4],[w7,w56,w0,w9,w2,w4],[w7,w0,w9,w2,w4,w16],[w23,w15,w0,w2,w3,w16],[w23,w1,w0,w9,w2,w3,w16],[w23,w1,w0,w2,w3,w199],[w23,w0,w9,w2,w3,w16],[w147,w1,w0,w9,w2,w3,w4],[w147,w1,w0,w20,w3,w4,w16],[w99,w40,w1,w0,w2,w3],[w99,w40,w1,w0,w2,w3,w18],[w99,w44,w1,w0,w2,w3,w4],[w99,w37,w1,w0,w2,w3,w4],[w99,w1,w0,w2,w3,w16],[w165,w1,w0,w9,w2,w3,w4],[w165,w1,w0,w9,w3,w4],[w165,w1,w0,w3,w4],[w167,w1,w0,w9,w2,w4],[w82,w15,w1,w9,w2,w3,w4],[w82,w1,w0,w2,w101,w3,w4],[w82,w1,w9,w2,w5,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 170) (nx := s16_x_5) (decHints s16_P 1844 [0xaf991e34c00370df,0x580df223007e3907,0xc01160e0eb0e08af,0x113280df0e010e04,0x2d7c126c01f10660,0x3504e70bb9af2ebb,0xf75577f0f550050e,0x6603e97511f080d,0xd0b10440ebcfc0b1,0x340f55dbc8d92605,0x322001e7af335c5f,0x920f5fcbc7d2e503,0xf0b1ec19d1247f1e,0xf150fec110b10baa,0xe19d12ec1e140f12,0xf51e11e90f01e0b0,0xd50fbc2e12044020,0xf01e1c0cfe3a8e38,0xc2b2175010f2b4e3,0xcad1c1c0e20dc0e0,0xf0e1c200c61f9e0,0x6b20e31c1c0e23,0x2d0f2025e30e0f3f,0x280f0020a5f0e06,0xd0c02fe35e0d5fbe,0xf00e68e30cd70df4,0x326cbd2be304f0e5,0xf2e31c1e370f70f3,0xe62e332f3e370f70,0x11fcc0e0c6e314f0,0xe66e3661e0a2e30c,0x1e32fccd20e042f0,0x2f22e33e0c7e3f5f,0x304f1e30e251f262,0x31f2641f2de30e23,0x30e21e3e5f1e30e2,0x3006d6bd6ad60fbe,0x334f6e324f0e3553,0x21f3e30e21e314f3,0x4f1e30e0c6cc0c0c,0x21e342f5e3221e34,0x5000d6cd630fdd0e,0xbd031f60f1c1c225,0x351f21f4d54fd3f0,0x300f380fdd71f3cc,0xe20e1c81f3ded3cd,0x332f9e352f8e3660,0x3af54f0c8e334f2e,0xd20064f62f01e10c,0x106f2110130f200a,0xfdc20d157f21106d,0x48b8b90f80f0e002,0xf16f67f8bed2b91f,0xf2b2b1e52b91f16,0xe181f180df1e2b1,0xf2b1e164f2b3d0,0x8b11baf61f262f0,0x431f0e01d0f40e2b,0xdf77fd3f42b2b01,0x2b2b02b01e60dfe6,0x4b442bbd0e2b41f4,0xe024b442bcd2b2b,0xa1fdd60024460f6,0x4042f20e04091f01,0x3e0a2e30472f0e02,0xf82f0e3a0f0e66e3,0xe31e1cbe3c1f5db1,0x497f87f011e1c08f,0x248b1c1f48b8b92f,0x4621011290f34012,0x600aa1e082f44b0,0x40a1f32110ea1f10,0x3b3b4b440b1f16f2,0xca2f1e6119b9b1e6,0xfa0f6a2f10b01664,0x1e9ce326f08fe392,0x20e399000e3997e3,0xf2c2f039b2f6e90e,0x9022e096e340f2c1,0xe92e722e70e3005e,0x33e92230f20e9221,0xe922055936fd2f99,0xaf9b0f2e93393001,0x3bb3a7f5e31e90dc,0x5e3bb3255200bbae,0x3030362566b2f9bb,0xe21e93322e720f2,0xe20e1d0080f27af,0x6322e30e1d0e99e3,0xf0e31d1d003324e3,0xd1e594f84f74f346,0x500e2b0e3a4f01e1,0x1f2bed2b2b1d1d05,0x3d052256f1d1d558,0x30ce37e201fe30e5,0x74d66f5502552b7f,0xf90e00ebb4e394f0,0xe3770e30e04e39e2,0xe61e02e6ae0aa0af,0xf0e500f0e1d7daf1,0x5284f0754f376fc7,0x990e22e774f55325,0x93393002e92261f2,0x1e90e01e908fe34e,0x30e1c3d5f3352f33,0x4f370f96f370f86f,0x1e1c01c1c33f5f32,0x1c0e0f3f044f0600,0xeafd4f2dc4fb4f1e,0x330e936f2f1e3bb3,0xd2f55bb520336f67,0x2bbbb957d7fd1f36,0x22b051d1db2f26e7,0x2e4f220e1d1e2d0f,0xe363303fa6f4e233,0xafeaf0e3350df300,0xdfde3e7f0e303f3e,0x6fe325521e32e350,0x21df25521e32e00,0x4f82f25e1f13f063,0x8e21e32e201fe32f,0x3450df1e3bb03f3,0x3f2320e305fe7f33,0x3333ff7f7d2215f2,0x2f3c075575232399,0x25525230b0f60e34,0xb0f43f1d121df330,0x3f33025f4fb1f8b,0xdf5e3bb1e333f33,0x331e525521e32e45,0x22ed1f33208f51f2,0xf1e750e390e3bb1e,0xf618f6faf377e353,0x58e32efaf07b6fd2,0xfb7f72e3faf3070e,0x71fa70df4e5d1fd1,0x3074ed1f74f028f0,0x3bbbb771e50e7330,0x20e320e305f0e76e,0x8f38f623f623230e,0xf23e720e78e34e20,0x20ed1f48f023f022,0x99de34e05e9ee38e,0x91e37e07e96e74e0,0x6e90e72e30e92e39,0xf5757776f4e30533,0x3e958f550ccb70d,0xf568f553531e5303,0x53e8b2e92bcd8b0b,0xf52e755997c7f553,0x336e9337521fc70d,0x7be3e2f01fe350e7,0x6f0e532e01e902e3,0x4e9022dd02f9933b,0xd30df5066333e966,0xf30ed1fc6f27e37e,0xe36e21dfe3d1fd1,0x27e30e24e39978f9,0x399f1f900fe34e92,0x6ce369334e92e22e,0xfbb07fe378f3e30e,0xe3d30dfd30dfbbd7,0xea1e3f1f6e36607f,0x3c2f8d43fe1f1e01,0xa6f0e3f2ff2f001e,0x93361e361e3f7f33,0x70df270dff2f3e39,0x53f933acac770e32,0xa0f3c4e93f1f3909,0x1e930e92260e913f,0x170df170df1e100,0x1f001bf21e01010e,0xf0b115e0551e100a,0x3c1e04af4af10b2b,0xc8c331192f3c113c,0xe0340160b0b9b9b8,0x111e90f220022111,0x522352290f90f0e2,0x22488fe3f002b2b5,0x24098f0e2b05164f,0x1e51e100362f2145,0x31e51122a1f02f11,0x9b3300b0b9b9b011,0xbf0e9b338b448b9b,0xf3e125f11338b9b3,0xe100fe41e1455425,0xfa8f333e9c02fe51,0xf0b4bf0ea8fb8fa8,0x9b9bb8fa8f0b0b5b,0x4ec1e10e0b22442,0xf209b09b1120210,0xc2f5]) s16_cfg (s16_l_5) s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[0x1111101011111010,w1,w0,w9,w2,w3,w4],[0x2020222220202222,w1,w0,w120,w2,w3,w4],[w15,w1,w48,w9,w2,w3,w4],[w15,w1,w9,w2,w3,w4,w62],[w15,w121,w0,w2,w3,w4],[w15,w9,w2,w3,w4,w16],[w162,w1,w121,w0,w2,w3,w4],[w162,w1,w0,w2,w3,w4],[0x2f2f22222f2f2222,w1,w0,w2,w3,w4],[w247,w1,w0,w28,w2,w3,w4],[w24,w1,w0,w2,w20,w3,w16],[w102,w1,w0,w2,w20,w3,w4],[w102,w1,w9,w2,w3,w4],[w201,w1,w0,w120,w2,w3,w4],[w201,w1,w0,w2,w3,w4],[w242,w40,w1,w0,w2,w3,w4],[w242,w1,w0,w2,w3,w4,w16],[w246,w37,w1,w0,w2,w4,w18],[w246,w1,w0,w2,w4,w18],[w198,w1,w0,w9,w2,w4],[w198,w1,w0,w2,w16],[w40,w37,w1,w0,w2,w3,w18],[w40,w1,w0,w197,w2,w3],[w40,w1,w0,w28,w2,w3,w4],[w40,w1,w0,w9,w2,w3,w91],[w40,w1,w0,w2,w20,w3,w18],[w40,w1,w0,w2,w101,w3,w4],[w40,w1,w0,w2,w3,w194],[w40,w1,w0,w20,w5,w3,w4],[w40,w1,w0,w5,w3,w91],[w40,w1,w9,w2,w5,w3,w4],[w44,w37,w1,w0,w2,w3,w4],[w44,w1,w0,w2,w164,w3,w4],[w44,w1,w0,w2,w20,w3,w4],[w44,w0,w2,w20,w3,w4],[w44,w0,w2,w20,w3,w4,w18],[w195,w1,w0,w9,w2,w3,w4],[w195,w1,w0,w5,w3,w4],[0x5555545455555454,w1,w0,w2,w3,w4],[w208,w1,w0,w2,w3],[w208,w1,w0,w2,w3,w16],[0x8a8a88888a8a8888,w1,w0,w120,w2,w3,w4],[0xa0a0a2a2a0a0a2a2,w1,w0,w2,w3,w4,w18],[0xa0a0aaaaa0a0aaaa,w0,w9,w2,w3,w4],[w113,w0,w9,w2,w3,w16],[w37,w0,w2,w20,w3,w4,w18],[w241,w0,w2,w3,w16],[w1,0xaaaafefeaaaafefe,w0,w2,w3,w4],[w1,0xafaa0f00afaa0f00,w0,w2,w4],[w1,w56,w0,w61,w2,w4],[w1,w56,w0,w2,w4,w67],[w1,w121,w0,w9,w2,w3,w4],[w1,w121,w0,w103,w2,w3,w4],[w1,w206,w0,w2,w3,w4],[w1,w206,w0,w2,w3,w4,w18],[w1,w161,w0,w2,w20,w3,w4],[w1,w0,w248,w28,w2,w3,w4],[w1,w0,w28,w2,w131,w3,w4],[w1,w0,w28,w2,w3,w4,w114],[w1,w0,w28,w2,w3,w4,w16],[w1,w0,w28,w2,w3,w4,w166],[w1,w0,w28,w20,w3,w4],[w1,w0,w61,w2,w4,w67],[w1,w0,w120,w103,w2,w3,w4],[w1,w0,w120,w2,w3,w16],[w1,w0,0xcfcfcececfcfcece,w2,w3,w4],[w1,w0,w94,w2,w20,w3,w4],[w1,w0,w94,w2,0xfdfdfcfcfdfdfcfc,w3,w4],[w1,w0,0xdddddcdcdddddcdc,w2,w3,w4],[w1,w0,w200,w9,w2,w3,w4],[w1,w0,w200,w2,w3,w4],[w1,w0,0xececeeeeececeeee,w2,w3,w4],[w1,w0,w48,w9,w2,w3,w16],[w1,w0,w48,w9,w2,w3,w62],[w1,w0,w48,w2,w101,w3,w4],[w1,w0,w48,w2,w3,w62],[w1,w0,w130,w2,0xfefefcfcfefefcfc,w3,w4],[w1,w0,w130,w2,w3,w16],[w1,w0,0xeeeee0e0eeeee0e0,w9,w2,w3,w4],[w1,w0,0xeeeeececeeeeecec,w2,w3,w4],[w1,w0,w9,w103,w2,w3,w4],[w1,w0,w9,w2,0xf0f0fefef0f0fefe,w3,w4],[w1,w0,w9,w2,0xf1f1f0f0f1f1f0f0,w3,w4],[w1,w0,w9,w2,w243,w3,w4],[w1,w0,w9,w2,0xfefef0f0fefef0f0,w3,w4],[w1,w0,w9,w2,0xff00ee00ff00ee00,w4],[w1,w0,w103,w2,w3,w4],[w1,w0,w2,0xf5f0fff0f5f0fff0,w4],[w1,w0,w2,w207,w3,w4],[w1,w0,w2,w207,w3,w4,w18],[w1,w0,w2,w164,w3,w4,w18],[w1,w0,w2,0xfafac8c8fafac8c8,w3,w4,w18],[w1,w0,w2,0xfafaf8f8fafaf8f8,w3,w4,w18],[w1,w0,w2,w20,w3,w4,w62],[w1,w0,w2,w20,w3,w16,w18],[w1,w0,w2,w101,w3,w4,w16],[w1,w0,w2,w101,w3,w4,w62],[w1,w0,w2,w3,0xffffa8a8ffffa8a8],[w1,w0,w20,w5,w3,w4,w16],[w1,w197,w2,w5,w3,w4],[w1,w94,w9,w2,w3,w4],[w1,w48,w9,w2,w5,w3,w4],[w1,w130,w2,w5,w3,w4],[w1,w9,w2,w5,w3,w4,w16],[w1,w9,w2,w5,w3,w4,w62],[w1,w9,w20,w5,w3,w4],[w1,w9,w5,w3,w4,w91],[w121,w0,w9,w2,w3,w4],[w0,w48,w9,w2,w3,w16],[w0,w9,w2,w20,w3,w4,w16],[w0,w9,w2,w101,w3,w4,w16],[w9,w2,w5,w3,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 170) (nx := s16_x_5) (decHints s16_P 1197 [0x1d6f0210b0b1c8f1,0x163fb8fac35f113b,0xac73f25f063f5b5b,0x10e70e00b0870df0,0x3b135f12e011001e,0xfd8f1201e1b1e03b,0x18b8b83f02208c83,0x38ce8f2007755401,0x775541e01e8c1e03,0x200d4f7c2177f2e0,0x1e19b16efd022040,0xf0b0f680df1e145f,0x228c8c93fd6f93,0xf6bf011775540e2b,0x21042121121e2b6b,0x5f2e5e6f75502112,0xe37fe6f550752e75,0xbb1e04e1b5545503,0xb5e00b0b65f0b00e,0x65f3e1b009e1b1e0,0x1e37f0e02e25e1b,0x5e01e0b1e175111e,0x8b66baf00e1b0055,0x2a3f1f3f120e16f1,0x120e121212040e01,0xff8f64110e52e200,0xe211a3f0066110f8,0x1a3f30069b09b113,0x9f042b55e6f5101,0x1f2b2b1004a4f2b1,0xf8f00110e2b09f09,0x11e52b2b91f2b1e,0x621e1f6f3e1c8f11,0x11e2441f6f11440e,0x33111e43e15e43e,0xb1e01df0df7bf11e,0x3e106e1b1e0de1,0xe53e02e10e0111e7,0xb019f2144b142b1,0xdf01188f02112211,0xe1001e74e0110970,0xe0111b65f1b2e01,0x19e05e12b001e211,0xe66e51e6be17e0ae,0x3f2f0e36e213fe32,0x60e37332f1e3bb3e,0xf3e39970f1e361e3,0xf76ff2f0e37f2ff2,0x1e334f2e3f7f33f0,0x70e352e333f700e7,0x6f7c7ff70df3201e,0x10b0b1e8f103e377,0xb4408c83f8c29f40,0xe8b1e8c448b8b444,0x8c8c01101e4b5e40,0x20112571e3f98f33,0x8bf44b041061e242,0x1f22616677fb4f2,0xe5f21121206f604f,0x44f21121257f610,0x40c4f218bf06f16f,0xfa7f33f334ae04b4,0xf390e793314fe70d,0x1e2af990e72e9378,0x19f2e30e90e79977,0x114b4129bf9bf93f,0x771e1a1fa1f1e200,0x418b42b8b8b03300,0xe11e4b1e44e10e41,0x410042b1426f1e41,0xe25e1c8fe4f04220,0x22bf102e2775542,0x43ebc01e0b1bf101,0x1b1b9e0330117755,0x1e0b1e1b1e00b0b,0xf214bf145f0035f0,0xbc6247f145f63f5a,0x75f15af1163f144b,0x4fabfaaf10e0b0e1,0xe11e01104001e1f,0x10011770011003e2,0xe20e14e09cac139f,0xbfe8f6bf3e21e1b8,0xbc160ac9c197f8b6,0x101221e9b22bcbc4,0x9bbbf3141201e9b3,0x3e173f1133010142,0xf6af446af9b9b73f,0x93f2b331e10e9c6a,0x18b3bf2e8b83f8c,0x117755e0f54449f,0x110106e33e20cfe3,0x11445542e2b2202,0xe2b1242b56f012,0x42b2b41107540475,0x120e0602f4b44110,0x411010b40f8f2112,0xe100fe69e07e64b4,0x17e046110e085f1,0xe5113380df0e014e,0x9b9b5b5b2e13e5b1,0x6b2f59f0b9d0e0b,0xf75f29b07f09b69f,0x14e272f2e24e0e1,0x3c85f1e23480df0e,0x5f8b5b9b60e131e0,0x7f9b9b09b8b43f7,0xe010e085f60e01e6,0x1a3f1e11e601e9b7,0xc005e9b239f22f6f,0xe121e8cd8f8c8,0xe1331e73c87f1e3c,0xe0bbbf2e169f35f0,0xcbf1e210b5bf4af1,0x63c1e020e085f13f,0x69f03ca2f3c6610b,0x1f1f07f0e3c1efd1,0xf16616b5f0e13c1e,0xb5fb5]) s16_cfg (s16_l_5) s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
def s16_x_6 := toC16 s16_d_6
set_option maxHeartbeats 0 in
theorem s16_n_6 : 262 = s16_d_6.length := by decide +kernel
def s16_d_7 : List (List Nat) := [[0xa0a00000a0a,w1,w0,w2,w3,w4],[0x222200002222,w1,w0,w2,w3,w4],[w92,w7,w1,w0,w2,w4],[w92,w15,w0,w2,w3,w4],[w92,w40,w1,w0,w2,w3],[w92,w1,w0,w9,w2,w3,w4],[w92,w1,w0,w2,w5,w3,w4],[w92,w1,w0,w2,w3,w16],[w92,w0,w9,w2,w3,w4],[w47,w1,w0,w9,w2,w3,w4],[w47,w1,w0,w2,w3,w4],[0xfafa0000fafa,w1,w0,w2,w3,w4],[w122,w1,w0,w2,w3,w4],[w107,w1,w0,w2,w3,w4],[w11,w7,w1,w0,w4],[w11,w24,w1,w0,w2,w3,w4],[w11,w40,w1,w0,w2,w3,w4],[w11,w1,w0,w28,w2,w3,w4],[w11,w1,w0,w9,w2,w3,w4],[w11,w1,w0,w2,w131,w3,w4],[w11,w1,w0,w2,w3,w4,w114],[w11,w1,w0,w2,w3,w4,w16],[w11,w1,w0,w2,w3,w4,w18],[w11,w1,w0,w20,w3,w4],[w46,w1,w0,w9,w2,w3,w4],[w46,w1,w0,w2,w3,w4],[w7,w15,w1,w0,w2,w4],[w7,w24,w1,w0,w2,w4],[w7,w40,w1,w0,w2,w4],[w7,w64,w1,w0,w2,w4],[w7,w113,w1,w0,w2,w4],[w7,w1,w56,w0,w2,w4],[w7,w1,w0,w61,w2,w4],[w7,w1,w0,w9,w2,w4],[w7,w1,w0,w2,w93,w4],[w7,w1,w0,w2,w4,w67],[w7,w1,w0,w2,w4,w16],[w7,w1,w0,w2,w4,w18],[w7,w1,w0,w5,w4],[w23,w15,w1,w0,w2,w3,w4],[w23,w1,w0,w9,w2,w3,w4],[w23,w1,w0,w2,w3,w16],[w147,w1,w0,w2,w3,w4],[w147,w1,w0,w2,w3,w4,w16],[w99,w1,w0,w2,w3,w4],[w99,w1,w0,w2,w3,w4,w18],[w82,w1,w0,w9,w2,w3,w4],[w15,w40,w1,w0,w2,w3,w4],[w15,w1,w0,0xdddd0000dddd0000,w2,w3,w4],[w15,w1,w0,w2,w3,w4,w199],[w15,w1,w0,w2,w3,w4,w16],[w15,w1,w0,w2,w3,w4,w91],[w15,w1,w9,w2,w3,w4],[w15,w0,w2,w3,w4,w16],[w72,w1,w0,w2,w3,w4],[w24,w1,w0,w2,w20,w3,w4],[w24,w1,w0,w2,w3,w16],[w102,w1,w0,w2,w3,w4],[w240,w1,w0,w2,w3,w4],[w242,w1,w0,w2,w3,w4],[w198,w1,w0,w2,w4],[w40,w1,w0,w9,w2,w3,w4],[w40,w1,w0,w2,w20,w3,w4],[w40,w1,w0,w2,w5,w3,w4],[w40,w1,w0,w2,w3,w18],[w40,w1,w0,w2,w3,w91],[w44,w1,w0,w2,w3,w4],[w44,w1,w0,w2,w3,w4,w18],[w195,w1,w0,w2,w3,w4],[0x8888aaaa8888aaaa,w1,w0,w2,w3,w4],[0xa0a0aaaaa0a0aaaa,w1,w0,w2,w3,w4],[w29,w1,w0,w2,w3,w4],[w113,w1,w0,w9,w2,w3,w4],[w113,w1,w0,w2,w5,w3,w4],[w113,w1,w0,w2,w3,w16],[w37,w1,w0,w2,w3,w4],[w37,w1,w0,w2,w3,w4,w18],[w241,w1,w0,w2,w3,w4],[w1,w121,w0,w2,w3,w4],[w1,w161,w0,w2,w3,w4],[w1,w0,w197,w2,w3,w4],[w1,w0,w28,w2,w3,w4],[w1,w0,w120,w2,w3,w4],[w1,w0,w94,w2,w3,w4],[w1,w0,w48,w9,w2,w3,w4],[w1,w0,w130,w2,w3,w4],[w1,w0,w9,w2,w20,w3,w4],[w1,w0,w9,w2,w101,w3,w4],[w1,w0,w9,w2,w3,w4,w16],[w1,w0,w9,w2,w3,w4,w62],[w1,w0,w9,w2,w3,w4,w91],[w1,w0,w2,0xf0f0fafaf0f0fafa,w3,w4],[w1,w0,w2,0xf2f2f2f2f2f2f2f2,w3,w4],[w1,w0,w2,w196,w3,w4],[w1,w0,w2,w243,w3,w4],[w1,w0,w2,0xfafaf0f0fafaf0f0,w3,w4],[w1,w0,w2,w20,w3,w4,w16],[w1,w0,w2,w20,w3,w4,w18],[w1,w0,w2,w5,w3,w4,w16],[w1,w0,w2,w101,w3,w4],[w1,w0,w2,w3,w4,w114],[w1,w0,w2,w3,w4,w199],[w1,w0,w2,w3,w4,w62],[w1,w0,w2,w3,w4,0xfffffafafffffafa],[w1,w0,w2,w3,w4,w194],[w1,w0,w2,w3,w16,w18],[w1,w0,w2,w3,w16,w91],[w1,w0,w20,w5,w3,w4],[w1,w0,w5,w3,w4,w91],[w1,w9,w2,w5,w3,w4],[w0,w9,w2,w3,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 262) (nx := s16_x_6) (decHints s16_P 3908 [0xfe02e18e44e13e0,0x5e01e12e06e4ae50,0xe12e0ae504fe05e5,0x6b7e060e3b6fbe31,0x1e322ce36c01fe3,0x9e13b9e185e01e9,0x8001e17e0ae1ce01,0x631df000e8741df,0xbde08e80e11b1bbe,0x2e0ebeb1e11e06e1,0x2e00e10e00e11e1b,0x1e1b4e0110112e1b,0x60e1381df13e01e1,0x1e0441e060044006,0x117c101144b4b066,0xdf0e011e01e16e0,0x1e11e850df11385,0x3e181e56e03e12e,0xae1eb9e17e0ae17e,0xdf04c2d08e17c100,0xc2e240df3e11e240,0xb0b2e100e13b8e16,0x9cacac101171df00,0xfec112f4e1ec1e1,0xdfbc5de0fbc0e11,0x50df8d17d1e11ec5,0x8e100e13b0e140fc,0xc9dbc1e18e500e14,0xf2e5be150f6e5bcf,0xe55e05e18e05e520,0x52e19e09e102fe05,0x1fe600e1f41df0e1,0x108fe65e55e65e50,0xe020e01be4a2e01e,0x5e4ad44e05e5c06f,0x68f81f0aa332eb3f,0xf3061f0d0f01cad0,0x51f31c33d3ed33d3,0xf071f01c34d300f3,0x1f0e2dc1c31f1c80,0x2cc1e5c2e2110122,0x1f1e20e141f77557,0x44b4b1e2cbcb2029,0x5c5c0e2bd22cc0e2,0xdf0e06b20dc0c0e2,0xe013e1b0e010731,0xe1b0e066214f2022,0xc1e2dd0022e016f4,0x1e65e090f20080f0,0xf4a51df1e40dbf00,0x72f21e400fe0951d,0xa2e081f40e0201f,0xb111e1b0e01e60e,0xb6e092f0e01e60e0,0xd1b0e02fcc1f21e1,0xe60df0951df0e04,0x615f2ae024e4120e,0xe07e461f45e232f2,0xe02e29e410a51df0,0xe0cd672f641f82f6,0xb51df0e0be4d0f40,0x1e20e013e1b0e010,0xf6bdb1f0e25e092f,0xe071f1b0e060f6c1,0xba0f0e5c0e65e1b3,0x832f0e182f77557f,0x34f1101172f00d08,0xcba0f2871df971df,0xc1f062f0ddb1fcb,0xe20e5c42f64f54f,0x3ecb31fb60df0ecb,0x60dfb60df4b4422f,0xfe083e0dbf2e066b,0xdfa0f070df1e409,0x2ea3b3b0be4cc07,0xb9cacac9cab0f4e,0x4fa36f0e60600b11,0xf0eaf3fa5c004c9,0xf38f0eebf40ea4ab,0xbf3ebfebfd2f5d48,0x3ea3e5cc2faa2fe,0xe41e5c20e41be41e,0x5c0d4f074f01e4a2,0x32e41ea4c5f5e4ae,0xe0ad2e0a0e0a0efe,0x4e0663e020e047f2,0xfe71e05eab2e066f,0x200e7f4f4e70e202,0x2dc1e21eab8e2ab2,0xab224eab2e246f0e,0x1e72e202fe71e2ab,0xf2e260e223f0e26b,0x21d096f1e0a2e206,0x286f0e203e280f1e,0xd7f09fe36e2b4f2e,0x3e02c2e0a0e060e3,0xf00e5f21e0e8faaf,0x702e373e0ed7e044,0xdf2e30e077eaf24f,0xe1f09fe3db0e3051,0xe34e29e027e060e3,0xf5e3151df9e36e20,0xd3f7e3e6f5e3251d,0xe360e3e2f0e373e3,0xe3d6f2e3b3f2e3a0,0x2fe4f7670df2e320,0x5edb3151df2e377f,0x7e51df730e70f1e6,0x8f0bbbb31eabdbdb,0xefbf39afbb33e2f0,0xab1e7328f3fbf3d0,0xf6674eab33a7f30e,0x63f18f773eab1e70,0xf330efbf0e7f0fbb,0x3f330eab344f33e6,0xc2c3c6f56f33e2f4,0xabab3352f313f32,0x65f53f0a4d0ea3e6,0x93f3ab31e096f6c0,0xc5faa2f4ea3eab33,0xf40f73f05f2b2faa,0xe7227e71ea258f20,0x200f1e2d1f352f36,0x8f0e233e2025bf1e,0x1f1e262df0df3e2d,0xe73251df3302fe2f,0x3f37e752e7e51df1,0xe779f51f1e79f931,0x7f327707d6f1e731,0x3f3e735f7779f235,0x8f5e39e79f1e7676,0xf50e7355330e5932,0x5f53f325f3bf35d6,0x6b71f1e6b966f36,0x96b0345f33e20020,0x573f56946f9983f9,0xa4f84fde6bd5f96,0x50eab724f7e4f70e,0xf577f1f7735f770e,0xcb1eabb8f4bf3563,0x4f2583f52cb31f1e,0x5f04f0573f5026fb,0x30e63ecb7e29eabf,0x332c31eaba7fab2e,0x93fab3d8f357f3ab,0x5f33ad33c4f30eab,0x36361eab0ea86f34,0x1e020278f09bf0e0,0x11ec0f1e00bf09bf,0xaa2e00cfacac0cf1,0x220188f1077551e0,0xe011e01a3f1010e0,0xb0bb81df351df0b0,0x1e0b1ec0fb41df00,0x61df1e0b1cf071df,0xcacac0b10b661df5,0xe3f167f0e1010e09,0x5404ac2f3ea000b1,0x2e8101033211775,0xdf2e812e8061df81,0xa3f0e3f67f1e0570,0x5511e6b1e7552e01,0xb6b001e59e6b1e17,0x10e4161df4111e26,0x1009f0e00e18e41e,0xe6b221101e46b2e4,0x1e4a4f5e41e13e40,0x6b1e53e108802e41,0xe106bf6f114e01e,0x1e584f50e6b5e122,0x4551df0e4ae50e6b,0xe60e1be45ec0f00e,0xf123e41ecb0ec0f0,0x1e4aec0f27bf21da,0xd2e412e41e160df,0x53e1a41df6d651df,0x98f19f122f1ecb5e,0xb11cb1e55e1b7f11,0x2cf5b0b0e18e5cbc,0xac0b00b271df00e1,0xb03f5b5b0b0b9cac,0x25babf03f5b110e5,0xb1eb50df2d2fe7f,0x58fb50df8d0b7d1e,0xe013e1b2e00b02e1,0x6e1b1e00e5b1e120,0x1b1e05b5b00105b1,0xe1b2e00e10b0e01b,0xb0e012e02e13e013,0xb1b0e04e1b1e03e5,0x21016e1b2e010e01,0x3e104efd1e1010e0,0x1b2e010e05e1b5e0,0x155f1005b102e13e,0x5e04e1016e1b2e01,0x177552e010e05e1b,0xe02202e11e02201e,0x1012e03e12e02e10,0xbde0aa4e0ac110cf,0x9f1e2c4e055f7e03,0x2e02e2c03fec33f4,0x2e1b2e0155f11e2c,0xe830df03fe15b4e1,0xdf2e1a3f2e166f2,0x4b4e02efbae06e83,0x6fe020e010e0400e,0x7e02efb0e4bfbfb0,0xb202751df04b44b4,0x4b2001e2444e2cbc,0xb275f0e2cc1e244b,0x55722cc2fbfb24ef,0xe14e85e14e80e277,0xe11e75572bd75f27,0x5e146f0ea60df52b,0xe140e103e1211efd,0xf0e1a6f9e150e140,0x340dfcaf60f39fca,0x5f2e340df00fe11e,0xe22e122110e25e1d,0x145541e2ae122117,0xbe24e10e5114e22e,0xe6440e4b01fe60e4,0x44b4b09e620e610,0x4b403fe60cbf08af,0x4edb771df7edb4b4,0x31df82e0a8f085f0,0xb1e15e804400e84,0x3e5b0e14e5b2cf5b,0xcacac0b00b371df0,0xf0010100e1010e09,0x570d4f89f00e5b3c,0xb50f0b12f1e0b75,0x17f0b0b4cf96f17f,0x4422662261df202,0x44b4b2001e21013e,0x5cf0024e0f8f0e0,0x553e0226cf0189f0,0xe190f220e010e07,0x41e2622440e20e5b,0xcf0044b4b2661e24,0xcbf089f025cf5b3,0xe21e5b0e010e201,0xf227cf2286f750df,0x2199f190f21e750d,0xb7e81e5b2e190f1e,0x75572dd6cf21e5be,0xdf5228e5b01108cf,0x9f199f12b4f0e140,0xe21e13e140df7bf1,0x1e27552e0104cf0d,0x1175510e27cf0e20,0xe5b2e127be21199f,0xb430f4041df2b2b3,0xf29f3e5b5e9cf2b2,0x1df141df2b3e5b29,0xf3e9cf2b42f54f24,0x5f2e9cfae5b1e129,0xe151129f29f112bf,0xe5b1e526da71df23,0x4f341df1101a9f14,0x4f59e1a9f5b3e56,0xdf22e13e5b7f112b,0x2440e58e210e2461,0xe503e210441df05e,0x5510e2541df5e241,0xb5e05e13e000fe24,0xae1ce03e183e16e1,0xe0761df3e01e17e0,0xdf004e86e1b8e010,0xb0e0225e1bbe0b41,0xa4e01e77e01e81e1,0x1e02c2c6e03b7e6a,0x1e0181df11e0dbdb,0xce600fe04e60e088,0xb1e11e1b1e0c4f1b,0x9c00e2c3e00e10ee,0xcf100e10e00b085f,0x3e01e0b1e1b6e01a,0x440e01eeb681dfeb,0xb00661e0441e0600,0x12e26e0204400e4,0xdf113950df0e011e,0xd61df2e01e21e950,0xdf1b1b431df1bde0,0xbacf1b1b741df841,0x11e1b0e0224e05e1,0x2eeb3e01e57e01e,0xeebdbdb1e02c2c9e,0x14e1b5e03eeb2005,0x11e57e05eeb3e00e,0xbf2e520dc71df23e,0xa9f858cf2e569f5b,0x3e562fd41df115b1,0x26f53e1a9f3e58cf,0x61df3e03e598f110,0xb1e02c2c9e010e0f,0xb9e021e0a11e0dbd,0x1b3e011e41df14e1,0x1df351df003fe21e,0x4b403e6b8c0bf0b8,0x51df8c8c1e81e74b,0x6b8c8c77fbaf1cf4,0x6b3e81e71e4b445e,0x7e6b0e8774b4b41e,0xf751df23e10e21e7,0xe10ce10ebcf7291,0xf02fe13ebcf40e14,0xa1e109e1f4f2ebc,0x1df1e11e1b2e0110,0xccf2e1381df2e163,0x15eccf00e146e11e,0xc005e1b6f2eccf5e,0xdbf02e62e5c05c5,0x1df1bb51df2e1ba0,0x3ea7e5c3ea0e1b73,0xdf2851df441e4b44,0xf4ea2c8f111f1c51,0xea50df1ea68fa50d,0x51df0941df1ec0f1,0x2bff7f0121df1cff,0x61df1774b4b41ecb,0xe26ec0f3ecb2e810,0xe81e71e4b443ecb0,0x5b2cf5b15e85ecb3,0x4f261df21e5b112e,0x5b5e87759f59f721,0x2497f4361df0e2ae,0xf23e81e71e59f772,0xb5e823f0ec60df59,0x1df3e12eeb49febe,0xeeb0b0b1c81df186,0xe10eeb581df49f1,0xe2c0b0b00b471df0,0x1df20b0b1bf9c0b0,0x1df1ed50df238fa6,0xdf0e0b1b61df196,0x2eeb0ebeb00b2fd5,0xd61df11e1b2e01e1,0xeb681dfeb02e80e1,0x487f4c61df0e29e,0x30df05e85ec30df0,0xe60e05e8e1f1ec,0xe0ecf0fb0e0dcf3e,0x4ea4036f3e00efb2,0x29db9f244b4b43e6,0x600b1109cacac2e0,0xaa002de81df3e60,0xdf41e04ab0f0ea0e,0xf081dfa61df0ee40,0xe40dfaab0fae7fe0,0x155f10110b110b1e,0xec3f3c92fdcf3c0e,0xf000b0b1e1acf101,0x4fc9f0a6f16efdfc,0xe181861df1ec3f07,0x153fc3f0e0b6efd2,0x3ec3f09f11067f,0x3f15b15b2e133f11,0xdf8ba6f0e1881df3,0x1df1ed9f8b48f081,0xf0e0b1e1b61df196,0x7f176f11a1005fd9,0xed9f11571df19cc,0x1df1104cf4e101e1,0x1e1aaa81dfa10144,0xe61df0e1775541ea,0xb2ea21021df3e121,0xe40efe0ac119c0e0,0xe04e11e401e41e00,0x42e02e41e360df40,0xb0cfe03e40e1003e,0xe010004fe402fef,0x1e421e14e21e12e4,0xe4ee203fe10e22e1,0x770df0371df08e13,0x3e21e421e41e22e4,0xbe21e421e41e20e4,0xe08e23e45e2406f4,0x1e401e41e00e40cf,0xdbdb1e02c2c05fe2,0xe24e06b0e0dcf9e2,0x1df01c9f00281df0,0x9e039f6b9f675fe7,0x20e010e075504f6f,0xb44b0ea1f0e26e6b,0xdf0ecba0fcbcb0e1,0xb9f0d41df06cfe71,0x241df341df141df0,0x3ecba0fcb0e26efb,0x40b71df021177557,0x64b44b446d411011,0x81df11f81df1fcf6,0x20e108af0c9f06b2,0xdf0e6b5e10e00e12,0x2e10e6b1e145ff30,0x81a1f2e11ef30df4,0x3ef30df4143e1616,0x1e40e61e01efb00,0xb2e42efb089f0c9f,0x3e410e4204fe41ef,0xe6b2e12e1b2e01e1,0x502fe6b03fe10e22,0xd2e12e1b2e01e1ee,0x47f2e504fe1212ef,0x1ee542e10588f2e5,0xb6e58bc1fb9f8b1e,0xa102e573f2e5de15,0xfdb552e18bf142e1,0xe22e15e44e15ed9,0x41e10008fe403fe1,0x1df2e10199f2e15e,0x2f5e108fe4ce164,0x882e502fb1fe71df,0xf2e51e12efdee101,0x1fdfdae5daf6e583,0x1df100e21e52e07e,0x58811ae6b07fe1e4,0xfbecffb2e06b6bae,0x281df07e401e60e,0x4aefb1e03efb05cf,0xe1a81df11ae41be,0x41df2e17cf2e15e4,0x44e13e49e12e4115,0xecf01e611de484,0xf07f06609b9b600a,0x7c0f81dffcf09b07,0x1e04eaf3f1ea03cf,0xf581df9b07f07f9b,0x3b3b9babf10f881d,0x1dfa093f260df4ea,0xb9b69b61e9b0eaa8,0xf1155f110e260df9,0xe81df3c03fe1f81d,0xc81df11ec3f3c94f,0x5f2ec3f113efd4e1,0x16ec3f2e1e3f2e16,0xe]) s16_cfg (s16_l_6) s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
set_option maxHeartbeats 0 in
theorem s16_n_7 : 111 = s16_d_7.length := by decide +kernel
def s16_d_8 : List (List Nat) := [[w92,w1,w0,w2,w3,w4],[w11,w1,w0,w2,w3,w4],[w7,w1,w0,w2,w4],[w23,w1,w0,w2,w3,w4],[w15,w1,w0,w2,w3,w4],[w24,w1,w0,w2,w3,w4],[w40,w1,w0,w2,w3,w4],[w113,w1,w0,w2,w3,w4],[w1,w0,w9,w2,w3,w4],[w1,w0,w2,w20,w3,w4],[w1,w0,w2,w5,w3,w4],[w1,w0,w2,w3,w4,w16],[w1,w0,w2,w3,w4,w18],[w1,w0,w2,w3,w4,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 111) (nx := s16_x_7) (decHints s16_P 744 [0x3b16c196f13b0880,0x5e27fa04c0f4f0a0,0x17c05d11f095ffc1,0x801f8fc181e1b2e0,0x7f1e11e27f01f0f0,0xaa0511881102d2e2,0x5c5cec0b4fe0f3b0,0xf30f805eb3f7bdc0,0x5c010f08ad4c0d7,0x6d2e1b0e7bdc7b7b,0xd5c1eb3f1e7b9d1b,0x12fb3f4e7b50f5c0,0xdbd0fdb1eb3f1e7b,0xeb3fabdb51fdb00f,0x71fab31fdbd3fdb0,0x1f7b12f1e7bab81f,0x7bbd7b7b4d2d22f6,0x81e7b3dab41fab0e,0x6f0e848f0e8d5f0e,0x82c0e87b883b0e88,0xfcccdc0f0e8db0e,0x60f8774b4b41e7bc,0xe8774b4b41e7b0e8,0x3b1e77b7b886e7b0,0xec0b6f0a03b15f1e,0xdfe30df1e2cdb0a0,0x1f6c0b2f14f80e30,0xe00e3b15f3b3b089,0xf7c1b72f32f1e1b2,0x81f2ee30df9e3b62,0xe81ee30dfcc034f0,0xe83b8874f0e89af0,0xe82c0e8a0e868f0,0xf7250f82f24e3bdb,0x1b1f177760df760d,0xdf23b3b888e3b88,0x5f7e83d0e860df76,0xf0e83b0e8f5f0e89,0xdb0e82c0e8a0e808,0x5f25b62fa2f5b0e8,0x1e87717f17f729dc,0xf17f725bc2f2801f,0xf17f20e8d2f87717,0x822d4f224d0e650d,0x7f80650df650df2e,0xf8803b0e8e5f8802,0x7fdb86ee9fa0e828,0x9f2e0eb094f00e88,0xeba4f02e884f80ee,0x1f2ee9f1e81ee9f0,0xa2e3b15f1e3b5e86,0xf94f1ef9fa10f24f,0xb3ba2f5d11f25fc4,0xa8e3bf1f3b3b15f3,0x9faaed80fc6f44fa,0x40fe1f26f804f5ef,0xa71f2ef9f864f20f,0x24f01ef9fcdae4f,0xe0af2e7bdc1e7bfb,0x405f40c5f018f01,0xc1f03b4c6f43b07b,0x82ffb23ffb1e0af,0x4805e0af7e7bdc7b,0xb3b1e0af847d043f,0xb05f7b7b0e3bf1f3,0xf6ec4c6f4f3f60e7,0xf56fa4f44b4b497,0xb8e3b1ea3e3bc2ff,0x2f7b7bbd930df4e7,0xf4865e930df0e7be,0xf11e930df848d652,0x8f6b172f32f25fc4,0x1884f81e95f6b6d1,0xe95f6b156f12e8fc,0xf13b1b1f1113f111,0x2f2e95fa0f13b1e1,0x16b6b60f8153f182,0x1be95f21fdda143f,0xd23fcb1e3bfc27f,0x8113f181ea20dfcb,0x6c1e1f158f66fd2f,0xdf1e8ae3b138f36f,0xcbcb811841f2ea20,0x20df54f42fa152f1,0xb134fe4f10e3b9ea,0x4f2153f1245541e7,0xb0f24c143f146f2d,0xe145517b7b4e2f42,0x7b92f13b152f13b2,0xdb12c1db1e52e89e,0xea2c2]) s16_cfg (s16_l_7) s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 14 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 14) (nx := s16_x_8) (decHints s16_P 33 [0x6c40f7b3b01f5d3b,0xf0f4c7dfc1e1af7b,0x3b1e1af7b3b20f3b,0x7b2d2e1af11f3b8d,0x1e1af7c7bec]) s16_cfg (s16_l_8) s16_n_8 rfl (by decide +kernel)
def s16_x_9 := toC16 s16_d_9
theorem s16_n_9 : 1 = s16_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 12442509728149187756
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 6655295901103053916
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 7812738666512280684
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x2e0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 5047486300904244748
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1080880403494997760,3,[0,1],false) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true),(723401728380766730,3,[1,3],false),(1080880403494997760,3,[0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,9,10,14],[0,1,4,5,6,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,10,3,4,7,5,6,11,9,8,13,12,14,17],[15,16,18]]
def s20_d_2 : List (List Nat) := [[0xe0c0e0c0e0c0e0c,w26,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[0xe0c0e0c0e0c0e0c,w26,w0,w3],[w159,w108,w2,w3],[w15,w108,w2,w3],[w108,w26,w35,w2],[w160,w26,w0,w2],[w26,w35,w0,w189],[w26,w35,w138,w2],[w26,w0,w139,w2],[w26,w0,0xf8f0f8f0f8f0f8f0,w3],[w1,w0,0xf8f0f8f0f8f0f8f0,w3],[w1,w0,0xfdf0fdf0fdf0fdf0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 4 [0x404]) s20_cfg (s20_l_2) s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 11 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w159,w26,w0,w2,w3],[w15,w26,w0,w2,w3],[w238,w1,w0,w2,w3],[w108,w26,w0,w2,w3],[w108,w1,w0,w2,w3],[w160,w1,w0,w2,w3],[w211,w26,w0,w2,w3],[w211,w1,w0,w2,w3],[w85,w26,w0,w2,w3],[w233,w1,w0,w2,w3],[w26,w1,w35,w0,w2],[w26,w35,w0,w2],[w26,w0,w138,w2,w3],[w1,w35,w0,w189,w3],[w1,w0,w139,w2,w3],[w1,w0,w189,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 11) (nx := s20_x_3) (decHints s20_P 44 [0x960708501730053,0xe08a1e1226002b6,0xb3000b0140a2e00b,0xe01]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 16 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w89,w1,w0,w2,w3],[w15,w1,w0,w2,w3],[w13,w1,w0,w2,w3],[w32,w0,w2,w3],[w85,w1,w0,w2,w3],[w26,w1,w0,w2,w3],[w26,w0,w2,w3],[w1,w35,w0,w2,w3],[w1,w0,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 16) (nx := s20_x_4) (decHints s20_P 122 [0x220e01e11e0223e1,0x11224b0024e122e0,0xe22e023e02b11215,0x33e122ce09e100,0x622300190e12110b,0x1b0e104e15193e1,0x1e00e12e0845ba0e,0xe03b01b17137e03b,0x22e0221e07b06b2,0xe020e01e21e03e10,0x3]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 9 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 9) (nx := s20_x_5) (decHints s20_P 21 [0x4918101a0b2e1516,0x1e070031]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 1 = s20_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 7234017283807667300
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 7259913376808068288
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (11574427654092267680,3,[1,3],false) := mkSlice (w := 5) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17294086455919964160,3,[0,1],false) := mkSlice (w := 12) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(11574427654092267680,3,[1,3],false),(17294086455919964160,3,[0,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[6,7,10,13,14],[0,1,2,3,4,5,8,9,11,12,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,12,3,4,10,5,6,7,11,8,9,13,15,16],[18,14,17]]
def s22_d_2 : List (List Nat) := [[w26,w35,0xe0c0e0c0e0c0e0c0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[0x20f020f020f020f0,w1,w0,w3],[w159,w108,w2,w3],[w15,w108,w2,w3],[w63,w26,w35,w0],[w108,w26,w35,w2],[0x70f070f070f070f0,w26,w0,w3],[0x70f070f070f070f0,w1,w0,w3],[w160,w26,w0,w2],[w26,w35,w138,w2],[w26,w0,w139,w2],[w26,w0,0xe0c0e0c0e0c0e0c0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 4 [0x4040]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 11 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w159,w26,w0,w2,w3],[w15,w26,w0,w2,w3],[w238,w1,w0,w2,w3],[w63,w1,w35,w0,w3],[w63,w1,w0,w3],[w108,w26,w0,w2,w3],[w108,w1,w0,w2,w3],[w160,w1,w0,w2,w3],[w211,w26,w0,w2,w3],[w211,w1,w0,w2,w3],[w85,w26,w0,w2,w3],[w233,w1,w0,w2,w3],[w26,w1,w35,w0,w2],[w26,w35,w0,w2],[w26,w0,w138,w2,w3],[w1,w0,w139,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 11) (nx := s22_x_3) (decHints s22_P 45 [0x7095010080730053,0x1e122601b060b060,0x300112ba0083e09a,0x40]) s22_cfg (s22_l_3) s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 16 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w15,w1,w0,w2,w3],[w19,w1,w0,w2,w3],[w13,w1,w0,w2,w3],[w32,w0,w2,w3],[w85,w1,w0,w2,w3],[w26,w1,w0,w2,w3],[w26,w0,w2,w3],[w1,w55,w0,w2,w3],[w1,w35,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 16) (nx := s22_x_4) (decHints s22_P 118 [0xe1511225b0024e12,0x22e00e200112e024,0x100e22e023e06b11,0x1160033e122ce09e,0xe11b2230012b0e12,0xe03b0e104e1512b3,0xb2e0112e00b47ba0,0x24e0221e05e17e04,0x86e04b03b17131e0,0x22e02290]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 9 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 9) (nx := s22_x_5) (decHints s22_P 21 [0x1681011b0b2e1419,0x1e0700a51]) s22_cfg (s22_l_5) s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 1 = s22_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 7234681835507597516
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,7,14,15,17,18,21,22,26,29,30],[0,1,4,5,8,9,10,11,12,13,16,19,20,23,24,25,27,28,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1dfe0]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 1 = s23_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 8391460049216894068
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 1 = s24_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 3 := lowSearch s24_B s24_l_2 (by decide +kernel)

def s25_T : Nat := 13310591802206107832
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_2 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 1 = s25_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 3 := lowSearch s25_B s25_l_2 (by decide +kernel)

def s26_T : Nat := 9851774511022115000
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s26_s_0
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 6291624682010466128
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,6,8,9,10,12,14],[0,1,2,3,5,7,11,13,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12657559891761213352
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,8,9,10,11,13,15],[0,1,2,4,6,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 14847468625925557772
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,9,10,11,14,15],[0,1,4,5,6,7,8,12,13])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x3e0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 7957419012188434030
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s30_s_0
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x1e0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 7947848716949155404
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s31_B s21_B s21_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,6,9,10,11,13,14],[0,1,4,5,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x5e0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 1 = s31_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 7800353578555567168
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s32_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (17294086455919964160,3,[0,1],false) := mkSlice (w := 12) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(12249977906276641280,3,[1,2],false),(17294086455919964160,3,[0,1],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[6,10,11,13,14],[0,1,2,3,4,5,7,8,9,12,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,3,12,4,8,6,7,11,9,10,13,5,15,16],[18,14,17]]
def s32_d_2 : List (List Nat) := [[w27,w55,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 1 = s32_d_2.length := rfl
def s32_d_3 : List (List Nat) := [[0x2020202020202020,w119,w2,w3],[w15,w119,w2,w3],[0x2f002f002f002f00,w1,w0,w2],[w212,w27,w55,w0],[w119,w27,w55,w3],[w239,w27,w0,w3],[0x7f007f007f007f00,w27,w0,w2],[0x7f007f007f007f00,w1,w0,w2],[w27,w55,w60,w3],[w27,w0,0xd0d0d0d0d0d0d0d0,w3],[w27,w0,w193,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 1) (nx := s32_x_2) (decHints s32_P 4 [0x3030]) s32_cfg (s32_l_2) s32_n_2 rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 11 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[0x2020202020202020,w27,w0,w2,w3],[w15,w27,w0,w2,w3],[0x2a2a2a2a2a2a2a2a,w1,w0,w2,w3],[w212,w1,w55,w0,w2],[w212,w1,w0,w2],[w119,w27,w0,w2,w3],[w119,w1,w0,w2,w3],[w239,w1,w0,w2,w3],[0x8080808080808080,w27,w0,w2,w3],[0x8080808080808080,w1,w0,w2,w3],[w85,w27,w0,w2,w3],[w187,w1,w0,w2,w3],[w27,w1,w55,w0,w3],[w27,w55,w0,w3],[w27,w0,w60,w2,w3],[w1,w0,0xd0d0d0d0d0d0d0d0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 11) (nx := s32_x_3) (decHints s32_P 45 [0x5083010070540034,0x91e122600b0a0660,0x4001b0190073e08,0x2b]) s32_cfg (s32_l_3) s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 16 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w15,w1,w0,w2,w3],[w19,w1,w0,w2,w3],[w13,w1,w0,w2,w3],[w17,w0,w2,w3],[w85,w1,w0,w2,w3],[w27,w1,w0,w2,w3],[w27,w0,w2,w3],[w1,w55,w0,w2,w3],[w1,w35,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 16) (nx := s32_x_4) (decHints s32_P 128 [0x11221e15b0020e12,0xe24e00e26b11215,0x1e00e121e03e10e0,0xbe013e03e10e00e2,0x1b123e10b0041122,0x511b3e1a224000e1,0x37b90e03b4e100e1,0x2b14be04b2e00e16,0x72e0221e04b03b1,0x1e1003e11e020e08,0x22e0221e0]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 9 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 9) (nx := s32_x_5) (decHints s32_P 22 [0xb1e17101a61318,0x1e02b00950]) s32_cfg (s32_l_5) s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 1 = s32_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 7813301625055767662
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (67555025218437360,3,[0,1],false) := mkSlice (w := 4) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(18374966859414961920,4,[0,1,2],false),(67555025218437360,3,[0,1],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,10,11,13,14],[0,4,7,8,9,12,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 3 3 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,0,2]]
def s33_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 8 [0x4e00e23e0de1]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 1 = s33_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 7813253100515246156
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s34_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (225176545447116,3,[0,2,3],true) := mkSlice (w := 2) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (17361376567555522560,3,[0,1],false) := mkSlice (w := 20) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s34_B s30_B s30_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(18374966859414961920,7,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(47851476196393130,3,[1,2,4],false),(225176545447116,3,[0,2,3],true),(67555025218437360,4,[0,1,4],false),(17361376567555522560,3,[0,1],false),(71776119077928960,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
  · exact s34_s_3
  · exact s34_s_4
  · exact s34_s_5
  · exact s34_s_6
  · exact s34_s_7
  · exact s34_s_8
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(5,[]),(1,[]),(8,[]),(3,[]),(0,[(2,0,1)]),(0,[(0,0,1),(2,2,1)]),(0,[(0,0,3)]),(2,[]),(0,[(2,3,1)]),(0,[(2,3,0)]),(0,[(0,0,1)]),(2,[(0,1,2)]),(0,[(0,1,3)]),(2,[(2,3,1)]),(0,[(2,1,0)]),(0,[(1,0,1)]),(0,[(0,0,1),(2,3,4)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,1,3)]),(0,[(2,2,1)]),(0,[(0,0,3),(2,2,4)]),(0,[]),(0,[(2,1,0),(2,2,4)]),(0,[(0,0,1),(2,2,4)]),(2,[(2,2,1)]),(2,[(0,2,3)]),(0,[(0,1,3),(2,2,4)]),(0,[(2,2,1),(2,0,1)]),(6,[(2,2,1)]),(3,[(2,1,2)]),(3,[(0,1,2)]),(0,[(2,2,1),(0,0,3)]),(2,[(0,1,2),(0,0,2)]),(0,[(2,2,1),(2,0,4)]),(0,[(2,2,1),(1,0,4)]),(0,[(2,3,1),(2,0,4)]),(0,[(2,2,1),(2,3,0)]),(4,[]),(0,[(2,1,0),(2,3,4)]),(0,[(1,0,1),(0,3,4)]),(0,[(0,0,3),(2,3,0)]),(0,[(2,3,1),(1,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(2,0,1),(2,3,4)]),(3,[(2,1,2),(2,0,4)]),(2,[(2,1,2),(2,0,4)]),(2,[(0,1,3),(1,2,4)]),(1,[(2,0,1)]),(0,[(0,0,1),(2,3,1)]),(0,[(0,0,1),(1,0,1)]),(1,[(2,0,2)]),(0,[(2,3,1),(2,3,0)]),(0,[(2,0,1),(0,1,3)]),(2,[(0,1,3),(2,3,1)]),(2,[(0,1,3),(2,2,4)]),(0,[(2,0,1),(2,1,0)]),(0,[(0,0,3),(2,2,4),(2,3,0)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,6,14,17,18,19,21,22,26,27,29,30],[0,1,4,5,7,8,9,10,11,12,13,15,16,20,23,24,25,28,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 60 60 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,2,3,1,4,5,63,9,13,7,61,80,68,60,19,62],[20,15,64,65,66,6,67,32,70,34,11,74,30,31,26,69],[72,18,50,29,48,39,75,79,77,21,71,73,78,36,53,8],[38,35,81,82,49,22,47,76,10,16,87,86,27,59,58,55],[44,33,28,54,51,57,42,56,25,52,37,24,40,43,46,41],[45,85,93,92,88,90,91,12,84,83,89,14,95,17,94,23]]
def s34_d_3 : List (List Nat) := [[w7,w152,w119,w1],[w119,w1,w169,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 2 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w7,0x202a202a202a202a,w64,w0,w4],[w7,w152,w27,w1,w0],[w7,w152,w1,w251,w0],[w7,0x7f7700007f770000,w64,w0,w2],[0x2f222f222f222f22,w64,w0,w2,w4],[w152,w64,w168,w0,w2],[0x8f888f888f888f88,w64,w0,w2,w4],[w27,w1,w0,w169,w4],[w1,w55,w0,w169,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 2) (nx := s34_x_3) (decHints s34_P 6 [0xa00e32b9]) s34_cfg (s34_l_3) s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 9 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w7,0x2022202220222022,w64,w0,w2,w4],[w7,w24,w1,w55,w0,w4],[w7,w24,w1,w251,w0,w4],[w7,w24,w1,w100,w0,w2],[w7,w152,w1,w168,w0,w2],[w7,w152,w1,w0,w2],[w7,0x8088808880888088,w64,w0,w2,w4],[w7,w64,w55,w0,w4],[w7,w129,w0,w4],[w7,w1,w55,w100,w0,w4],[w7,w1,w55,w0,w61,w4],[0x3030f0f03030f0f0,w213,w1,w0,w2,w4],[w213,w24,w1,w0,w2],[w24,0xa2a2a0a0a2a2a0a0,w0,w2,w3,w4],[w24,w129,w0,w2,w3,w4],[0x3c3c3c3c3c3c3c3c,w1,w0,w3,w4],[0x5d5d00005d5d0000,w129,w0,w2,w3,w4],[w64,w168,w0,w2,w4],[0xa2a20000a2a20000,w129,w0,w2,w3,w4],[w129,w100,w0,w2,w3,w4],[w1,w168,w0,w61,w2,w4],[w1,w100,w0,w169,w2,w4],[w1,w0,w169,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 9) (nx := s34_x_4) (decHints s34_P 86 [0xb3b38b33032d907b,0x3399b33b3a4b3e33,0xe32b933eb03d0996,0xb5e30e8c7cbe03d0,0x331120f12e30e01,0xebeb1eac309cab,0xc04e3eb8b1e31eeb,0xe31b3bb02e309c7]) s34_cfg (s34_l_4) s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 23 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w89,w7,w1,w0,w4],[w89,w19,w1,w0,w3,w4],[w89,w24,w1,w0,w2,w3,w4],[w89,w1,w100,w0,w2,w3,w4],[w89,w1,w0,w250,w3,w4],[0xc0ccccc0c0ccccc,w1,w0,w2,w3,w4],[w7,w24,w1,w0,w2,w4],[w7,w64,w0,w2,w4],[w7,w1,w55,w0,w4],[w7,w1,w168,w0,w2,w4],[w7,w1,w100,w0,w2,w4],[w7,w1,w0,w61,w2,w4],[0xf00ff000f00ff00,w1,w0,w2,w4],[w23,w24,w1,w0,w2,w3],[w23,w1,w55,w0,w3,w4],[0x3030f0f03030f0f0,w1,w100,w0,w2,w3,w4],[w213,w1,w100,w0,w2,w4],[w213,w1,w0,w2,w4],[w24,w1,w55,w0,w2,w3,w4],[w24,w1,w251,w0,w2,w3,w4],[w24,w1,w100,w0,w2,w3],[w24,w1,w0,w2,w196,w3,w4],[w212,w1,w0,w2,w4],[0x3f3f00003f3f0000,w1,w0,w2,w3],[0x3f3f00003f3f0000,w1,w0,w2,w3,w4],[w129,w0,w2,w3,w4],[w1,w55,w100,w0,w2,w3,w4],[w1,w55,w0,w5,w3,w4],[w1,0xc0c0ccccc0c0cccc,w0,w2,w3,w4],[w1,w100,w0,w2,0xfcfcf0f0fcfcf0f0,w3,w4],[w1,w0,w83,w2,w4],[w1,w0,0xcfcf0000cfcf0000,w2,w3,w4],[w1,w0,w120,w2,w3,w4],[w1,w0,w2,0xf3f30000f3f30000,w3,w4],[w1,w0,w2,w34,w3,w4],[w1,w0,w2,0xfcfcccccfcfccccc,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 23) (nx := s34_x_5) (decHints s34_P 491 [0xc02fe00e21b8cae0,0xf220e0bc201e35e8,0xc0cfbcb11002e130,0xb0e2ccc4d13111c1,0x1020e0309c201cbc,0x1e50f1e02e140f1e,0x32211222e17703e2,0xd36234b4e31e5d9e,0xc2e00e92e363a5d5,0xcac2bac9b1e32e0d,0xbb2e99e3bb5e30ee,0xbe91e380db023c2,0xc6d0e0a334c3e20e,0x3e6d32e00b00b0d,0x7e388b37b3e34e80,0x63e35e60f7e38d7d,0xb00b2e061e34c3,0x331e0db003e2d330,0x70f00fe05e3883db,0xe44e12117e31e29e,0x90f331122e180f10,0xcb11000e12090f,0x1149d9d0e10e40e2,0x13ead330e5bfca0f,0xfe01e15c11fc000e,0xe45c2e41e0bead00,0xb1101a1446b112c1,0xc1e12eb0f14b1446,0xd2116c0f5c4110e1,0xd0f00fe00e1c3fb0,0x22e11e6c5e40e0ce,0xe3b0e2ae6c1e3b0e,0x1e3b0e22e11e6c26,0xe3b3e21e10e6c0e1,0xbdbd1d3e02eab7c1,0x5e00cbdbdcc5e0cd,0x1445b00ecb5e01b,0xc0200e0fe0f4c082,0x7e03ef0f11003e2b,0x9d211001e10023e1,0xe22e0de01f331c1c,0xe13e11f9e03e4000,0x1e21f3e207700e26,0x2e17717e00e102e1,0x41fce04e11e31f00,0xf4e00e735e06e13e,0x1e213e23e1221e51,0x2e1770]) s34_cfg (s34_l_5) s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
set_option maxHeartbeats 0 in
theorem s34_n_6 : 36 = s34_d_6.length := by decide +kernel
def s34_d_7 : List (List Nat) := [[w89,w1,w0,w2,w3,w4],[w7,w1,w0,w2,w4],[w23,w1,w0,w2,w3,w4],[w19,w1,w0,w2,w3,w4],[w24,w1,w0,w2,w3,w4],[w1,w55,w0,w2,w3,w4],[w1,w100,w0,w2,w3,w4],[w1,w0,w250,w2,w3,w4],[w1,w0,w2,w5,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 36) (nx := s34_x_6) (decHints s34_P 273 [0xbe00e261fab06eab,0xe000feab71f00e2c,0xb5e04b2c2c62e0a2,0xfc0bb2eec5e07b02,0x1b2beec1e37704c0,0xdd1e39b33db22b00,0xe091f0e081f0e05e,0xe55e00c000fedd2a,0xe05eed2e49e00d2,0x40e2a1f022e3c4e2,0xc2a2e2deedb1f0e2,0xefb1e3c7e21e11e3,0x6b2cc0107d210e45,0x14b11ddefb50b15e,0xb2e6b1e510b11e6b,0xfec1f2e6b50d2e59,0x28d022e84e20e008,0xfd2e1fd1f1e2551e,0x21dcbcb00f1e82e2,0xe4d1e80c2e21b84e,0xbc010f1f210e408f,0xf50b1dc5bcd6e5b2,0x5b0b3e51e5b16100,0xe206fe02f5e5db2e,0x10f27b3e28b212f0,0xe05c026e10f4e51e,0xe22f0e4001e53e22,0xe11e0223e0fd006f,0x3e040e032f04fe01]) s34_cfg (s34_l_6) s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 9 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 9) (nx := s34_x_7) (decHints s34_P 21 [0xb1e762b1b8bde42f,0x74b55bba2e77b559,0x1e]) s34_cfg (s34_l_7) s34_n_7 rfl (by decide +kernel)
def s34_x_8 := toC16 s34_d_8
theorem s34_n_8 : 1 = s34_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 12319784765669026552
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,4,5,6,7,9,11,13,15],[0,1,2,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 1 = s35_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 6156514631573591408
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[4,5,6,8,10,12,14],[0,1,2,3,7,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 8970181431921507452
def s37_R : List Nat := [0,1,2]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s37_B s0_B s0_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s37_s_0
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := s37_t.mts.map (Nat.pow 2)
def s37_QM : List Nat := s37_t.xts.map (Nat.pow 2)
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1e0]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 1 = s37_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 6799976246779207262
def s38_R : List Nat := [0,1,2]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s38_B s0_B s0_L (by decide +kernel)
def s38_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s38_s_0
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := s38_t.mts.map (Nat.pow 2)
def s38_QM : List Nat := s38_t.xts.map (Nat.pow 2)
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [0x1e0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 1 = s38_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 6808420624931511932
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s39_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s39_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s39_B s37_B s37_L (by decide +kernel)
def s39_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s39_s_0
  · exact s39_s_1
  · exact s39_s_2
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,3,4,5,6,9,10,11,12,14],[0,1,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := s39_t.mts.map (Nat.pow 2)
def s39_QM : List Nat := s39_t.xts.map (Nat.pow 2)
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 3 3 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0,1,2]]
def s39_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 6 [0x1e27e1be0]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 1 = s39_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T : Nat := 6629399808102652928
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[10,11,12,14],[0,1,2,3,4,5,6,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := s40_t.mts.map (Nat.pow 2)
def s40_QM : List Nat := s40_t.xts.map (Nat.pow 2)
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := []
def s40_d_3 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
def s40_x_3 := toC16 s40_d_3
theorem s40_n_3 : 1 = s40_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def s41_T : Nat := 6655757833425780860
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s41_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s41_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s41_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) s41_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s41_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_5 : SliceProp true s41_R s41_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s41_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_6 : SliceProp true s41_R s41_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s41_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_7 : SliceProp true s41_R s41_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s41_B s38_B s38_L (by decide +kernel)
def s41_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(3689348814741910323,7,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false),(1095216660735,4,[0,1,2],false),(71776119077928960,4,[0,1,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  simp only [s41_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s41_s_0
  · exact s41_s_1
  · exact s41_s_2
  · exact s41_s_3
  · exact s41_s_4
  · exact s41_s_5
  · exact s41_s_6
  · exact s41_s_7
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(2,[]),(0,[(1,2,3)]),(0,[(2,3,2)]),(0,[(2,3,1)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(0,1,3)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(1,[(0,1,3)]),(1,[(2,3,2)]),(1,[(2,3,1)]),(1,[(2,1,3)]),(1,[(1,1,3)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(0,[]),(1,[(1,1,3),(0,0,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(1,0,4)]),(1,[]),(4,[]),(5,[]),(0,[(1,2,3),(1,1,2)]),(1,[(1,2,3),(1,1,2)]),(3,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[2,3,4,5,6,17,18,19,20,22,26,27,28,30],[0,1,7,8,9,10,11,12,13,14,15,16,21,23,24,25,29,31])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := s41_t.mts.map (Nat.pow 2)
def s41_QM : List Nat := s41_t.xts.map (Nat.pow 2)
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 29 29 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0,1,2,24,7,31,20,6,15,9,17,4,13,5,14,12],[32,30,29,28,21,26,27,25,22,8,10,18,16,3,11,19],[23,34,33,35,36]]
def s41_d_6 : List (List Nat) := [[w241,w0,w2,w3,w4],[w1,w0,w2,0xfff0ff00fff0ff00,w4],[w1,w0,w2,w14,w4,w50],[w1,w2,0xfcfcccccfcfccccc,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 38 [0xe19e65e148b441e6,0xbab02fe01e2de9b9,0xe10ecb3e0bbbba,0x9e09e2dedb1e10e]) s41_cfg (LevelN_nil true s41_T 5) rfl rfl (by decide +kernel)
def s41_x_6 := toC16 s41_d_6
theorem s41_n_6 : 4 = s41_d_6.length := rfl
def s41_d_7 : List (List Nat) := [[0xf0f00000f0f0,w1,w0,w2,w3,w4],[0xf000f000f000f0,w1,w0,w2,w3,w4],[w8,w1,w0,w2,w3,w4],[w23,w1,w0,w2,w3,w4],[w1,w0,w250,w2,w3,w4],[w1,w0,w2,w3,w14,w4],[w1,w0,w2,w3,w4,w91],[w1,w0,w2,w3,w4,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_7 : LevelN true s41_T 7 s41_d_7 := levelStep_fast (nl := 4) (nx := s41_x_6) (decHints s41_P 156 [0x8de75e13e25e85e7,0xe25ea5e92e07e29e,0x9eade9000e10e232,0x5e0b2e00e20e03e2,0xb4e100110e05e1b,0xe3b5e2bce09e1bde,0x9e3bde2b6e02e15,0x1e4b06feeb2e028e,0xe06b04e2ee4b05b0,0xc06fefb6e027e032,0x114e021e302fe0,0x1e1003305000e2,0x1c0e42e17b100fe4,0xe15e03e122e102fe,0x50004fe3c08fe2c6,0xbe01e17e0]) s41_cfg (s41_l_6) s41_n_6 rfl (by decide +kernel)
def s41_x_7 := toC16 s41_d_7
theorem s41_n_7 : 8 = s41_d_7.length := rfl
def s41_d_8 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_8 : LevelN true s41_T 8 s41_d_8 := levelStep_fast (nl := 8) (nx := s41_x_7) (decHints s41_P 16 [0x7c36b6c39e5cde4c,0x539c35b7b8c]) s41_cfg (s41_l_7) s41_n_7 rfl (by decide +kernel)
def s41_x_8 := toC16 s41_d_8
theorem s41_n_8 : 1 = s41_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 9 := lowSearch s41_B s41_l_8 (by decide +kernel)

def s42_T : Nat := 6221254864074593878
def s42_R : List Nat := [0,1,2]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s42_B s0_B s0_L (by decide +kernel)
def s42_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  simp only [s42_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s42_s_0
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,4,6],[0,3,5,7])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := s42_t.mts.map (Nat.pow 2)
def s42_QM : List Nat := s42_t.xts.map (Nat.pow 2)
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0]]
def s42_d_3 : List (List Nat) := [[w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [0x2e0]) s42_cfg (LevelN_nil true s42_T 2) rfl rfl (by decide +kernel)
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 1 = s42_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 4 := lowSearch s42_B s42_l_3 (by decide +kernel)

def s43_T : Nat := 6229699242226898548
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s43_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s43_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s43_B s21_B s21_L (by decide +kernel)
def s43_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  simp only [s43_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s43_s_0
  · exact s43_s_1
  · exact s43_s_2
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[2,4,5,6,9,10,12,14],[0,1,3,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := s43_t.mts.map (Nat.pow 2)
def s43_QM : List Nat := s43_t.xts.map (Nat.pow 2)
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0,1,2]]
def s43_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 6 [0x1e29e1be0]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 1 = s43_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T : Nat := 8393711883390841980
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s44_B s11_B s11_L (by decide +kernel)
def s44_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  simp only [s44_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s44_s_0
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[2,3,4,5,6,10,12,13,14],[0,1,7,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := s44_t.mts.map (Nat.pow 2)
def s44_QM : List Nat := s44_t.xts.map (Nat.pow 2)
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_4 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x5e0]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4 := toC16 s44_d_4
theorem s44_n_4 : 1 = s44_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def s45_T : Nat := 6223506698248541790
def s45_R : List Nat := [0,1,2,3]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s45_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_1 : SliceProp true s45_R s45_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s45_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_s_2 : SliceProp true s45_R s45_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s45_B s0_B s0_L (by decide +kernel)
def s45_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14355442858917939,3,[0,2],false)]
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := by
  intro s hs
  simp only [s45_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s45_s_0
  · exact s45_s_1
  · exact s45_s_2
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[1,2,3,4,6,9,10,12,14],[0,5,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := s45_t.mts.map (Nat.pow 2)
def s45_QM : List Nat := s45_t.xts.map (Nat.pow 2)
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 3 3 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0,1,2]]
def s45_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_l_5 : LevelN true s45_T 5 s45_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 14 [0xe03e1221e01e11e0,0x1e15]) s45_cfg (LevelN_nil true s45_T 4) rfl rfl (by decide +kernel)
def s45_x_5 := toC16 s45_d_5
theorem s45_n_5 : 1 = s45_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 6 := lowSearch s45_B s45_l_5 (by decide +kernel)

def s46_T : Nat := 6223539812446401660
def s46_R : List Nat := [0,1,2,3,4]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s46_s_0 : SliceProp true s46_R s46_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s46_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_1 : SliceProp true s46_R s46_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s46_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_2 : SliceProp true s46_R s46_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s46_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_3 : SliceProp true s46_R s46_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s46_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_4 : SliceProp true s46_R s46_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s46_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_5 : SliceProp true s46_R s46_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s46_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s46_s_6 : SliceProp true s46_R s46_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s46_B s19_B s19_L (by decide +kernel)
def s46_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(14355442858917939,4,[0,2,4],false)]
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := by
  intro s hs
  simp only [s46_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s46_s_0
  · exact s46_s_1
  · exact s46_s_2
  · exact s46_s_3
  · exact s46_s_4
  · exact s46_s_5
  · exact s46_s_6
def s46_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(0,[]),(0,[(2,3,0)]),(5,[]),(0,[(1,0,1)]),(5,[(1,1,2)]),(4,[]),(3,[(1,1,2)]),(3,[]),(2,[]),(1,[]),(3,[(2,3,1)])]
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[2,3,4,5,6,10,12,13,14,17,18,19,20,22,25,26,28,30],[0,1,7,8,9,11,15,16,21,23,24,27,29,31])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := s46_t.mts.map (Nat.pow 2)
def s46_QM : List Nat := s46_t.xts.map (Nat.pow 2)
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 12 12 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0,5,2,10,7,9,8,3,6,11,4,1,13,12]]
def s46_d_6 : List (List Nat) := [[w24,w1,w0,w2,w3],[w1,w0,w2,w5,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_6 : LevelN true s46_T 6 s46_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 33 [0x99e0be27e80e13e2,0x10e00e30e09ea00e,0xe11e42e01e40e00e,0x1]) s46_cfg (LevelN_nil true s46_T 5) rfl rfl (by decide +kernel)
def s46_x_6 := toC16 s46_d_6
theorem s46_n_6 : 2 = s46_d_6.length := rfl
def s46_d_7 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s46_l_7 : LevelN true s46_T 7 s46_d_7 := levelStep_fast (nl := 2) (nx := s46_x_6) (decHints s46_P 18 [0x661e5301b002fe0b,0x5e752e62b2e7]) s46_cfg (s46_l_6) s46_n_6 rfl (by decide +kernel)
def s46_x_7 := toC16 s46_d_7
theorem s46_n_7 : 1 = s46_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 8 := lowSearch s46_B s46_l_7 (by decide +kernel)

def s47_T : Nat := 6222943739705054812
def s47_R : List Nat := [0,1,2,3]
def s47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s47_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_1 : SliceProp true s47_R s47_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s47_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s47_s_2 : SliceProp true s47_R s47_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s47_B s19_B s19_L (by decide +kernel)
def s47_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  simp only [s47_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s47_s_0
  · exact s47_s_1
  · exact s47_s_2
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[2,3,4,6,9,10,12,14],[0,1,5,7,8,11,13,15])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := s47_t.mts.map (Nat.pow 2)
def s47_QM : List Nat := s47_t.xts.map (Nat.pow 2)
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[1,0,2]]
def s47_d_5 : List (List Nat) := [[w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s47_l_5 : LevelN true s47_T 5 s47_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 8 [0x3e01e23e0be1]) s47_cfg (LevelN_nil true s47_T 4) rfl rfl (by decide +kernel)
def s47_x_5 := toC16 s47_d_5
theorem s47_n_5 : 1 = s47_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 6 := lowSearch s47_B s47_l_5 (by decide +kernel)

def s48_T : Nat := 6222976329916904448
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (12297829382473034410,8,[1,2,3,4],false) := mkSlice (w := 1) s48_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s48_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_2 : SliceProp true s48_R s48_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s48_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_3 : SliceProp true s48_R s48_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s48_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_4 : SliceProp true s48_R s48_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s48_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_5 : SliceProp true s48_R s48_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s48_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_6 : SliceProp true s48_R s48_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s48_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_7 : SliceProp true s48_R s48_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s48_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_8 : SliceProp true s48_R s48_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s48_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_9 : SliceProp true s48_R s48_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s48_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_10 : SliceProp true s48_R s48_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s48_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_11 : SliceProp true s48_R s48_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s48_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_12 : SliceProp true s48_R s48_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s48_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_13 : SliceProp true s48_R s48_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s48_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_14 : SliceProp true s48_R s48_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s48_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_15 : SliceProp true s48_R s48_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s48_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_16 : SliceProp true s48_R s48_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s48_B s42_B s42_L (by decide +kernel)
def s48_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4],false),(3689348814741910323,7,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(3472328296227680304,3,[0,3,4],false),(868082074056920076,3,[0,3,4],false),(3674993371882992384,4,[0,2,4],false),(3689292520605548544,4,[0,2,3],false),(1080880403494997760,4,[0,1,4],false),(1085086035472220160,4,[0,1,3],false),(71776119077928960,3,[0,1,2],false),(280375465148160,3,[0,1,2],false),(18374686483949813760,4,[0,1,2],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  simp only [s48_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s48_s_0
  · exact s48_s_1
  · exact s48_s_2
  · exact s48_s_3
  · exact s48_s_4
  · exact s48_s_5
  · exact s48_s_6
  · exact s48_s_7
  · exact s48_s_8
  · exact s48_s_9
  · exact s48_s_10
  · exact s48_s_11
  · exact s48_s_12
  · exact s48_s_13
  · exact s48_s_14
  · exact s48_s_15
  · exact s48_s_16
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(13,[]),(16,[]),(14,[]),(15,[]),(12,[]),(8,[]),(11,[]),(9,[]),(16,[(1,1,2)]),(5,[]),(1,[]),(3,[]),(4,[]),(1,[(0,2,3)]),(1,[(2,3,1)]),(3,[(2,2,1)]),(2,[]),(3,[(0,2,3)]),(1,[(2,2,1)]),(7,[]),(0,[]),(10,[(0,0,2)]),(3,[(2,3,1)]),(0,[(1,0,1),(2,3,4)]),(0,[(1,0,1),(2,2,4)]),(1,[(0,1,2)]),(7,[(1,0,1)]),(13,[(0,0,2)]),(0,[(1,2,3),(2,4,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(0,2,4)]),(0,[(0,2,3),(2,4,1)]),(0,[(1,0,1)]),(0,[(1,2,3),(2,4,0)]),(0,[(0,2,3),(2,4,0)]),(1,[(0,1,3)]),(3,[(0,1,3)]),(6,[(1,0,1)]),(0,[(1,0,1),(2,2,0)]),(0,[(2,2,1),(2,2,3)]),(0,[(2,2,1),(2,3,4)]),(0,[(2,3,1),(2,2,4)]),(0,[(2,3,2),(1,1,4)]),(0,[(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,2,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(2,3,1)]),(0,[(1,1,3)]),(0,[(2,2,1)]),(0,[(2,2,3),(1,1,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(1,0,1),(2,3,1)]),(0,[(1,1,3),(2,4,0)]),(0,[(1,0,3),(2,4,1)]),(0,[(2,2,0)]),(0,[(2,3,0),(2,2,4)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,3,0)]),(0,[(1,2,3),(2,2,1)]),(0,[(2,3,2)]),(0,[(2,2,3)]),(0,[(1,0,2)]),(0,[(2,3,0),(2,3,2)]),(0,[(2,3,1),(1,0,4)]),(0,[(2,2,1),(1,0,4)]),(3,[(0,0,2)]),(0,[(1,1,2)]),(0,[(0,2,3),(1,0,4)]),(0,[(1,0,3),(0,2,4)]),(3,[(0,1,2)]),(1,[(0,0,3)]),(0,[(2,2,0),(2,3,4)]),(0,[(1,2,3),(2,3,0)]),(0,[(1,0,1),(1,1,2)]),(6,[]),(0,[(1,0,1),(1,0,3)]),(0,[(1,0,3),(2,3,2)]),(0,[(2,3,2),(1,0,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(1,1,2),(2,4,0)]),(0,[(2,3,0),(1,1,4)]),(0,[(2,2,0),(1,1,4)]),(0,[(1,0,3)]),(11,[(2,2,1)]),(0,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(2,4,3)]),(0,[(1,0,1),(2,3,2)]),(0,[(1,1,2),(2,2,3)]),(0,[(2,3,1),(2,2,1)]),(0,[(1,0,1),(2,2,3)]),(0,[(2,3,0),(2,2,0)]),(0,[(1,0,1),(1,3,4)]),(0,[(2,2,0),(2,3,1)]),(0,[(2,3,0),(2,2,1)]),(12,[(2,2,1)]),(0,[(1,0,1),(1,2,4)]),(1,[(0,1,2),(2,3,1)]),(1,[(0,1,3),(2,2,4)]),(0,[(1,0,2),(2,3,1)]),(0,[(1,1,3),(2,2,0)]),(0,[(1,0,3),(2,2,1)]),(0,[(1,2,3),(2,4,1),(1,0,1)]),(0,[(1,2,3),(2,4,0),(1,0,1)]),(0,[(1,0,1),(0,2,3),(1,0,5)]),(0,[(2,3,0),(1,2,3),(2,2,1)]),(0,[(2,2,0),(1,0,1),(2,3,1)]),(0,[(2,2,0),(1,0,1),(2,5,2)]),(3,[(0,1,2),(2,3,4)]),(0,[(2,3,1),(2,3,2)]),(0,[(2,2,0),(2,2,3)]),(0,[(1,1,2),(2,3,0)]),(0,[(2,2,0),(2,3,0),(1,1,5)]),(0,[(1,0,1),(1,0,3),(2,3,2)]),(0,[(1,0,1),(1,1,2),(2,2,3)]),(0,[(2,2,3),(1,1,4),(1,0,1)]),(0,[(1,0,1),(0,2,3),(1,1,5)]),(0,[(2,3,1),(1,0,1),(2,5,3)]),(0,[(1,0,1),(1,1,2),(0,3,5)]),(0,[(1,0,1),(1,0,3),(0,2,5)]),(0,[(1,0,1),(0,2,4),(2,2,0)]),(10,[(2,0,2)]),(0,[(1,0,1),(0,2,4),(2,3,2)]),(0,[(1,0,1),(0,3,4),(2,2,3)]),(0,[(1,0,1),(0,3,4),(2,3,1)]),(0,[(1,0,1),(0,2,4),(2,3,1)]),(13,[(2,0,2)]),(12,[(2,0,2)]),(0,[(1,0,1),(0,2,4),(1,1,2)]),(11,[(2,0,2)]),(0,[(1,0,1),(0,3,4),(1,0,3)]),(3,[(0,1,3),(2,2,1)]),(0,[(2,3,2),(1,0,4),(1,0,1)]),(0,[(1,0,1),(0,3,4),(0,2,3)]),(0,[(1,0,1),(0,2,4),(0,2,3)]),(0,[(2,3,0),(2,2,4),(2,2,1)]),(0,[(2,2,1),(2,3,4),(2,3,0)]),(0,[(2,2,1),(2,3,4),(1,0,3)]),(12,[(0,0,2)]),(0,[(2,3,0),(2,2,4),(1,1,2)]),(11,[(0,0,2)]),(0,[(1,0,1),(0,3,4),(2,2,0)]),(5,[(2,3,2),(2,0,4)]),(0,[(1,1,2),(2,1,0),(2,2,3)]),(0,[(1,0,3),(2,0,1),(2,3,2)])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[10,12,13,14,18,19,20,22,25,26,28,30],[0,1,2,3,4,5,6,7,8,9,11,15,16,17,21,23,24,27,29,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := s48_t.mts.map (Nat.pow 2)
def s48_QM : List Nat := s48_t.xts.map (Nat.pow 2)
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 149 149 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0,1,3,4,6,5,2,7,8,9,10,17,12,11,13,21],[20,14,27,16,18,15,38,19,22,23,28,36,152,153,157,161],[149,155,168,170,26,33,150,151,156,159,164,77,172,32,24,154],[158,160,176,178,181,35,162,166,167,195,25,37,39,165,163,194],[184,177,199,182,188,193,196,222,186,238,171,229,40,216,212,173],[236,183,237,198,221,224,225,227,235,206,187,226,228,211,215,185],[210,201,99,86,230,189,190,197,231,218,180,223,203,205,232,233],[247,243,239,202,204,191,179,207,208,209,245,248,250,41,65,72],[29,34,68,246,249,217,102,200,31,192,30,96,175,174,240,234],[169,242,241,219,220,213,214,244,287,291,105,115,73,261,262,44],[125,117,118,101,112,109,110,128,124,79,87,92,100,90,108,114],[94,292,42,113,91,297,98,256,61,46,97,103,54,56,116,104],[82,251,75,55,43,298,293,266,263,264,265,299,294,275,273,274],[301,296,300,48,295,76,63,62,51,49,57,60,69,85,47,148],[147,146,121,127,111,126,131,142,139,130,129,106,145,135,133,144],[140,107,143,141,138,137,119,132,122,120,136,134,123,281,276,277],[284,267,268,280,288,269,270,254,255,93,259]]
def s48_d_4 : List (List Nat) := [[w80,w133,w39,w5,w4],[w80,w39,w0,w34,w5],[w8,w123,w37,w5,w3],[w8,w37,w2,w30,w5],[w217,w39,w0,w5,w4],[w218,w37,w2,w5,w3],[w123,0xa8a88888a8a88888,w5,w3,w4],[w123,w37,w34,w5,w3],[w23,w13,w1,w30,w34],[w133,0xa8a0a8a0a8a0a8a0,w5,w3,w4],[w133,w39,w30,w5,w4],[w26,w113,w0,w2,w132],[w39,w0,w30,w34,w4],[w39,w0,w173,w5,w4],[w39,0xeeeccccceeeccccc,w5,w3,w4],[w37,w2,w30,w34,w3],[w37,w2,w25,w5,w3],[w37,0xfaf0f8f0faf0f8f0,w5,w3,w4],[w1,w0,w30,w34,w171],[w1,w2,w30,w34,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_4 : LevelN true s48_T 4 s48_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 10 [0xfbfb77dbdb5599]) s48_cfg (LevelN_nil true s48_T 3) rfl rfl (by decide +kernel)
def s48_x_4 := toC16 s48_d_4
theorem s48_n_4 : 20 = s48_d_4.length := rfl
def s48_d_5 : List (List Nat) := [[w122,w23,w13,w1,w5,w3],[w122,w175,w1,w0,w2,w3],[w80,w133,w39,w0,w2,w4],[w80,w39,w0,w5,w4],[w80,w1,w0,w34,w5,w14],[0xfffc0000fffc,w29,w1,w0,w2,w3],[w22,w23,w13,w1,w5,w4],[w22,w176,w1,w0,w2,w4],[w8,w123,w37,w0,w2,w3],[w8,w37,w2,w5,w3],[w8,w1,w2,w30,w5,w18],[0xff00fc00ff00fc,w29,w1,w0,w2,w4],[0x202020002020200,w109,w0,w2,w3,w4],[0x20202aa020202aa,w1,w0,w2,w3,w4],[0x202aa020202aa02,w1,w0,w2,w3,w4],[w179,w1,w0,w2,w3,w4],[0x2aaaaaa02aaaaaa,w1,w0,w2,w3,w4],[w217,w1,w0,w5,w14,w4],[w174,w11,w154,w1,w3,w4],[w174,w153,w15,w1,w3,w4],[0x303fcfc0303fcfc,w1,w0,w2,w34,w3],[0x303fcfc0303fcfc,w1,w0,w2,w3],[0x3fc03fc03fc03fc,w1,w0,w2,w30,w4],[0x3fc03fc03fc03fc,w1,w0,w2,w4],[w218,w1,w2,w5,w3,w18],[0x80aaaaa080aaaaa,w1,w0,w2,w3,w4],[0x8aa0aaa08aa0aaa,w1,w0,w2,w3,w4],[w123,w37,w0,w5,w3,w4],[w123,w37,w5,w3,w4],[0xa0a0a000a0a0a00,w109,w0,w5,w3,w4],[w11,w1,w0,w132,w3,w4],[w89,w254,w37,w2,w3,w4],[w23,w13,w1,w30,w5,w4],[w23,w13,w1,w34,w5,w3],[w23,w1,w0,w30,w34,w3],[w23,w1,w36,w5,w3,w4],[w153,w256,w1,w0,w3,w4],[0x2022aaaa2022aaaa,w1,w0,w2,w3,w4],[0x20aa22aa20aa22aa,w1,w0,w2,w3,w4],[w133,w39,w2,w5,w3,w4],[w133,w39,w5,w3,w4],[0x2222220022222200,w109,w2,w5,w3,w4],[w15,w1,w2,w132,w3,w4],[w19,w253,w39,w0,w3,w4],[w13,w1,w2,w30,w34,w4],[w13,w1,w170,w5,w3,w4],[w154,w256,w1,w2,w3,w4],[0x8880aaa08880aaa0,w39,w0,w2,w3,w4],[0x888aaaaa888aaaaa,w1,w0,w2,w3,w4],[0x88aa8aaa88aa8aaa,w1,w0,w2,w3,w4],[0xa0a2aaaaa0a2aaaa,w1,w0,w2,w3,w4],[0xa0aa8088a0aa8088,w37,w0,w2,w3,w4],[0xa0aaa2aaa0aaa2aa,w1,w0,w2,w3,w4],[0xa888aa88a888aa88,w1,w0,w2,w3,w4],[0xa8a0a8a0a8a0a8a0,w39,w0,w5,w3,w4],[0xa8a0aaa0a8a0aaa0,w1,w0,w2,w3,w4],[0xa8a88888a8a88888,w37,w2,w5,w3,w4],[0xa8a8a800a8a8a800,w109,w0,w2,w3,w4],[0xa8a8a800a8a8a800,w1,w0,w2,w3,w4],[w29,w1,w0,w2,w177,w4],[w29,w1,w0,w2,w3,w178],[w256,w1,w0,w2,w3,w4],[0xa8a8aaa8a8a8aaa8,w1,w0,w2,w3,w4],[w175,w1,w0,w2,w34,w3],[0xa8aa8888a8aa8888,w1,w0,w2,w3,w4],[0xa8aaa0a0a8aaa0a0,w1,w0,w2,w3,w4],[w111,w1,w0,w2,w3,w4],[w176,w1,w0,w2,w30,w4],[0xa8aaaaaaa8aaaaaa,w1,w0,w2,w3,w4],[w254,w37,w2,w5,w3,w4],[w26,w1,w0,w2,w173,w4],[w26,w1,w0,w2,w132,w4],[w253,w39,w0,w5,w3,w4],[w39,w216,w0,w2,w4],[w39,w0,0xeeeccccceeeccccc,w2,w3,w4],[w39,w0,w30,w5,w4],[w39,w0,w34,w5,w3,w4],[w110,w1,w0,w2,w30,w4],[w110,w0,w2,w30,w4],[w113,w1,w0,w2,w25,w3],[w113,w1,w0,w2,w132,w3],[w37,w0,w2,w93,w3],[w37,w0,w2,0xfaf0f8f0faf0f8f0,w3,w4],[w37,w2,w30,w5,w3,w4],[w37,w2,w34,w5,w3],[w255,w1,w0,w2,w34,w3],[w255,w0,w2,w34,w3],[w109,w0,0xcecececccecececc,w2,w3,w4],[w109,w0,w2,0xf2f2f2f0f2f2f2f0,w3,w4],[w1,w0,w2,w30,w34,w65],[w1,w0,w2,w30,w178],[w1,w0,w2,w30,w178,w4],[w1,w0,w2,w34,w177],[w1,w0,w2,w34,w177,w3],[w1,w0,w30,w34,w14,w4],[w1,w0,w30,w5,w171,w4],[w1,w0,w34,w5,w3,w171],[w1,w0,w173,w5,w14,w4],[w1,w2,w30,w34,w3,w18],[w1,w2,w30,w5,w172,w4],[w1,w2,w25,w5,w3,w18],[w1,w2,w34,w5,w172,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := levelStep_fast (nl := 20) (nx := s48_x_4) (decHints s48_P 208 [0xbb5c099bd0e95c36,0xcc26bcfbbc1efbbb,0xb7b7bcc19920f0e9,0x1022c001cdb1c1ed,0x19977117b7734d01,0xe0cc7b7bdc7b6c1,0xbb5500e3cdb4af11,0xbbecbb5d99005500,0x3cdb5af000e15cbb,0xc715d506af156f00,0xb5bbfbfb66f11cd6,0xbdb76f0030f7b6d4,0xec0db30f6002e36d,0xc2c1e944c3e90e50,0xdb6d4b77b4500bc4,0xc4d1e9fbcd63e126,0xbfc3e90e71dc11cf,0x11454500440b4110,0xddd1dd554c0b40b4,0xc020f7c7c77fcbdd,0x7]) s48_cfg (s48_l_4) s48_n_4 rfl (by decide +kernel)
def s48_x_5 := toC16 s48_d_5
set_option maxHeartbeats 0 in
theorem s48_n_5 : 102 = s48_d_5.length := by decide +kernel
def s48_d_6_0 : List (List Nat) := [[w122,w124,w1,w0,w2,w3],[w122,w23,w1,w0,w5,w3],[w122,w13,w1,w2,w5,w3,w4],[w122,w1,w0,w2,w5,w65,w3],[w80,w13,w1,w2,w5,w3,w4],[w80,w39,w0,w2,w4],[w80,w1,w0,w2,w34,w5,w3],[w80,w1,w0,w2,w34,w3],[w80,w1,w0,w5,w14,w4],[0xfffc0000fffc,w1,w0,w2,w5,w3],[w22,w116,w1,w0,w2,w4],[w22,w23,w1,w0,w5,w3,w4],[w22,w13,w1,w2,w5,w4],[w22,w1,w0,w2,w5,w65,w4],[0xfcfcfc00fcfcfc,w1,w0,w2,w5,w3,w4],[w8,w23,w1,w0,w5,w3,w4],[w8,w37,w0,w2,w3],[w8,w1,w0,w2,w30,w5,w4],[w8,w1,w0,w2,w30,w4],[w8,w1,w2,w5,w3,w18],[0xff00fc00ff00fc,w1,w0,w2,w5,w4],[0x300000003000000,w1,w0,w2,w3,w4],[w116,w23,w1,w0,w3,w4],[w116,w1,w0,w2,w30,w4],[w116,w1,w0,w2,w34,w3,w4],[w217,w1,w0,w2,w5,w3,w4],[w217,w1,w0,w2,w3,w4],[w124,w13,w1,w2,w3,w4],[w124,w1,w0,w2,w30,w3,w4],[w124,w1,w0,w2,w34,w3],[w174,w153,w1,w0,w3,w4],[w174,w154,w1,w2,w3,w4],[w174,w1,w0,w2,w3,w4],[w218,w1,w0,w2,w5,w3,w4],[w218,w1,w0,w2,w3,w4],[w123,w37,w0,w2,w3,w4],[0xa0a0a000a0a0a00,w109,w0,w2,w3,w4],[0xf000c000f000c00,w1,w0,w2,w3,w4],[w7,w99,w1,w0,w3,w4],[w7,w24,w1,w0,w2,w50],[w7,0xa0aaaaaaa0aaaaaa,w1,w0,w2,w3,w4],[w7,w176,w1,w0,w2,w3,w4],[w7,w37,w0,w2,w3,w4],[w7,0xaaaaa0aaaaaaa0aa,w1,w0,w2,w3,w4],[w7,w1,w216,w0,w2,w4],[w7,w1,w0,w252,w2,w3,w4],[w7,w1,w0,w170,w3,w4],[0xf0c00000f0c0000,w1,w0,w2,w3,w4],[0xf0c0c0c0f0c0c0c,w1,w0,w2,w3,w4],[w237,w23,w1,w0,w3,w4],[w23,w13,w1,w5,w3,w4],[w23,0xa0aaaaaaa0aaaaaa,w1,w0,w2,w3,w4],[w23,w175,w1,w0,w2,w3,w4],[w23,0xaaa0aaaaaaa0aaaa,w1,w0,w2,w3,w4],[w23,0xaaa0aaaaaaa0aaaa,w0,w2,w3,w4],[w23,w1,w0,w36,w2,w3,w4],[w23,w1,w0,w61,w3,w4],[w23,w1,w0,w66,w3,w4],[w23,w1,w0,w30,w5,w3,w4],[w23,w1,w0,w30,w3,w4],[w23,w1,w0,w34,w5,w3],[w23,w1,w0,w34,w5,w3,w4],[w23,w1,w0,w5,w65,w3,w4],[w153,w1,w0,w5,w3,w4],[w133,w39,w0,w2,w3,w4],[0x2222220022222200,w109,w0,w2,w3,w4],[0x3300300033003000,w1,w0,w2,w3,w4],[w13,w240,w1,w2,w3,w4],[w13,0x88aaaaaa88aaaaaa,w1,w0,w2,w3,w4],[w13,w176,w1,w0,w2,w3,w4],[w13,0xaaaa88aaaaaa88aa,w1,w0,w2,w3,w4],[w13,0xaaaa88aaaaaa88aa,w0,w2,w3,w4],[w13,w1,w0,w2,w170,w3,w4],[w13,w1,w252,w2,w3,w4],[w13,w1,w2,w196,w3,w4],[w13,w1,w2,w30,w5,w3,w4],[w13,w1,w2,w30,w5,w4],[w13,w1,w2,w34,w5,w3,w4],[w13,w1,w2,w34,w3,w4],[w13,w1,w2,w5,w65,w3,w4],[0x3330000033300000,w1,w0,w2,w3,w4],[0x3330303033303030,w1,w0,w2,w3,w4],[w106,w24,w1,w2,w3,w4],[w24,0x88aaaaaa88aaaaaa,w1,w0,w2,w3,w4],[w24,w175,w1,w0,w2,w3,w4],[w24,0xaa88aaaaaa88aaaa,w1,w0,w2,w3,w4],[w24,w39,w0,w2,w3,w4],[w24,w1,w0,w2,w93,w3],[w24,w1,w0,w2,w66,w3,w4],[w24,w1,w36,w2,w3,w4],[w154,w1,w2,w5,w3,w4],[w175,w1,w0,w2,w5,w3,w4],[w176,w1,w0,w2,w5,w3,w4],[w254,w37,w0,w2,w3,w4],[w125,w1,w0,w2,w5,w3,w4],[w253,w39,w0,w2,w3,w4],[w39,w0,w5,w3,w4],[w110,w0,w2,w5,w3,w4],[0xaaaa0202aaaa0202,w1,w0,w2,w5,w3,w4],[w37,w2,w5,w3,w4],[w255,w0,w2,w5,w3,w4],[w109,w0,w2,w5,w3,w4],[w1,w216,w0,w2,w14,w4],[w1,w0,0xcf00cc00cf00cc00,w2,w3,w4],[w1,w0,0xcfcc0000cfcc0000,w2,w3,w4],[w1,w0,0xcfcccccccfcccccc,w2,w65,w3,w4],[w1,w0,0xcfcccccccfcccccc,w2,w3,w4],[w1,w0,w2,w93,w3,w18],[w1,w0,w2,0xf300f000f300f000,w3,w4],[w1,w0,w2,0xf3f00000f3f00000,w3,w4],[w1,w0,w2,0xf3f0f0f0f3f0f0f0,w65,w3,w4],[w1,w0,w2,0xf3f0f0f0f3f0f0f0,w3,w4],[w1,w0,w2,0xfc000000fc000000,w5,w3,w4],[w1,w0,w2,0xfc000000fc000000,w3,w4],[w1,w0,w2,w30,w34,w3,w4],[w1,w0,w2,w30,w5,w65,w4],[w1,w0,w2,w30,w65,w4],[w1,w0,w2,w30,w68,w4],[w1,w0,w2,w25,w5,w3,w4],[w1,w0,w2,w25,w3,w4],[w1,w0,w2,0xfc00ff00fc00ff00,w5,w3,w4],[w1,w0,w2,0xfc00ff00fc00ff00,w3,w4],[w1,w0,w2,0xfcccffccfcccffcc,w3,w4],[w1,w0,w2,0xfcf0fff0fcf0fff0,w3,w4],[w1,w0,w2,w34,w5,w65,w3],[w1,w0,w2,w34,w65,w3],[w1,w0,w2,w34,w3,w194],[w1,w0,w2,w173,w5,w3,w4],[w1,w0,w2,w173,w3,w4],[w1,w0,w2,w132,w5,w3,w4],[w1,w0,w2,w132,w3,w4],[w1,w0,w2,w5,0xfcff0000fcff0000,w3,w4],[w1,w0,w2,w5,0xff000300ff000300,w3,w4],[w1,w0,w2,w5,w177,w3,w4],[w1,w0,w2,w5,w177,w4],[w1,w0,w2,w5,w3,0xff030000ff030000,w4],[w1,w0,w2,w5,w3,w178],[w1,w0,w2,w5,w3,w178,w4],[w1,w0,w2,0xfcfcfffcfcfcfffc,w3,w4],[w1,w0,w2,0xfcff0000fcff0000,w3,w4],[w1,w0,w2,w203,w3,w4],[w1,w0,w2,0xfcfff0f0fcfff0f0,w3,w4],[w1,w0,w2,w49,w3,w4],[w1,w0,w170,w5,w3,w4],[w1,w0,w30,w5,w14,w4],[w1,w0,w34,w5,w3,w14,w4],[w1,w0,w5,w3,w171,w4],[w1,w0,w5,w3,0xfff0f0f0fff0f0f0,w4],[w1,w36,w2,w5,w3,w4],[w1,w2,w30,w5,w3,w4,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_6_0 : LevelN true s48_T 6 s48_d_6_0 := levelStep_fast (nl := 102) (nx := s48_x_5) (decHints s48_P 1860 [0x2e122e8bc8848c41,0x5c0e40e7af42e144,0x220e935c110e0c11,0xce6300338840f116,0xfb00d6efb0dcc0d0,0xe3112c0e418efb1c,0x2e38af8af0e31e11,0x76f1e0184f0e1001,0x92c3e910e01c076f,0xe47b444d4886e70e,0x32e4dc4001d47e04,0x2e06c0086f86f100,0xc5001e9af2e00b0b,0xf0021e96330e926,0xb101fedb21122445,0x5ddbdb5b2e65b3c5,0x52200ec0e40b8edb,0xe21e0aafaaf0e23e,0xf66f110e094f0e01,0x9ec110e00e15d166,0xe87b446d4886e02e,0x22e4a4f4b4b26e74,0xf2554e21e411440e,0x42e863e2001e4221,0x232cdb4f10011050,0xe30010eb4f034b4b,0xb0b0e23b4fb4f324,0xe461e72e31e8000,0xe3111e4331f3440b,0xe13e542f7b7b0e43,0x1077c0e7001e4141,0xe13e0ed7b7b0e0b1,0xe5dd10e72e800b1,0x70e02e452f4b4b41,0xe10e00b0b3e4882e,0x2396f41f01664000,0xe96f0011024b4b3,0xb0b7110e233224e3,0xe5b2e126627b7b70,0xf0113c0e160f17d0,0xe5b2e13e0d04c51,0xe14e462f4b4b218d,0x1e21e82e60e10e23,0xe72fa6fa6f2e10e6,0x7b7b7e82fa6fa6f1,0x5fdfd0bafbaf2251,0xb0b0b2c4f7b7b0e2,0xe12692f224e10ed,0xf122522d2d2114e6,0x20e31e8122daf2ca,0x2f82f377334e213e,0xf4b4b7e33e13e48,0x4b40e50e42e34e47,0xe43e60e45e64e84b,0x13e344bbbb31e60,0x6f551e0b6fb6f10e,0x80f6c9d1e711b6fb,0xeafeaf3312d2d05c,0xb3132d2d3313d3d0,0xe4fbbbbb30efbbbb,0x1e61e3442efb0e05,0x1e5112250f0220e3,0x415e2440e15e65e2,0x1e29961f449d1400,0x21e86ffaffaf0e54,0x400fc6f4e4c6f43e,0xe10e7461f1180f1e,0xe70e07e41425e94,0x1e11e0111e52e0bf,0x6631e05445bbbb00,0xe0a2f90f00e0d03,0x14c71f17b7b00cc,0x4b20b2f0e5b2e71e,0x622e82e24e881f4b,0xb0b0e71e47b7b2e,0x6f56f22027b7b4e2,0x7b202adad2202015,0x80edb7b7b20edb7b,0x35e22e80edb3e62e,0x2e83e22e63340f03,0xb4e00e55e31e74e0,0x9cd6fd6f3e0d6f0,0x11500ba0f009d80e,0x300b0ba0f80f0c0c,0xf001bf330b33770e,0xb4b335e93e32bf2b,0xe02e30e05e8c2f4,0x60e85e64e44b4b0b,0x337adad04e31e88e,0xad3373d3d13bf3bf,0xfbbbb34bf03373ad,0xf332e05440efbb0,0xf0e302e62e03633c,0x5e305e303344115b,0xe82e672f72f25522,0x1e07e800b1e06e30,0x11e0111e02e6bf11,0xf9efdbc31f9e3d1e,0x2f170b0b0edbdc21,0xfbfbe6f224e5b12d,0x5b22f2fe2f0e20e6,0xb0ed4fbbbb0b025b,0x430303f0660ef6fb,0xdbdb3307f332e654,0x330d33e4f91f32e6,0x2ebb4413f0a2f1e0,0xe95e00e5bb9bb91f,0x499b1f1e0a1f000,0x417f17f488001c1e,0x4452e00b0b4e4bb,0x417b7b36632e0c1f,0xf1e10e27f7b0ef4f,0xbe2f7b0b0b23f160,0xe10e9110e72e7b97,0xd6e143f10b9933f4,0xe47b405f05f48845,0x446620e11e40b0b4,0x1f8d1b2f02e1d1f1,0x1e72e50e07b4c7be,0xf07bf1e11e010e5,0x4b233225e01e800c,0xe29e10e26e44bf1f,0x22e44bd0f4b30e10,0xb4841000e24e54e4,0x31002e43323e40b0,0x3001e192f18bf300,0xe84b15f4b2e23e13,0x4e84b25f4b34e2a,0x83e30e01e802e81e,0x3327e84480110e24,0x4b29900101102002,0x200e2012104b20f,0xf2753fa0f532e299,0xe0f2031011261f63,0xb9bf22e0f0e4040b,0x2f4e2114e242e20,0xd4f0f40e53e0c1f0,0x94f554473f35f41,0xe02212f4bfc4b20e,0x31104040b0b09e2b,0x1e83303223322323,0x24b3383f3e22e433,0x44b3393f5e31e13e,0x3e0f0e4140b9e35e,0x2e342e30b33abf3,0x841e1d1f145f4e30,0x875f865f8c855f2e,0xb30f4b3184f00e18,0x32e12e33e13385f4,0xfb3f1a3f2e02e17e,0x701f095f4bbd4bc3,0xe00e19e01e17e51e,0x214488050e101e11,0x6226331e9443202,0x266226601e90b40b,0x47b44d3f4884265f,0x46620e11e40b0b4e,0x336221e92e175f14,0xb4e4bb44e3f48806,0x2e073f04452e00b0,0x3335f45411e93663,0xe44b3322f3663366,0x33223116e3440e30,0xf5e20e4221e82202,0xe25e5223e54b22a5,0x7e24e05b5b22b5f1,0x2005e22e44b2232f,0xe740f4e40ebbf41e,0xfcbf010e4221e1b4,0xe9000e50e0a1f0cb,0xf4c5f463f0011881,0xf2c763f77cd1e9b1,0x1e90e0110edbf0f3,0x9f3f770e9c5f0e90,0x90e40eebf45e900e,0x94400440e94111e4,0xe72e53e8fbf8806e,0x3f0e30e0b50f0e51,0xfec553f5541f1e93,0x4]) s48_cfg (s48_l_5) s48_n_5 rfl (by decide +kernel)
def s48_d_6_1 : List (List Nat) := [[w1,w2,w34,w5,w3,w18],[w1,w2,w5,w172,w3,w4],[w1,w2,w5,w3,0xffccccccffcccccc,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_6_1 : LevelN true s48_T 6 s48_d_6_1 := levelStep_fast (nl := 102) (nx := s48_x_5) (decHints s48_P 63 [0xe70e143f10cf0cf1,0xe0b53f44001e1990,0x91000e1cf10b14f0,0x914f904f552e911e,0x1e00e37f82e9114e,0xb110b0b0e90b92e8,0x6e90b0]) s48_cfg (s48_l_5) s48_n_5 rfl (by decide +kernel)
def s48_d_6 : List (List Nat) := (s48_d_6_0 ++ s48_d_6_1)
theorem s48_l_6 : LevelN true s48_T 6 s48_d_6 := (LevelN_append s48_l_6_0 s48_l_6_1)
def s48_x_6 := toC16 s48_d_6
set_option maxHeartbeats 0 in
theorem s48_n_6 : 153 = s48_d_6.length := by decide +kernel
def s48_d_7 : List (List Nat) := [[0xf0000000f00,w7,w1,w0,w2,w3,w4],[0x330000003300,w13,w1,w0,w2,w3,w4],[w122,w1,w0,w2,w5,w3,w4],[w80,w7,w1,w0,w2,w3,w4],[w80,w7,w1,w0,w2,w4],[w80,w13,w1,w0,w2,w3,w4],[w80,w1,w0,w2,w5,w3,w4],[w80,w1,w0,w2,w14,w4],[0xf0000000f0000,w23,w1,w0,w2,w3,w4],[0x33000000330000,w24,w1,w0,w2,w3,w4],[w22,w1,w0,w2,w5,w3,w4],[w8,w23,w1,w0,w2,w3,w4],[w8,w24,w1,w0,w2,w3],[w8,w24,w1,w0,w2,w3,w4],[w8,w1,w0,w2,w5,w3,w4],[w8,w1,w0,w2,w3,w18],[w116,w7,w1,w0,w2,w3,w4],[w116,w13,w1,w0,w2,w3,w4],[w116,w1,w0,w2,w5,w3,w4],[w116,w1,w0,w2,w3,w4],[w124,w23,w1,w0,w2,w3,w4],[w124,w24,w1,w0,w2,w3,w4],[w124,w1,w0,w2,w5,w3,w4],[w124,w1,w0,w2,w3,w4],[w214,w7,w1,w0,w2,w3,w4],[w214,w23,w1,w0,w2,w3,w4],[w214,w1,w0,w2,w65,w3,w4],[w214,w1,w0,w2,w3,w4],[w7,w23,w1,w0,w3,w4],[w7,w13,w1,w0,w2,w3,w4],[w7,w24,w1,w0,w2,w3,w4],[w7,w1,w0,w2,w65,w3,w4],[w7,w1,w0,w2,w3,w4,w18],[w7,w1,w0,w2,w4,w50],[w237,w1,w0,w2,w3,w4],[w23,w13,w1,w0,w2,w3,w4],[w23,w24,w1,w0,w2,w3,w4],[w23,w1,w0,w2,w65,w3,w4],[w23,w1,w0,w2,w3,w45,w4],[w23,w1,w0,w5,w3,w4],[w99,w1,w0,w2,w3,w4],[w153,w1,w0,w2,w3,w4],[w153,w1,w0,w3,w4],[w215,w13,w1,w0,w2,w3,w4],[w215,w24,w1,w0,w2,w3,w4],[w215,w1,w0,w2,w65,w3,w4],[w215,w1,w0,w2,w3,w4],[w13,w24,w1,w2,w3,w4],[w13,w1,w0,w2,w65,w3,w4],[w13,w1,w0,w2,w3,w4,w91],[w13,w1,w2,w5,w3,w4],[w106,w1,w0,w2,w3,w4],[w24,w1,w0,w2,w65,w3,w4],[w24,w1,w0,w2,w3,w14,w4],[w24,w1,w0,w2,w3,w50],[w240,w1,w0,w2,w3,w4],[w154,w1,w0,w2,w3,w4],[w154,w1,w2,w3,w4],[w39,w0,w2,w3,w4],[w37,w0,w2,w3,w4],[w109,w0,w2,w3,w4],[w1,w216,w0,w2,w3,w4],[w1,w0,w252,w2,w3,w4],[w1,w0,0xccff0000ccff0000,w2,w3,w4],[w1,w0,w36,w2,w3,w4],[w1,w0,w61,w2,w3,w4],[w1,w0,w120,w2,w3,w4],[w1,w0,0xf000ff00f000ff00,w2,w3,w4],[w1,w0,w2,w170,w3,w4],[w1,w0,w2,w93,w3,w4],[w1,w0,w2,w66,w3,w4],[w1,w0,w2,0xf3f0f3f0f3f0f3f0,w3,w4],[w1,w0,w2,w196,w3,w4],[w1,w0,w2,w30,w5,w3,w4],[w1,w0,w2,w30,w3,w4],[w1,w0,w2,w34,w5,w3,w4],[w1,w0,w2,w34,w3,w4],[w1,w0,w2,w5,w65,w3,w4],[w1,w0,w2,w5,w3,w68,w4],[w1,w0,w2,w5,w3,w4,w194],[w1,w0,w2,w5,w3,w4,w50],[w1,w0,w2,w172,w3,w4],[w1,w0,w2,0xff00f000ff00f000,w3,w4],[w1,w0,w2,w3,0xffcc0000ffcc0000,w4],[w1,w0,w2,w3,0xffccccccffcccccc,w4],[w1,w0,w2,w3,w171,w4],[w1,w0,w2,w3,0xfff0f0f0fff0f0f0,w4],[w1,w0,w5,w3,w14,w4],[w1,w2,w5,w3,w4,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_7 : LevelN true s48_T 7 s48_d_7 := levelStep_fast (nl := 153) (nx := s48_x_6) (decHints s48_P 2924 [0xe4e4f24f24f19b22,0x57b7b0e29b9b4ed3,0x6b220e15e52e14e4,0x295f85f20e10f22,0xe0200e26b02e8c0f,0x2e22e80e02e62e80,0xf0e70e153facac1,0xc11b112b2b110e0,0x6e27f0e72cf0010c,0xe71177cc70e10e7,0x141e12662bc1e199,0x1f9b222e52e11c5c,0xe1ed0e10140f01e1,0x2e52500e11f2e250,0x226621e11f0e52e1,0xfe11b1b0e10e57e6,0xe166552523e11f05,0xe01e6be19e11f153,0x747f10f10f26b222,0x25291f200e7c0f0e,0x2e60e02010e0202e,0x663e02c47f47f0e0,0xe70e157facac12e2,0xe11b0e167f10e710,0xb14cf3cf1e1d5f41,0x70e10e76e57f0e76,0x20e103c011e72c,0x1e6ee104e1dc16c2,0x13c116e64d67e07f,0xf339b338e616e60e,0xf2e4313f83f30e77,0xe41bbbb39b0e34e1,0x6b331e11e3444e15,0xe80e0f0045f5b5b0,0xe80e7bbbb36b0e31,0xfacac1e01e0b5e73,0xe02b001b1b0e063,0xf110e09c9c5500e5,0xc002e50e07ef6f5c,0xc041e56d553e0994,0x332e11e60bd3663e,0x4393f387f5b5b39b,0xb0e30e10e5e1f0e5,0x2e12e60e131015b5,0x3e62e311fc87f87f,0xe34f05fe02b2b0e0,0xf2e073e073730e63,0x6b332e700fe05e34,0xe0e0f0e034f5b5b0,0xb5b0e30e1071f070,0x4f2e72e013710e75,0x71e36631e61e01e3,0xa7f0e097facac00e,0x42e500e50e02b0e0,0xb0e07cf6cf1e0e5f,0x7c102e50e07e97f6,0x32e5dd5cdfc52e01,0xe6f601fe010e0311,0x6e07c002e620f6be,0xb2f24f24f20e0ce6,0xfdfd2e244f2201e4,0xe20e55e203e50e45,0xe5e2f10f10f20e50,0x80e0202e29c22000,0xfd4e22e81e23e00e,0x149c43e00e575f0e,0x40b0b4e45efd8cf1,0x1fec0441d244801e,0xd20e00e55efd4224,0xfd9cf212128c29c1,0xf3e8b0e0559ecbde,0x62f5b5b30e71e2f0,0x13d3d300f3e371e4,0x14e30e43e33e10e4,0xe80e143f5b5b32e,0x7110e73d3d30c2e3,0x35f0e3d30e77e33e,0xd0c4acf0043e70e1,0x4881e40b0b4e45e3,0xd5c1448d3443460f,0x3038c30e70e15e3,0xeabde3d0c8d3bcf3,0xe36eeb0e1abab7d6,0xe4a2f24f24f20e11,0x4e452d2d0e20e163,0x30e60e23e50e21e5,0x351e363e4c4f5b5b,0xe10e3114e412d2d,0xccf01e2d1e11e344,0x621e2d0e53e16602,0x25e2d3e215e6226,0x50e10e6048c4dcf4,0x31132332e4de2d0e,0x1e6aa54421e16e9b,0xe14f0f423f445252,0x2e41313550e15220,0x8eecf4550e10e611,0xcb20e10e31132332,0x522510f10f20e56e,0x220e0204e23e05,0xe22e055203e21e5,0x57727758c31e20e5,0x311001ecb1eb7f53,0xb7f51f372f0e772f,0xe582f20eeb0e11e,0x110102200a0f282f,0x5b20190f1030eeb0,0x5e12e9b1e525055b,0x62266226620e52e6,0x7b7b4e210e23e53e,0x7f224e1001ecbf5f,0x5f5221e122d0f22c,0xcb110ef5f11a3f1f,0xf1e153e10e2cb10e,0x5e52ed7f5e21e1f1,0x90fbe1ced7f553e1,0xecb5ee7f5e11bce1,0xe7f5510e5b0f9e55,0x8e51ecb58ecb00fe,0x30018c231e581f,0xd0b31eab1ef7f121,0x31ef7f5520020e77,0x113441f0f421e8b3,0xab348b8b70f8bab3,0x16eab8b8b252230e,0x33e7113315b5b30e,0x1e177330e75b5b4e,0xe30e10e30e7313e3,0xe131015b5b330e10,0x632e12e63e52e9b1,0x3e633663122f3136,0xab08fbbbb37e62e3,0x31e633b0f333e61e,0x8b32eab1e08f3313,0x8f6e6581f1e512e5,0xab113eab10eab3e1,0x18f1b1b11040142e,0xab70f2eab0e100fe,0x46d4d3fc3f70e1ab,0x41bc114e3f52ff0f,0x5eab5e28ffc1122f,0x28f7e100e1d0f1e1,0xf7e1f1f2e1beabde,0xe53e19d0e1005e54,0x1f0e102fe54f4e15,0xf6e15e54e13e5013,0x1e11e51b3f101e54,0xf20e64ea2e09e54f,0x772e80e6a4f10f10,0xe21e02e80e0200e2,0x5b5b30e02e22e800,0xad300e32e80e633f,0x1e70e3772e80e7ad,0xcf1661ead0e31e0b,0xe601ead0e03e712f,0x5ead0e2002e26623,0x188c8401df8120e6,0x29e6bcead1e00e7,0xb0b02200e322320,0xe71e802021e6aa0,0x738f38f3000e6022,0x70e077887d803f88,0x27ef50df38f8000e,0x20202200e3223200,0x65e72e6b002010e0,0xe012f2026620e02e,0x7b7e266223e02e60,0xf5e20e8b0e548f7b,0xb1e48f0221e62232,0xb21f1e703e7228b8,0x8b3e10f4e28b20e8,0xe2b2e8b003e8b00e,0xfe10f010b100b0,0xf70f3e8b0e0550e0,0x2f0b04c0e0b1fa1,0xc012f7d0bcc0bc1f,0x9e8b2e54e58f002,0x1e8b3e010e001f0e,0xd2f8e03e8b5e58f,0xe75b5b31e01e8b1e,0x2e63e02e6b773710,0x662e33e6336632e7,0xfbbbb1e3002e3661,0x8f332e00eeb0e106,0x7331e03301f336,0x6f05b00d1f006f,0xeeb0e60d2f1e073e,0x72e78f4e33e0cb00,0xfe08e78f3e73e05e,0x88f6e090f7e02b00,0xe732f73eeb2e15e,0x2e73eebde88f9e70,0x64f2e76eeb3e721f,0x7e78e09d0e02e15e,0x10e073f0e0ee64f,0x1e64f4e72e52e78e,0x9e64f1e72e0f2f01,0x4f0da5f0d04ea2e5,0x74f00d66c5f3b4e7,0xd1f662e00e74ff3f,0x16f3b4d1e3b5e74f,0x65b65f5b50f5b11e,0x16f04f16f16f2e5b,0xb020f6eaa3f6618e,0x3b5b42f5b15bb5f5,0xe72e01014f01ea1e,0xdf34b0e74ea2e50,0xe7011df8e703fea3,0x2be72b7e76b7710,0xb5e707e7a0f2068f,0x7c0f9e7ce150df34,0x30e00e710e7d5f6e,0xe06e740f0015e76b,0x7fe0eea40df04b5,0xe06b7e010e0221df,0x50df04b9e0332231,0xe0fbe0a7f2e0ce0,0xe68e010e0e5f0e,0xecb1e293f222e56b,0x5cbcb01fe340df41,0xe5df0dfce53ecbae,0x11eab1e523fae510,0x4e1abab01fe240df,0xe1cf0df7e16eab,0xf0e108fe77f04fe1,0xbe123323e101f01d,0x6fe430df06fe19b,0x41101d5f3e167f11,0xe66e1ed8e1391f33,0xe508fe24f9e19b10,0xc7f133e505121df4,0xb551b09fe5351f31,0x4e506fe98f213e59,0xe571f1103e505e5f,0x1e59b20e18e5e1fb,0xce450df01e8b2e01,0xe07e8b4e08b05fe0,0x1e73e010e0201df0,0x1fe7ce350df71eeb,0x776eeb7ab4e703f0,0xed4fbe700e7101df,0xe9c1e53e9c50e9cb,0xe02e9ca8fb1fa1f0,0xe0c3f44f40b8f043,0xc8f0480f1126f440,0xe8f60f22d8f1d240,0xf0afe9c08fed4fcd,0x2d3f4e44f0e05e44,0x61f2121236f28b1d,0xcbef4fdd0e2f8f2,0xc02f0c3e12e00f0e,0x19f3e72e0c109f10,0x6f0e1e3f52f1e00f,0x41f33d8f4425f002,0xf6c39f8d34129f14,0xf7e0c7e00f08fef4,0xf3e0c0e10e0cc1,0xd315f3030336f3be,0x50df3dc3349f3ab8,0x9f90b00e10e6b9e9,0x9b9b001112f2e6b5,0xf22f9b001e9b69f9,0x246630f66436f226,0xf260bd0f8f2e8f8c,0xe0113611c149f339,0x4f02e17f48800110,0x8b0e04e4ac0ac008,0xc8f0445cb441e099,0xdf0e036638b441e0,0x8405d100d11dfe11,0xfac1194f12e05f48,0xb0e40b0b4e405f05,0xf144662ab2e10e4e,0xf1a11dfab441e129,0xdf01155f1011b11d,0xac0ac0014f09e850,0xe02b0e01e12e50e0,0xf1e11b2e13e073f1,0xdf1611df1e11e031,0xe109d043e1711,0xfe740df5b11e6b11,0x6604fe6b79f6b000,0x61eade616d0f2e61,0x71e9b08fed20df7e,0xfe9b6e67632f2e67,0x30df51e6b00fe600,0x5ae6b666e6b03feb,0xb03fe656b0f2e63e,0xfe640df37f81e6,0xe66b665e6b59f0b0,0x89f08fe6c2f2e619,0xe00e9b99f9b006fe,0xfe9b8e60601f2e63,0x4406fe530dfde601,0x2f2e602e69b4469f,0x9f1e00bfe69b8e69,0x51ea9f2e0f3f09ea,0x4e0b8f000e9de00e,0xe049919f2e02b02b,0xdf1e11e099f003c4,0x91174e104f1dee40,0x9f10b99a8fce10e,0x9f17c7e11b11b4e1,0x4e17]) s48_cfg (s48_l_6) s48_n_6 rfl (by decide +kernel)
def s48_x_7 := toC16 s48_d_7
set_option maxHeartbeats 0 in
theorem s48_n_7 : 89 = s48_d_7.length := by decide +kernel
def s48_d_8 : List (List Nat) := [[w80,w1,w0,w2,w3,w4],[w8,w1,w0,w2,w3,w4],[w7,w1,w0,w2,w3,w4],[w23,w1,w0,w2,w3,w4],[w13,w1,w0,w2,w3,w4],[w24,w1,w0,w2,w3,w4],[w1,w0,w2,w5,w3,w4],[w1,w0,w2,w65,w3,w4],[w1,w0,w2,w3,w45,w4],[w1,w0,w2,w3,w14,w4],[w1,w0,w2,w3,w4,w18],[w1,w0,w2,w3,w4,w91],[w1,w0,w2,w3,w4,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_8 : LevelN true s48_T 8 s48_d_8 := levelStep_fast (nl := 89) (nx := s48_x_7) (decHints s48_P 562 [0xf0eab9fa0e11f0ea,0xeaa4f0ea2b0ea22,0xfeb9f0ea46faa1b,0x611e74d667176c10,0xe3ba3b6ea2c1c6dc,0xf0e3bc9f3b0e98f0,0xb85f0e3b2b0e3ba5,0xec9f46f2e3b1b0e3,0x6fc62e05030f000f,0x2e3b66d662e54cbd,0xfb5f5cbcb5ed9fa,0x1f0e1b0e3b2b57c2,0xed9fe2f5a5ca57d4,0xb9dcb8d55cb1e1bd,0x4e1b3b3b0e1bb3fc,0xf52c1c80f5f2f60f,0xd55f32f1abab5ee9,0xc3b17d25f0ea2b11,0xee9f1b1b121f13b3,0x1fab0e1b90f1b1bd,0x1b142f11ab50fabf,0xf1b1baa0e1b60f1e,0xb0e3b5ef9f6d11d0,0x2b1b07ccd95f08b8,0x31f0abca0ede4f0e,0x3e2b70f2b0cef9f0,0xd008bb0f4e2b3b3b,0xd0c2f50f8b81f8b8,0xf7ebeb0ea5e0af04,0xb7eda0f1b71d8c91,0xaf3e2b752f73b5d3,0xaa0e2bb0f6e2b9e0,0xebb3feb83feb2b2b,0xcbd713f762f42f77,0xb1e1b3e2b0afeac4,0xe2b71f2b2b70f2e2,0xf90f5e1b51f1b1b3,0xdd3bec3bc1f03fc0,0xfacca12fb1fa1f7c,0xf30f6c01f02f1df0,0xb9b6b02f6b06fe46,0xbed40f2b643f66b6,0xb9b62f666bc2f666,0x69b7d15f1b6d1f69,0x3baa6d0f669bf2f6,0xdf51e2b3b3b0ea2e,0xb3b3b7e2b01fe040,0x2e3b1b2e51e2b3b2,0x3f4e3b6f1f66561f,0x1af89f03b0a0e3b3,0x1af4b2e3bc3f3b9e,0xb2e00e1b51f1b03e,0x1b83f660c4f2e3b2,0x3b4e1b3b1b3b3b3e,0xa0e3b45f3b3bdc1e,0xa9e2af5b11e2b3b0,0x2b2af2af4b2ead3f,0x61a2baaae2b71f2b,0xeaa2f2ea1b2e19d6,0xe2b3b2ea92fafc2,0x6671e1b06fe230df,0x1b93f2ea2b2e781f,0xb2ead2f3ea1baa7e,0xe3fa04fe3af0e1b3,0xe01001f00e3af2ea,0x2ea2ba2ba13f1ea2,0xe180f2e3be1fa23f,0xa3fab2f2ea1ba1b2,0xaa0e3b3ea3ba]) s48_cfg (s48_l_7) s48_n_7 rfl (by decide +kernel)
def s48_x_8 := toC16 s48_d_8
theorem s48_n_8 : 13 = s48_d_8.length := rfl
def s48_d_9 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s48_l_9 : LevelN true s48_T 9 s48_d_9 := levelStep_fast (nl := 13) (nx := s48_x_8) (decHints s48_P 26 [0x3c2b1b2b6c2bde4b,0x5d1b4d2bec2b2c2b,0x4cdc1c1b6d1bcc1b,0xbc5c]) s48_cfg (s48_l_8) s48_n_8 rfl (by decide +kernel)
def s48_x_9 := toC16 s48_d_9
theorem s48_n_9 : 1 = s48_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 10 := lowSearch s48_B s48_l_9 (by decide +kernel)

def s49_T : Nat := 8358808986270594172
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s49_B s14_B s14_L (by decide +kernel)
def s49_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  simp only [s49_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s49_s_0
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[2,3,4,5,6,10,12,13,14,26,28,29,30],[0,1,7,8,9,11,15,16,17,18,19,20,21,22,23,24,25,27,31])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := s49_t.mts.map (Nat.pow 2)
def s49_QM : List Nat := s49_t.xts.map (Nat.pow 2)
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 1 1 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0]]
def s49_d_6 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 2 [0x1afe0]) s49_cfg (LevelN_nil true s49_T 5) rfl rfl (by decide +kernel)
def s49_x_6 := toC16 s49_d_6
theorem s49_n_6 : 1 = s49_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 7 := lowSearch s49_B s49_l_6 (by decide +kernel)

def s50_T : Nat := 6222943748294989406
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (12297829382473034410,5,[1,2,3,4],true) := mkSlice (w := 1) s50_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_1 : SliceProp true s50_R s50_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s50_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_2 : SliceProp true s50_R s50_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s50_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_3 : SliceProp true s50_R s50_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s50_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_4 : SliceProp true s50_R s50_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s50_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_5 : SliceProp true s50_R s50_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s50_B s42_B s42_L (by decide +kernel)
def s50_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],true),(1085102592571150095,6,[0,1,3,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(14355442858917939,4,[0,2,4],false),(280375465148160,4,[0,1,2],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  simp only [s50_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s50_s_0
  · exact s50_s_1
  · exact s50_s_2
  · exact s50_s_3
  · exact s50_s_4
  · exact s50_s_5
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(5,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[]),(1,[(2,0,1)]),(2,[]),(3,[(2,0,3)]),(2,[(2,0,1)]),(3,[(2,0,1)])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[1,2,3,4,6,9,10,12,14,18,19,20,22,25,26,28,30],[0,5,7,8,11,13,15,16,17,21,23,24,27,29,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := s50_t.mts.map (Nat.pow 2)
def s50_QM : List Nat := s50_t.xts.map (Nat.pow 2)
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 12 12 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[0,1,3,5,7,4,2,8,6,9,10,11,13,14,12]]
def s50_d_6 : List (List Nat) := [[w71,w1,w0,w2,w4],[w15,w1,w0,w2,w3,w4],[w26,w1,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_6 : LevelN true s50_T 6 s50_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 57 [0x3be13e21e32e21e0,0x411001e30e22e93e,0x4e101e0b1ea1e01e,0x53e00e2001e40044,0xe53e03e57e17e01e,0x3]) s50_cfg (LevelN_nil true s50_T 5) rfl rfl (by decide +kernel)
def s50_x_6 := toC16 s50_d_6
theorem s50_n_6 : 3 = s50_d_6.length := rfl
def s50_d_7 : List (List Nat) := [[w1,w0,w2,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s50_l_7 : LevelN true s50_T 7 s50_d_7 := levelStep_fast (nl := 3) (nx := s50_x_6) (decHints s50_P 28 [0x13b222b01e611b10,0x671e82e03e6881e7,0x72e89e]) s50_cfg (s50_l_6) s50_n_6 rfl (by decide +kernel)
def s50_x_7 := toC16 s50_d_7
theorem s50_n_7 : 1 = s50_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 8 := lowSearch s50_B s50_l_7 (by decide +kernel)

def stop_T : Nat := 6222943748792284284
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,10,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294967295,7,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (723401728380766730,7,[1,3,4,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (47851476196393130,7,[1,2,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (868082074056920076,4,[0,3,4,5],true) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14355442858917939,7,[0,2,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,7,[0,2,3,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,2,3,5],false) := mkSlice (w := 18) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,4,[0,2,3,4],true) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085086035472220160,7,[0,1,3,5],false) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,1,3,5],false) := mkSlice (w := 20) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592318504960,6,[0,1,3,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,2,5],false) := mkSlice (w := 8) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374686483949813760,6,[0,1,2,5],false) := mkSlice (w := 24) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (281470681743360,6,[0,1,2,3],false) := mkSlice (w := 32) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462598732840960,6,[0,1,2,3],false) := mkSlice (w := 48) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2449995581255328256,3,[2,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2814792717434890,4,[1,4,5],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (723401728212336640,4,[1,3,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (186916976765440,4,[1,2,5],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (43690,4,[1,2,3],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12297641732488560640,4,[1,2,3],false) := mkSlice (w := 49) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4,5],true) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (202116108,3,[0,3,4],true) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (56075093029632,4,[0,2,5],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14355442855575552,4,[0,2,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,2],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (56294136348672,3,[0,2],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1080880403243335680,3,[0,1],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (71776119061217280,3,[0,1,2],false) := mkSlice (w := 48) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (65280,3,[0,1,2],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (280375465082880,4,[0,1,2],false) := mkSlice (w := 40) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (18374686479671623680,4,[0,1,2],false) := mkSlice (w := 56) stop_B s42_B s42_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[1,2,3,4,5],false),(3689348814741910323,8,[0,2,3,4,5],false),(1085102592571150095,9,[0,1,3,4,5],false),(71777214294589695,9,[0,1,2,4,5],false),(281470681808895,8,[0,1,2,3,5],false),(18446462603027742720,10,[0,1,2,3,5],false),(4294967295,7,[0,1,2,3,4],false),(18446744069414584320,8,[0,1,2,3,4],false),(723401728380766730,7,[1,3,4,5],false),(47851476196393130,7,[1,2,4,5],false),(2863311530,6,[1,2,3,4],false),(868082074056920076,4,[0,3,4,5],true),(14355442858917939,7,[0,2,4,5],false),(3689292520605548544,7,[0,2,3,5],false),(14757170082422194176,4,[0,2,3,5],false),(3435973836,4,[0,2,3,4],true),(1085086035472220160,7,[0,1,3,5],false),(17361376567555522560,4,[0,1,3,5],false),(1085102592318504960,6,[0,1,3,4],false),(280375465148160,6,[0,1,2,5],false),(18374686483949813760,6,[0,1,2,5],false),(281470681743360,6,[0,1,2,3],false),(18446462598732840960,6,[0,1,2,3],false),(2449995581255328256,3,[2,5],false),(2814792717434890,4,[1,4,5],false),(723401728212336640,4,[1,3,4],true),(186916976765440,4,[1,2,5],false),(11141290,4,[1,2,4],false),(43690,4,[1,2,3],false),(12297641732488560640,4,[1,2,3],false),(13511005043687472,3,[0,4,5],true),(202116108,3,[0,3,4],true),(56075093029632,4,[0,2,5],false),(14355442855575552,4,[0,2,4],false),(3674993371027341312,3,[0,2],false),(56294136348672,3,[0,2],false),(16492674420480,4,[0,1,5],false),(1080880403243335680,3,[0,1],false),(71776119061217280,3,[0,1,2],false),(65280,3,[0,1,2],false),(280375465082880,4,[0,1,2],false),(18374686479671623680,4,[0,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
  · exact stop_s_34
  · exact stop_s_35
  · exact stop_s_36
  · exact stop_s_37
  · exact stop_s_38
  · exact stop_s_39
  · exact stop_s_40
  · exact stop_s_41
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(37,[]),(12,[]),(34,[]),(18,[]),(33,[]),(23,[]),(30,[]),(25,[]),(27,[]),(19,[]),(40,[]),(24,[]),(40,[(1,1,2)]),(15,[]),(10,[]),(32,[]),(12,[(2,3,1)]),(28,[]),(31,[]),(36,[]),(19,[(1,1,2)]),(12,[(0,0,3)]),(12,[(0,1,3)]),(10,[(1,0,1)]),(14,[]),(6,[]),(21,[]),(0,[(1,0,1),(2,5,2)]),(2,[(2,4,1)]),(7,[]),(38,[]),(21,[(1,1,2)]),(4,[(1,1,2)]),(11,[]),(39,[]),(0,[(1,0,1),(2,5,4)]),(12,[(1,1,3)]),(0,[(1,0,1),(2,4,5)]),(32,[(0,0,2)]),(2,[(2,3,2)]),(5,[(1,1,2),(1,1,4),(0,0,6)]),(2,[(0,1,4)]),(2,[]),(0,[(1,0,1),(1,0,4)]),(2,[(2,1,2)]),(12,[(2,1,3)]),(2,[(2,4,2)]),(0,[(1,0,1),(2,5,2),(2,3,2)]),(12,[(2,1,2)]),(5,[(1,1,2),(1,1,4)]),(2,[(1,1,2)]),(12,[(0,1,3),(1,2,4)]),(3,[]),(4,[]),(0,[(1,0,1),(1,2,5)]),(12,[(0,0,3),(1,1,4)]),(20,[(1,1,2)]),(2,[(2,4,2),(1,1,5)]),(12,[(0,1,3),(0,0,3)]),(0,[(1,1,2),(2,3,2),(1,1,6)]),(0,[(1,0,1),(0,4,5)]),(41,[(1,1,2)]),(0,[(1,0,1),(0,4,5),(1,0,4)]),(0,[(1,0,1),(1,2,4)]),(2,[(2,3,2),(2,4,1)]),(5,[(1,1,2),(0,4,5),(1,1,4)]),(12,[(0,0,3),(2,4,1)]),(0,[(1,0,1),(2,4,2)]),(25,[(2,2,1)]),(13,[(0,1,3)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,1),(2,4,0)]),(0,[(1,0,1),(1,4,5)]),(0,[(2,3,2),(1,0,5),(1,0,1)]),(5,[(2,4,1)]),(0,[(1,1,2),(2,4,0)]),(21,[(1,1,2),(2,0,2)]),(3,[(2,4,2)]),(2,[(2,3,2),(1,1,5)]),(0,[(1,0,1)]),(2,[(0,2,4)]),(5,[(1,1,2),(0,4,5)]),(0,[(1,2,4)]),(0,[(1,0,1),(1,0,4),(2,6,1)]),(12,[(1,1,2)]),(2,[(1,1,4)]),(0,[(2,4,2)]),(0,[(1,1,4)]),(0,[(2,4,1),(1,2,5)]),(0,[(1,1,4),(2,5,0)]),(0,[(1,0,1),(2,4,2),(1,0,6)]),(0,[(2,4,1)]),(0,[(1,2,4),(2,5,1)]),(0,[(1,0,1),(2,3,2)]),(0,[(2,3,2),(1,4,5)]),(0,[(1,0,4),(2,5,1)]),(0,[(1,1,2),(2,3,2),(1,4,6)]),(0,[(1,0,1),(1,2,5),(1,0,4)]),(3,[(1,2,4)]),(0,[(1,1,2)]),(0,[(2,4,0)]),(0,[(2,4,2),(1,1,5)]),(0,[(1,1,2),(1,2,4)]),(0,[(2,4,1),(1,0,5)]),(0,[(2,4,0),(1,1,5)]),(0,[(1,0,1),(1,1,2),(1,2,4)]),(2,[(2,3,2),(0,1,4)]),(16,[(1,1,3),(0,0,4)]),(12,[(0,1,3),(2,2,4)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,0,4)]),(0,[(2,3,2),(2,4,1)]),(0,[(1,1,4),(2,0,2)]),(0,[(2,3,2),(1,0,4),(2,6,1)]),(0,[(1,1,2),(1,0,4),(1,0,1)]),(29,[]),(0,[(1,2,4),(2,4,0)]),(5,[(2,4,2)]),(0,[(2,3,2),(1,1,4)]),(0,[(2,4,1),(2,0,2)]),(0,[(2,4,0),(1,2,5)]),(0,[(2,4,0),(1,1,5),(1,0,1)]),(0,[(0,0,4)]),(5,[(1,1,2)]),(0,[(1,0,2)]),(0,[(2,4,2),(1,0,5)]),(0,[(1,2,4),(2,5,0)]),(0,[(1,1,2),(2,5,0)]),(0,[(1,1,2),(1,2,4),(2,4,0)]),(0,[(1,0,1),(2,0,4)]),(41,[]),(0,[(2,0,4),(1,1,5)]),(0,[(0,0,4),(1,1,5)]),(0,[(2,0,2),(1,1,5)]),(5,[(1,1,2),(0,3,5)]),(0,[(2,3,2),(2,4,0)]),(5,[(1,1,2),(2,4,5)]),(0,[(1,1,4),(2,5,2)]),(0,[(2,3,2),(2,4,1),(1,0,6)]),(0,[(2,3,2),(1,1,4),(2,6,0)]),(0,[(2,3,2),(1,1,2),(2,4,0)]),(0,[(2,0,2),(2,3,2),(1,4,6)]),(0,[(2,3,2),(2,4,5),(1,0,1)]),(9,[(1,0,1),(1,2,4)]),(0,[]),(0,[(1,0,1),(2,5,2),(1,1,2)]),(8,[(1,0,3),(0,0,3),(2,2,5)]),(0,[(2,3,2)]),(0,[(2,0,1)]),(0,[(1,1,2),(2,3,2)]),(0,[(2,3,2),(1,0,1),(1,0,4)]),(0,[(1,0,4),(1,1,2)]),(5,[(2,4,1),(1,2,5)]),(0,[(2,3,2),(2,4,5),(1,1,2)]),(0,[(2,0,2),(1,1,5),(2,3,2)]),(0,[(1,0,1),(2,4,5),(2,3,2)]),(0,[(1,0,1),(1,4,5),(1,1,2)]),(0,[(2,3,2),(1,1,4),(2,0,2)]),(0,[(2,3,2),(1,0,1),(1,1,2)]),(5,[(1,1,4),(0,0,5)]),(1,[(2,3,2),(1,1,5)]),(25,[(2,2,0)]),(5,[]),(5,[(1,2,3)]),(0,[(2,0,4)]),(0,[(2,0,2)]),(0,[(1,0,4),(2,5,2)]),(13,[(0,0,3)]),(5,[(1,1,2),(2,5,4)]),(0,[(2,3,2),(2,4,0),(1,1,6)]),(2,[(2,3,2),(2,1,5)]),(5,[(0,0,3),(2,5,2)]),(5,[(2,4,1),(2,4,3)]),(5,[(1,1,4)]),(0,[(2,3,2),(1,0,4)]),(0,[(2,4,2),(1,0,1),(1,0,4)]),(0,[(1,0,1),(2,5,4),(2,3,2)]),(0,[(2,3,2),(1,1,2),(1,0,4),(1,0,1)]),(9,[(1,0,1),(2,4,2)]),(0,[(2,3,2),(2,0,2)]),(5,[(1,2,4)]),(3,[(2,4,3)]),(13,[(0,0,3),(0,1,3)]),(0,[(2,3,2),(1,0,1),(0,4,6)]),(0,[(1,0,1),(2,3,2),(1,4,6)]),(5,[(1,2,3),(1,1,2)]),(5,[(2,4,3),(1,2,5)]),(3,[(1,3,4)]),(5,[(2,3,2)]),(5,[(2,4,2),(1,1,5)]),(2,[(0,1,4),(2,3,5)]),(0,[(2,3,2),(1,0,1),(1,4,6)]),(3,[(1,1,2),(1,3,5)]),(26,[(1,0,1)]),(5,[(1,2,3),(2,4,1)]),(2,[(2,2,1)]),(1,[(0,0,4),(0,1,4)]),(12,[(0,0,3),(0,1,3),(2,2,5)]),(5,[(2,4,1),(1,3,4)]),(0,[(2,4,2),(1,0,4)]),(0,[(2,3,2),(1,0,5)]),(5,[(1,2,4),(2,5,1)]),(5,[(0,1,4),(1,2,5)]),(5,[(1,1,2),(1,4,5)]),(0,[(2,3,2),(1,0,4),(1,1,2)]),(0,[(2,3,2),(2,4,0),(1,2,6)]),(17,[]),(3,[(1,2,3)]),(2,[(0,1,4),(2,3,5),(1,1,4)]),(0,[(2,0,1),(1,0,4)]),(0,[(0,0,4),(2,3,5)]),(0,[(1,0,1),(2,5,2),(2,4,2)]),(2,[(2,4,2),(2,1,5)]),(0,[(1,0,1),(2,5,4),(1,1,2)]),(5,[(2,1,2),(1,1,4),(0,0,6)]),(0,[(2,3,2),(1,0,5),(2,0,2),(1,1,7)]),(5,[(1,3,4),(2,5,2)]),(5,[(2,1,2),(1,1,4)]),(0,[(2,3,2),(1,0,4),(2,6,2)]),(1,[(2,3,2),(2,1,5)]),(0,[(1,0,1),(0,4,5),(1,1,2)]),(0,[(2,3,2),(1,0,1),(0,4,6),(1,1,2)]),(9,[(1,0,1),(2,4,3)]),(0,[(1,1,2),(1,0,1),(0,4,6),(1,0,4),(2,3,2)]),(2,[(0,1,4),(2,3,5),(1,1,4),(0,0,7)]),(5,[(1,3,4),(2,5,1)]),(0,[(2,4,1),(2,3,2),(2,0,2)]),(5,[(1,1,2),(2,3,5)]),(21,[(2,0,2)]),(4,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(1,0,1),(1,1,4),(2,7,0)]),(12,[(0,0,1)]),(5,[(1,1,3)]),(5,[(2,4,3),(1,1,5)]),(0,[(1,0,2),(1,1,4)]),(3,[(0,2,4)]),(5,[(1,1,4),(2,5,2),(1,1,2)]),(0,[(1,0,1),(2,4,5),(1,1,2)]),(0,[(2,3,2),(1,0,1),(0,4,6),(1,0,4)]),(25,[(1,1,2)]),(4,[(2,4,1)]),(0,[(2,3,2),(1,1,5)]),(2,[(2,4,1),(1,2,5)]),(0,[(2,3,2),(1,0,5),(2,0,2)]),(3,[(1,2,3),(1,3,4)]),(2,[(0,2,4),(1,1,5)]),(5,[(0,1,4)]),(5,[(2,1,3)]),(5,[(2,3,1)]),(5,[(1,1,2),(2,4,1)]),(5,[(2,1,3),(1,2,5)]),(3,[(1,1,2),(2,4,3)]),(0,[(2,4,0),(1,0,1),(2,6,4)]),(0,[(1,0,1),(2,5,2),(1,0,4)]),(0,[(1,0,1),(2,4,5),(2,3,2),(1,1,2)]),(5,[(2,1,2)]),(5,[(2,1,4),(1,1,2)]),(2,[(2,0,1),(2,3,2)]),(7,[(2,0,3)]),(0,[(1,0,1),(2,5,2),(2,4,2),(1,0,7)]),(1,[(0,1,4),(2,3,5),(2,0,4)]),(2,[(2,3,2),(2,1,2)]),(5,[(2,3,4)]),(5,[(1,2,3),(2,5,1)]),(5,[(1,1,4),(2,5,2)]),(3,[(1,2,3),(2,4,2)]),(3,[(2,4,2),(1,3,5)]),(3,[(1,3,4),(2,5,2)]),(0,[(1,0,1),(1,1,4),(2,6,0)]),(0,[(2,4,2),(1,0,1),(2,6,2),(1,0,4)]),(8,[(1,0,3),(2,2,1)]),(5,[(1,1,2),(1,2,3),(0,0,6),(2,0,1)]),(9,[(1,0,1),(1,3,4)]),(8,[(1,0,3),(1,1,2)]),(0,[(1,0,1),(2,3,2),(1,1,4),(2,7,0)]),(22,[(2,0,2),(1,1,2)]),(5,[(2,1,2),(2,4,5)]),(5,[(1,1,2),(2,3,1)]),(4,[(2,0,2)]),(0,[(2,3,2),(1,1,5),(0,0,2)]),(0,[(2,3,2),(1,1,5),(2,2,1)]),(0,[(2,3,2),(1,0,5),(2,2,1)]),(13,[(0,0,3),(1,1,4)]),(2,[(0,1,4),(2,4,1)]),(2,[(2,2,1),(2,1,2)]),(5,[(1,1,2),(0,0,5)]),(4,[(0,0,4),(1,1,2)]),(2,[(2,3,2),(2,1,5),(0,1,2)]),(3,[(1,1,2),(2,3,5)]),(0,[(1,0,1),(1,0,4),(1,1,2),(2,0,7)]),(18,[(2,1,2),(2,0,4)]),(36,[(0,0,2)]),(0,[(1,2,3),(1,0,1),(1,4,6)]),(2,[(0,1,4),(1,2,5),(1,1,4),(0,0,7)]),(0,[(1,0,4),(1,0,1),(0,4,6),(2,0,1)]),(2,[(0,0,4),(2,5,1),(0,0,2),(2,1,7)]),(2,[(0,0,4),(2,5,1),(2,3,2),(0,0,2),(2,1,8)]),(5,[(2,4,2),(2,1,3)]),(5,[(1,2,3),(2,3,4)]),(2,[(2,3,2),(0,1,2)]),(4,[(0,1,3)]),(5,[(0,2,3)]),(0,[(2,3,2),(2,4,5),(2,0,2)]),(0,[(2,3,2),(1,1,5),(2,0,2)]),(35,[]),(0,[(1,0,4),(0,0,4)]),(3,[(1,1,2),(2,0,2)]),(5,[(1,1,2),(2,0,2)]),(5,[(1,1,2),(2,0,1)]),(2,[(0,1,4),(1,3,5)]),(5,[(1,1,2),(2,5,3),(2,3,1)]),(7,[(1,1,2),(1,4,5)]),(4,[(1,1,2),(2,0,5)]),(4,[(1,1,2),(2,0,2)]),(4,[(1,1,2),(2,0,1)]),(0,[(2,3,2),(1,4,5),(1,0,3),(2,7,2)]),(0,[(1,0,1),(2,3,2),(1,0,6),(2,2,1)]),(3,[(1,1,3),(0,0,5),(1,1,2)]),(2,[(0,1,4),(1,2,5),(1,1,4)]),(2,[(2,1,2),(1,1,4),(0,0,6)]),(0,[(1,0,1),(1,0,4),(0,0,4)]),(36,[(2,0,2)]),(2,[(0,0,1),(0,1,4),(2,3,6)]),(4,[(0,0,4),(1,1,2),(0,0,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,10,12,13,14,26,28,29,30,33,34,35,36,38,41,42,44,46,50,51,52,54,57,58,60,62],[0,1,7,8,9,11,15,16,17,18,19,20,21,22,23,24,25,27,31,32,37,39,40,43,45,47,48,49,53,55,56,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 324 324 (Nat.pow 2 34 - 1) 30 34 (Nat.pow 2 34) (mkRep 34 30) (Nat.pow 2 1020 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,6,2,7,3,13,4,5,9,8,12,20,11,10,24],[23,22,15,25,18,16,17,30,19,21,29,31,26,32,14,28],[40,34,33,39,38,51,56,76,58,53,42,48,61,36,65,49],[68,66,52,107,69,324,55,27,41,327,328,329,330,78,46,325],[332,331,336,350,108,146,338,355,370,47,45,57,44,326,334,368],[348,352,353,74,50,333,344,335,393,341,349,354,351,364,342,371],[373,374,378,97,59,390,392,339,340,345,347,363,365,366,130,386],[143,418,84,389,178,360,346,182,356,367,361,372,193,377,382,379],[385,358,160,64,77,98,223,383,391,161,337,369,375,380,381,387],[357,394,219,411,406,441,447,170,431,452,456,484,486,185,117,181],[343,197,359,362,376,230,388,395,407,171,134,434,445,459,142,488],[489,491,492,497,115,62,408,419,433,449,454,479,485,81,190,123],[384,429,435,460,490,106,228,481,487,397,396,404,403,400,401,399],[402,409,410,425,417,423,416,430,206,432,437,156,442,438,448,451],[450,455,464,482,483,440,446,428,458,207,240,192,85,43,72,136],[239,224,461,412,73,444,453,501,503,493,506,498,508,474,229,398],[426,415,420,421,424,422,427,439,443,470,196]]
def stop_d_4 : List (List Nat) := [[w8,w117,w87,w5,w6],[w8,0x20a020a00080008,w10,w5,w6],[w8,0x545c545c747c747c,w10,w5,w6],[w8,0xa8a0a8a088808880,w10,w5,w6],[w8,w87,w10,w12,w5],[w31,w21,w52,w5,w3],[w158,w21,w10,w5,w3],[w15,w39,w5,w41,w6],[w10,w12,w5,w41,w14],[w1,0xfcf0fcf0ccf0ccc0,w5,w41,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 6 [0x821df0821df0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w222,w21,w10,w5,w3,w4],[w22,w57,w21,w10,w5,w4],[w8,w117,w10,w5,w14,w6],[w8,w21,w52,w5,w3,w6],[w8,w21,w10,w35,w5,w6],[w8,w21,w10,w30,w5,w6],[w8,w21,w10,w12,w5,w3],[w8,w52,w10,w5,w14,w6],[w8,w29,w265,w2,w3,w6],[w8,w87,w10,w5,w6],[w8,w10,w2,w5,w266,w3],[w8,w10,w12,w5,w14],[w57,w21,w52,w5,w3,w4],[w57,w21,w10,w30,w5,w4],[w117,w87,w5,w3,w4,w6],[0x202020288888888,w31,w10,w2,w5,w3],[w231,0x3030000fcfc0000,w1,w0,w2,w3],[w231,w31,w38,w0,w2,w3],[0x20a020a00080008,w10,w5,w3,w4,w6],[0x3000303fc00fcfc,w59,w1,w0,w2,w3],[0x3000303fc00fcfc,w1,w0,w2,w12,w3],[w31,w21,w10,w0,w5,w3],[w31,w21,w10,w12,w5,w3],[w31,w21,w10,w5,w3],[w31,w11,w29,w5,w3,w33],[w31,w11,w10,w0,w5,w3],[w31,w11,w10,w5,w3],[w31,w52,w10,w2,w5,w3],[w31,w29,w10,w0,w2,w3],[w31,w29,w10,w2,w5,w3],[w31,w29,w232,w2,w3],[0x3030300fcfcfc00,w59,w1,w0,w2,w3],[w158,w59,w1,w0,w2,w3],[w158,w10,w2,w12,w5,w3],[w158,w10,w2,w5,w3],[w158,w38,w0,w2,w12,w3],[w59,w1,w0,w2,w41,w3],[0x3ff03ff00000000,w21,w10,w5,w3,w4],[w21,0x33ff33ff00000000,w10,w5,w3,w4],[w21,w52,w12,w5,w3,w4],[w21,w52,w5,w3,w186,w4],[w21,w52,w5,w3,w50,w6],[w21,0xaaa8aaa888888888,w5,w3,w4,w6],[w21,w10,0xccffccff00000000,w5,w3,w4],[w21,w10,w105,w5,w3,w4],[w21,w10,w12,w5,w3,w137],[w21,w10,w12,w5,w3,w50],[w21,w10,w5,w3,w227,w4],[w21,w10,w5,w3,w51,w4],[w11,w10,w105,w5,w3,w4],[w11,w10,w5,w3,w51,w4],[w225,w87,w5,w3,w4,w6],[w229,0xaaa0aaa0a8a0a8a0,w5,w3,w4,w6],[w15,w39,w69,w5,w4,w6],[w15,w1,w5,w41,w14,w6],[0x545c545c747c747c,w10,w5,w3,w4,w6],[0x555f555f00000000,w87,w10,w5,w3,w4],[0xa8a0a8a088808880,w10,w5,w3,w4,w6],[w29,w232,w2,w3,w51,w4],[w125,w1,w0,w2,w41,w6],[w87,w10,w30,w5,w4,w6],[w87,w10,w12,w5,w3,w4],[w39,w95,w0,w69,w5,w4],[w39,w10,w12,w5,w3,w4],[w39,w1,w0,w5,w41,w6],[w10,w2,0xfc54fc54fc74fc74,w12,w3,w4],[w10,w2,w12,w5,w41,w3],[w10,w5,w266,w3,w14,w4],[w38,w0,w2,w12,w41,w3],[w1,w12,w5,w41,w14,w33],[w1,0xfcfcfcfccccccccc,w5,w41,w14,w6],[w1,w5,w41,0xfcfffcfcccffcccc,w14,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 129 [0x40f40fadb4f70cc,0x21fed4e05bf0ed0,0x4f05dfd5d5dad5d8,0xcdc0e0fd2e050f0b,0x9c40f4ad721df0bd,0xc9b9b00cccca0f9c,0xccc9c9ca0f00f1e9,0xc9b1e9c6bf6bf00c,0x366889c5b0e600f9,0xcc00f00e3010f1e0,0xb3430b00b00b010f,0x4421f721df0b60f7,0xc4fd2e0b48ed481d,0xe0b60fb4f0b0b9,0xc050fb4f0b0b050f,0xa1faca]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 72 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w81,w8,w112,w1,w0,w2,w3],[w81,w112,w1,w0,w2,w3,w50],[0x3030000fcfc,w59,w1,w0,w2,w3],[0x3000300fc00fc,w59,w1,w0,w2,w3,w4],[w224,w10,w2,w12,w5,w3,w4],[0xaa00aa00a800a8,w38,w0,w2,w12,w3,w4],[w71,w59,w1,w0,w2,w3,w4],[w71,w157,w0,w2,w25,w5,w6],[w71,w157,w0,w2,w25,w6],[w71,w38,w0,w2,w12,w3,w4],[w71,w1,w0,w2,w25,w49,w6],[w71,w1,w0,w2,w5,w41,w6],[w71,w1,w36,w2,w25,w5,w6],[w43,w21,w10,w5,w3,w4,w6],[w222,w10,w2,w5,w3,w4],[w22,w8,w230,w1,w0,w2,w6],[w22,w8,w112,w1,w0,w2,w6],[w22,w57,w10,w2,w5,w4],[w22,w21,w10,w5,w3,w4,w6],[w22,w111,w1,w0,w2,w4,w6],[w22,w262,w1,w0,w2,w4,w6],[w22,w10,w2,w12,w5,w3,w4],[w22,w1,w0,w2,w5,w41,w6],[w22,w1,w0,w2,w41,w6],[w22,w1,w36,w2,w25,w5,w6],[w22,w1,w36,w2,w25,w6],[w8,w117,w10,w2,w5,w3,w6],[w8,w179,w29,w0,w2,w3,w6],[w8,w59,w1,w0,w2,w12,w3],[w8,w59,w1,w0,w2,w3],[w8,w21,w10,w0,w5,w3,w6],[w8,w21,w10,w5,w3,w6],[w8,w229,w38,w2,w5,w3,w6],[w8,w15,w111,w2,w5,w3,w6],[w8,w15,w38,w2,w5,w3,w6],[w8,0x54fc5454fcfcfcfc,w1,w0,w2,w3,w6],[w8,w52,w10,w0,w2,w3,w6],[w8,w52,w10,w2,w5,w3,w6],[w8,w29,w183,w0,w2,w3,w6],[w8,w112,w1,w0,w5,w14,w6],[w8,w111,w95,w0,w2,w3,w6],[w8,w125,w1,w0,w2,w12,w6],[w8,w87,w10,w0,w2,w6],[w8,w10,w2,w12,w5,w3],[w8,w10,w5,w14,w6],[w8,w38,w1,w0,w2,w12,w3],[w8,w38,w0,w2,w12,w3],[w8,w1,w36,w2,0xfc33fc30fc33fc30,w6],[w8,w1,w265,w2,w5,w3,w6],[w8,w1,w12,w5,w14,w33],[w8,w1,w5,w223,w6],[0xff00cc00ff00cc,w1,w36,w2,w25,w5,w6],[0xff00fc00ff0000,w1,w0,w2,w69,w5,w6],[w57,w21,w10,w0,w5,w3,w4],[w57,w21,w10,w5,w3,w4],[w57,w52,w10,w2,w5,w3,w4],[w117,w10,w5,w3,w14,w4,w6],[w107,w1,w0,w2,w41,w3,w6],[0x202020202aa02aa,w29,w0,w2,w3,w4,w6],[0x202020288888888,w10,w2,w12,w5,w3,w4],[w231,w59,w1,w0,w2,w3,w4],[w231,w38,w0,w2,w12,w3,w4],[w230,w110,w0,w2,w3,w4,w6],[0x2020202fcfcfcfc,w1,w0,w2,w3,w4],[w116,w21,w10,w5,w3,w4,w6],[0x3030000fcfc0000,w59,w1,w0,w2,w3],[w31,w59,w1,w0,w2,w3],[w31,w11,w29,w0,w5,w3,w6],[w31,w11,w1,w0,w5,w3,w33],[w31,w11,w1,w5,w3,w33],[w31,w85,w95,w2,w5,w3],[w31,w29,w95,w0,w2,w3],[w31,w29,w1,w0,w2,w3,w33],[w31,w29,w1,w2,w5,w3,w33],[w31,w10,w1,w0,w2,w5,w3],[w31,w10,w1,w2,w5,w3],[w31,w10,w0,w2,w5,w3],[w31,w10,w2,w12,w5,w3],[w31,w10,w2,w5,w3],[w31,w38,w0,w2,w12,w3],[w31,w1,w232,w2,w5,w3],[w158,w1,w0,w2,w12,w3,w58],[w54,w1,w36,w2,w25,w3,w6],[w59,w29,w1,w0,w2,w3,w4],[w59,w1,w0,w2,w12,w3,w50],[w59,w1,w0,w2,w3,w51,w4],[w59,w1,w0,w2,w3,w137],[w59,w1,w0,w2,w3,w50],[0x3ff030300ff0000,w1,w36,w2,w5,w3,w6],[0x808080808080808,w52,w10,w5,w3,w4,w6],[w21,w13,w10,w5,w3,w4,w6],[w21,w52,w0,w5,w3,w4,w6],[w21,w52,w5,w3,w4,w6],[w21,w10,w35,w5,w3,w4,w6],[w21,w10,w0,w12,w5,w3,w4],[w21,w10,w0,w5,w3,w186,w4],[w21,w10,w0,w5,w3,w50,w6],[w21,w10,w30,w5,w3,w4,w6],[w21,w10,w12,w5,w3,w4],[w21,w10,w5,w3,w45,w4,w6],[w21,w10,w5,w3,w68,w4,w6],[w21,w10,w5,w3,w186,w4],[w21,w10,w5,w3,w50,w6],[w11,w110,w5,w3,w4,w6,w33],[w11,w1,w0,w5,w41,w3,w6],[w11,w1,w36,w25,w5,w3,w6],[w11,w1,w36,w5,w3,w6,w53],[w11,w1,w105,w5,w3,w4,w33],[w11,w1,w5,w3,w51,w4,w33],[w89,w52,w10,w5,w3,w4,w6],[w185,w1,w2,w25,w5,w3,w6],[w185,w1,w2,w5,w3,w6,w53],[w225,w87,w0,w2,w3,w4,w6],[w229,w38,w5,w3,w14,w4,w6],[w15,w39,w5,w3,w4,w6,w58],[w15,w38,w5,w3,w14,w4,w6],[w15,w1,w2,w5,w41,w3,w6],[w15,w1,w2,w5,w3,w228,w6],[w15,w1,w69,w5,w14,w4,w6],[0x555f555f00000000,w87,w10,w0,w2,w3,w4],[w258,w1,w2,w25,w5,w3,w6],[w27,w157,w0,w25,w5,w3,w6],[w27,w1,w0,w5,w41,w3,w6],[w27,w1,w36,w25,w5,w3,w6],[w52,w10,w0,w2,w3,w50,w6],[w52,w10,w2,w12,w5,w3,w4],[w52,w10,w2,w5,w3,w186,w4],[w52,w10,w2,w5,w3,w50,w6],[w52,w10,w5,w3,w14,w4,w6],[w29,w157,w0,w2,w25,w3,w6],[w29,w95,w0,w2,w69,w3,w4],[w29,w95,w0,w2,w3,w51,w4],[w29,w38,w0,w2,w12,w3,w4],[w29,w1,w0,w2,w41,w3,w6],[w29,w1,w0,w2,w3,w228,w6],[w111,w1,w0,w2,w25,w3,w6],[w111,w1,w0,w2,w3,w6,w53],[0xaa02aa0288008800,w10,w2,w5,w3,w4,w6],[w125,w10,w2,w5,w3,w4,w6],[w87,w10,w0,w5,w3,w4,w6],[w87,w10,w5,w3,w4,w6],[0xaaa0aaa0a8a0a8a0,w38,w0,w5,w3,w4,w6],[w39,w38,w0,w5,w3,w4,w6],[w39,w1,w0,w69,w5,w4,w6],[w39,w1,w12,w5,w3,w4,w33],[0xaaa8aaa888888888,w10,w2,w5,w3,w4,w6],[w95,w1,w0,w69,w5,w14,w4],[w10,w1,w2,w105,w5,w3,w4],[w10,w1,w2,w5,w3,w51,w4],[w10,w1,w12,w5,w3,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 72) (nx := stop_x_5) (decHints stop_P 722 [0xb83f60b0b1e00c0c,0x1ecb0e093f1e00b0,0xe0b0e600b3a330e0,0x1e0b9b9bad9b0c2,0x40f9b0b1e62e0b22,0xf00b4ad0b0b9b9b,0x30c4f0a304e0b4,0x31f70bd5e80e02e3,0x56f0e0a3fb1f021f,0xde01df0e301e3200,0xfed0e06d6d334e0f,0x1e010f06d06de01d,0x60fed07300a03083,0xdfef0df02b0150f0,0xe35bf0e0c4f08ef0,0xa1f031e03380e07,0x300dc10f5e0a2f0e,0xf01fe0dc3e0c1f00,0x6e0a1f05d21f5d60,0xf0e025e0c1f02eeb,0x5e300e30e020e0b2,0x4e0d1f0a3cb50fcb,0x6b221e0c1f00eb4f,0xe37e000fe2bee00e,0x41ecc41fad477001,0x6d40f6d470f1e9c4,0xd4f0ebd0b70f746d,0xd2fc2f1a0421fb0f,0x2e6d49c422661e1f,0x5b002e6d2f004b4b,0xcccf1f7b7b51f60e,0xfcccc1e7b9b9b00c,0xe4fe4f80f0ee4f51,0x2e9b1e9c0e0c2e9c,0xf1e602f3e6889c9c,0x9c671f651f7b5b61,0x9b9b61ff1f9b5b66,0xbf3ee4f003e0c9ca,0xa0f80fa0fa0f6bf6,0xb0b66f5b6a0f71f,0xb66ae9c0b0b0e66f,0xe9ca0f663ce2f9b5,0xb0060e0c9e9c0e62,0xfe4fc2fe4f9bb3f9,0xf0b0b61e0b2e9be4,0x1e6bf0e0c0de0c66,0x6fa0f6612f6bff2f,0x6f1e0b2e66f0b0b6,0x6004b4b60b0b66f6,0xc3f0e9b0c0c66e1f,0x5b0c0ce4fe4f889b,0xfaa1e9c3e602f61e,0x600d3f0030d3f076,0xc7cbb330e0c0f006,0x4e3fcccc8d9c9c47,0xf70f4ed13f403f4e,0x86fcccc8d32f4422,0x1df33477e2f477fd,0x3fcccc8d0b32f411,0xdf621df44f4f00ff,0x4f0e403f0b0b621,0xff2fccb3f05fccad,0x442f423f0e710fd0,0x11dfcc422f1e9c0e,0xdcc311df311dfcc3,0x1df13f1e3000ecc8,0xf080e32b4e0d0f11,0xb3887c44062f0b52,0xa6fa6f396f4315f0,0x1df7b7b2b314f2b,0x7b24f43072f032bf,0xe833825f3b33f0e4,0x412f403f7400e830,0x735f70b13f3022f7,0x34f341df4800460f,0x21df60ebd0e020a8,0x49c9c0644121df02,0xb44f35f0b0b4315f,0xf425f0b0b1d41e0,0xb58f0e0b440b44b,0x440b0ba1f2e0b54f,0xf24f3a6f396f0e0b,0x4b4f0b0b45f1b443,0x2f9b9c43f9c423f7,0xb0bdc62f521df5,0xb4f0e0b45f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w10,w2,w105,w5,w3,w4],[w10,w2,0xfc54fc54fc74fc74,w5,w3,w4,w6],[w10,w2,w12,w5,w3,w51,w4],[w10,w2,w12,w5,w3,w137],[w10,w2,w12,w5,w3,w50],[w10,w2,w5,w3,w227,w4],[w10,w2,w5,w3,w51,w4],[w10,0xf2f2f2f2f0f0f0f0,w5,w3,w4,w6],[w10,w12,w5,w3,w14,w4],[w38,w1,w0,w2,w12,w3,w50],[w38,w0,w2,w12,w3,w51,w4],[w38,w0,w2,w12,w3,w137],[w38,w0,w2,w12,w3,w50],[w38,w0,w2,w266,w3,w4],[w1,w0,0xcecccecececccece,w2,w3,w6,w53],[w1,w0,w2,w25,w12,w3,w74],[w1,w0,w2,w12,w41,w3,w58],[w1,w0,w2,w12,w49,w3,w53],[w1,w0,w2,w12,w3,w228],[w1,w0,w2,w264,w49,w3,w6],[w1,w0,w2,w5,w41,w14,w6],[w1,w0,w2,w41,w14,w6],[w1,w0,w25,w12,w14,w4,w6],[w1,w0,w25,w49,w14,w6],[w1,w0,w12,w5,w41,w14,w6],[w1,w0,w5,w41,w14,w4,w6],[w1,w0,w5,w41,w14,w6],[w1,w36,w2,w25,w12,w3,w6],[w1,w36,w2,w25,w5,w14,w6],[w1,w36,w2,w12,w5,w3,w53],[w1,w36,w2,w264,w5,w3,w6],[w1,w36,w2,w5,w41,w3,w6],[w1,w36,w25,w5,w14,w6],[w1,w232,w2,w5,w3,w51,w4],[w1,w2,w12,w5,w41,w3,w33],[w1,w2,0xfcfcfcfccccccccc,w5,w41,w3,w6],[w1,w2,w5,w41,0xfcfffcfcccffcccc,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 72) (nx := stop_x_5) (decHints stop_P 193 [0xb007e0b9b9b41f9b,0xb000b0e1d083f0b0,0xe0c3e1d9b9b05f9,0x55f004e30d0f0e0,0xdc7c7c42f7c0064f,0xf521df05e0b0e60e,0x440bdcdc4e9cdc04,0x4b0b0b1e64405e0b,0xb54f444b4b0ebd0e,0xbdc0e0b1d1ddc4e0,0xbc1f2e0b0edc0,0x60076f1e04b4b0e6,0x3b1fa3fb2f0e3226,0xb1f002e30e020e,0x1e03e3aa0eac00e3,0xf065f1ecb3e00b0b,0xb6f72f3acaca00d1,0x2eac5e30c6f033,0xf009e830307301e3,0xf8aa9c34f0b2e375,0xc6f0a65f0d1fa2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 187 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xaaaaaaaa,w22,w1,w0,w2,w12,w3,w4],[0xaaaaaaaa,w31,w1,w0,w2,w5,w3],[0xaaaaaaaa,w1,w0,w2,w12,w3,w68,w4],[0xaaaaaaaa,w1,w0,w2,w5,w3,w51,w4],[w81,w71,w54,w1,w0,w2,w3,w4],[w81,w8,w54,w1,w0,w2,w3],[w81,w117,w1,w0,w2,w3,w4],[w81,w54,w29,w1,w0,w2,w3,w4],[w81,w54,w1,w0,w2,w3,w50],[w81,w112,w1,w0,w2,w5,w3,w4],[w81,w112,w1,w0,w2,w3,w4],[0xff000000fc,w86,w1,w0,w2,w5,w6],[0x3000000ff0000,w1,w0,w2,w12,w5,w3,w6],[0xa800a800a800a8,w8,w1,w0,w2,w5,w6],[w224,w8,w10,w0,w2,w6],[w224,w10,w2,w5,w3,w4,w6],[0xaa00aa00a800a8,w38,w0,w2,w5,w3,w4,w6],[w71,w8,w1,w0,w2,w25,w5,w6],[w71,w8,w1,w0,w2,w25,w6],[w71,w8,w1,w0,w2,w5,w49,w6],[w71,w8,w1,w0,w2,w49,w6],[w71,w1,w0,w2,w12,w3,w4,w58],[w71,w1,w0,w2,w69,w5,w4,w6],[w43,w8,w184,w1,w0,w2,w6],[w43,w8,w183,w1,w0,w2,w6],[w43,w8,w1,w36,w2,w49,w6],[w222,w1,w2,w5,w3,w4,w33],[w22,w8,w54,w1,w0,w2,w6],[w22,w8,w1,w0,w2,w25,w5,w6],[w22,w8,w1,w0,w2,w25,w6],[w22,w8,w1,w0,w2,w12,w5,w6],[w22,w8,w1,w0,w2,w12,w6],[w22,w8,w1,w0,w2,w49,w6],[w22,w8,w1,w36,w2,w5,w6],[w22,w57,w1,w2,w5,w4,w33],[w22,w230,w1,w0,w2,w3,w4,w6],[w22,w29,w1,w0,w2,w68,w4,w6],[w22,w112,w1,w0,w2,w3,w4,w6],[w22,w110,w1,w0,w2,w5,w4,w6],[w22,w10,w2,w5,w3,w4,w6],[w22,w1,w0,w2,w49,w4,w6],[w22,w1,w0,w2,w221,w4,w6],[w22,w1,w0,w12,w5,w14,w4,w6],[w22,w1,w181,w2,w5,w4,w6],[w22,w1,w2,w12,w5,w3,w4,w33],[0xff000000fc0000,w86,w1,w0,w2,w5,w6],[w8,w86,w1,w0,w2,w5,w6],[w8,0x200020202000202,w1,w0,w2,w3,w6],[w8,w107,w1,w0,w2,w25,w3,w6],[w8,w107,w1,w0,w2,w3,w74,w6],[w8,w179,w1,w0,w2,w25,w3,w6],[w8,w179,w1,w0,w2,w5,w3,w6],[w8,w179,w1,w0,w2,w3,w6],[w8,w54,w1,w0,w2,w25,w3,w6],[w8,w54,w1,w0,w5,w14,w6],[w8,w54,w1,w36,w2,w5,w3,w6],[w8,0x3ff030300000000,w1,w0,w2,w5,w3,w6],[w8,0x3ff030300ff0000,w1,w0,w2,w5,w3,w6],[w8,w184,w1,w0,w66,w14,w6],[w8,w21,w10,w0,w2,w3,w6],[w8,w11,w1,w0,w25,w5,w3,w6],[w8,w11,w1,w0,w5,w3,w74,w6],[w8,0xf030f030f000f00,w1,w0,w2,w6],[w8,w185,w1,w2,w5,w3,w6],[w8,w15,w1,w2,w25,w5,w3,w6],[w8,w15,w1,w2,w5,w49,w3,w6],[w8,w15,w1,w2,w5,w3,w74,w6],[w8,w15,w1,w2,w5,w3,w6,w58],[w8,0x3033303030333030,w1,w0,w14,w6],[w8,w106,w1,w5,w14,w6],[w8,w258,w1,w2,w5,w3,w6],[w8,0x8a888a8a8a888a8a,w1,w0,w2,w3,w6],[w8,w27,w1,w0,w25,w5,w3,w6],[w8,0xa800a8a8a800a8a8,w1,w0,w2,w5,w3,w6],[w8,0xa800a8a8a800a8a8,w1,w0,w2,w3,w6],[w8,w29,w1,w0,w2,w25,w3,w6],[w8,w29,w1,w0,w2,w49,w3,w6],[w8,w29,w1,w0,w2,w3,w74,w6],[w8,w112,w1,w0,w2,w5,w3,w6],[w8,w111,w1,w0,w2,w66,w3,w6],[w8,w111,w1,w0,w2,w5,w3,w6],[w8,w111,w1,w0,w2,w49,w3,w6],[w8,w111,w1,w0,w2,w3,w6],[w8,w183,w1,w0,w2,w5,w3,w6],[w8,w183,w1,w0,w2,w14,w6],[w8,w125,w1,w0,w2,w5,w4,w6],[w8,w263,w1,w0,w2,w66,w6],[w8,w263,w1,w0,w2,w74,w6],[w8,w263,w1,w0,w2,w6,w53],[w8,w95,w1,w0,w2,w25,w3,w6],[w8,w95,w1,w0,w2,w49,w3,w6],[w8,w261,w1,w0,w2,w5,w3,w6],[w8,w10,w0,w2,w259,w3,w6],[w8,w10,w0,w2,w14,w6],[w8,w10,w2,w5,w3,w6],[w8,w38,w0,w2,w5,w3,w6],[w8,w1,0xccc0ccc0fff0fff0,w0,w2,w6],[w8,w1,w0,0xcecccecececccece,w2,w3,w6],[w8,w1,w0,w28,w2,w3,w74,w6],[w8,w1,w0,0xeceeecececeeecec,w2,w3,w6],[w8,w1,w0,w265,w2,w3,w6],[w8,w1,w0,w2,0xf0fff0fff0fcf0fc,w6],[w8,w1,w0,w2,0xf8faf8f8f8faf8f8,w3,w6],[w8,w1,w0,w2,0xfaf0fafaf0f0f0f0,w3,w6],[w8,w1,w0,w2,0xfc00fcfc00000000,w5,w3,w6],[w8,w1,w0,w2,w25,w12,w3,w6],[w8,w1,w0,w2,w12,w5,w3,w74],[w8,w1,w0,w2,w12,w5,w3,w53],[w8,w1,w0,w2,w12,w49,w3,w6],[w8,w1,w0,w2,w12,w3,w58],[w8,w1,w0,w2,w264,w5,w3,w6],[w8,w1,w0,w2,w5,0xfcfffcfc00000000,w3,w6],[w8,w1,w0,w2,w5,w41,w3,w6],[w8,w1,w0,w2,w5,w226,w6],[w8,w1,w0,w2,0xfcfffcfccccccccc,w3,w6],[w8,w1,w0,w2,0xfcfffcfcf0f0f0f0,w3,w6],[w8,w1,w0,w2,w223,w6],[w8,w1,w0,w66,w49,w14,w6],[w8,w1,w0,w25,w5,w14,w6],[w8,w1,w0,w25,w14,w6],[w8,w1,w0,w12,w5,w14,w4,w6],[w8,w1,w0,w12,w5,w14,w6],[w8,w1,w0,w5,w49,w14,w6],[w8,w1,w0,w49,w14,w6],[w8,w1,w36,w2,w135,w6],[w8,w1,w36,w2,w12,w5,w3,w6],[w8,w1,w36,w5,w14,w6],[w8,w1,w2,w12,w5,w3,w33],[w8,w1,w5,w14,w6,w33],[0xff00fc00ff0000,w1,w0,w2,w12,w5,w3,w6],[w57,w21,w10,w0,w2,w3,w4],[w57,w10,w0,w2,w259,w3,w4],[w57,w10,w2,w5,w3,w4],[w86,w107,w1,w0,w2,w4,w6],[w86,w11,w1,w0,w5,w4,w6],[w86,w15,w1,w2,w5,w3,w4,w6],[w86,w15,w1,w2,w5,w4,w6],[w86,w85,w1,w2,w5,w4,w6],[w86,w29,w1,w0,w2,w5,w4,w6],[w86,w29,w1,w0,w2,w3,w4,w6],[w86,w29,w1,w0,w2,w4,w6],[w86,w1,w0,w2,w5,w50,w6],[w117,w10,w2,w5,w3,w4,w6],[w117,w38,w0,w2,w3,w4,w6],[w107,w31,w1,w0,w2,w3,w6],[w107,w1,w0,w2,w69,w3,w4,w6],[w107,w1,w0,w2,w3,w51,w4,w6],[w107,w1,w0,w2,w3,w136,w6],[0x202020202aa02aa,w1,w0,w2,w5,w3,w4,w6],[w230,w1,w0,w2,w3,w68,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1855 [0x9e0c2e5b01e0b22,0x1dfa0f401df5e5b0,0x1df401df0ea0f40,0xe0b7a0b0ba0b0b4,0x71f20010f0440ba,0x5f6601e34e2ad21e,0xf2024d6f1e20e464,0x60e24a02e240f285,0xd40f4460e45e60e2,0xe0ac2e33e005fe8a,0xb330e04e8a00a330,0xe02e33e001fe82b2,0xfe01e30cfe04eeb5,0x660b40e0b1e47704,0xb0b0b447e0bbd1df,0xb1e402e0bfd0b4ee,0xf0b7011df223e0,0xf60f93f02b3300b,0x93f5e05e81e031f7,0x31f0e08850f801e,0x2b053f331e09e80,0xe53f5e03e833031f,0x2e3002e80031f000,0x5e01b441b010fa1f,0xe23e020e01e8e6f2,0xe35e6c0e07e82e04,0x42fcb0e030881e02,0x2e33e06e875f1ecb,0x60e5b220c2e0b0e6,0xe02e0b2e6b66b0f,0x2d2f8822e03e2077,0xe251fcb13320e02e,0x3e8f6ff6f0033000,0x1e8f11dff11df6e0,0xe08e80020e088f1f,0xf0e023e0b3fa300f,0xcf2f6c5e02e6b013,0x6c8c2f86c1e06c6,0xf21e06e82203e38e,0x3e08e80020e0021d,0xf51f2e05e16e82e3,0xe0b2e38e08e800f1,0x60ed01df0e0b1e62,0xf922aa43e9b66e1f,0x2f190e24492b2bc2,0x440b0e260e12b2bd,0xbb0f5e0b7eeb7bf,0xbeb32ff31df640e,0x2f0b66ebeb1e0b77,0xb0be1f1e0b02e0be,0x3e256f00021df220,0x993e2b1fa223e611,0xf1e10b1e1d0e51e6,0x2f1e0b5e9b1e301d,0x74e30e0ae800e0be,0xe0ce82e33e07e80e,0xb2e33e08e8114e30,0x2ecb122004e284ec,0xcb828cb0e82021e8,0x8cb20acbcb00aa00,0x13e82b893f80ecb8,0x8cbcb6e893f8812f,0x3f2e8a00a0e93fae,0xe30230cb0095f209,0xeab2e32e003f8825,0x3e20eef0df3320,0x95f08bf00e22eab,0x14e0bb0ab301330,0xa314e0228bf0a0a3,0x1e08e21e04e2b0a0,0xe5d0e6d37e06e8,0xf06d2e5d6e06d6d,0x1e868f1e06d6d00c,0xe07ea09fe0338820,0xf8807f0e89e09ea5,0x8804e800e800e878,0x88180e007fae9bf,0xf831e0811e855f0e,0x64f211df211df0a5,0xefe08abab3211df,0x3e35e10bfe811fe3,0x82e3abfce300fe2b,0xf5e31e81e32b301e,0x7e27e03d31dfc31d,0x17f1e22e02e26e01,0x1801002b00e8b5f,0x1e93f6e82ecb8cb8,0xcb880ecb82ecb1e8,0x12f80cb1e8bbf0cb,0xa0a82b82202882b8,0x2b0083001886fa00,0x2021e86eb90df02b,0x2e800827f853f882,0x27f853f80e255f01,0x888f6e853f822028,0xa1e81e53f4e80e2,0x3f1e822f8820e8a0,0x7f76f22a104fcb05,0x1e85e02e38e6c4e3,0xe0f81114f6e990df,0xf01e80e02e89e04e,0xe33e08e82e0330e6,0xf86e05e8005e8009,0x80e0337e01e8b31d,0xa8cbcb4e05e8004e,0xcba002b30ecba5d,0xa02b35d22f5d22a8,0xf35d0eee0df5d5d0,0xebd5e5d7e02e0b0d,0xfe37e0bdbd02e5d3,0x41f037e023f2e00c,0xf0c0f11fe07e32e0,0xe00eeb05d80f5df3,0xeeb6e041f1e035,0x20d3f300fe0e3f0e,0xe01df2fb0dffb0df,0x1e02e75e33e20e02,0xe2b08fe32e0d0f02,0x5e801fe33ef0f01f,0x22e818e27e847f,0x6e85e02b0020a22a,0xaae37e01e53f3e80,0x2201e3a0e304f6e,0xe806fe00ea6e31ea,0x85e37e003fe75e01,0xa8e05e32e53f04fe,0xa3300ac7e07e24e,0xa2e30e057f0cbcbf,0xf200a0e3057f0a00,0xcb200a330067f0db,0x8f00200a330067f0,0xd0f005f0277f4e09,0xf2271f261f5e21e0,0x7330e0ebfac8f1d,0xf200a2e30e0accb0,0xe300cb0cb0ac9f1d,0x707e30e003fe80a2,0x1e31e03ea00fe01e,0xe000fe8de01ea6e0,0x62f03de2b0afe38,0x82e0c5f29e0be32e,0x6e074f226e32e08e,0x87f23020e8fbf1e8,0x375fde31e0ee84e3,0xe8be387f02fe375f,0x1df0b3f1df5e30ef,0xe3a0b1d1d1e0b50f,0xd0df6e34f1df0cf1,0xe33e0a8fa8f336ed,0xe32e6b225e352f3,0x9e80e32387f24e32,0x225e374f225e31e0,0xbe8be387f01fe31,0x13e0ae31174f6e3,0x7e7d0df1e01e89e,0x9f1dfde032e031e,0xbb006b31e0dbfcbf,0x3003fe8be3fbf9e3,0xf7e01cf05e32e1ce,0x30e0e3f01eee0d,0xf0bfe06b225e052f,0x2e13e041f0de1b0d,0x62f8e08c2e052f0,0xacac0e31e0ac5e,0x744b8fb8f447446a,0x4cb40b1e6d440e6d,0x7446004472f46d2e,0xbd441ebd4e42e97f,0x9b74ebeb02e97f1e,0x2e0c2cf0e9bb0f2e,0x44f572f1e50c0e0b,0x1e9c1d40b1eeb466,0xebe1f1eeb1e53eeb,0x20eeb00e0b1d1d0b,0x20e41e4b0e20e44e,0xb13e4220e45e242e,0x887b7b880e14f88a,0x260e4662e45e7c22,0x20e426e41e20e42e,0x9928815b5b90e264,0x94e40e2882929882,0x81e461e46c6c4b4b,0x7c7c466e33e003fe,0x2e4b70b0b0e7cc8f,0xc25f60e46644a7f4,0xe42466480f4b0e7,0x3d922d8f41e4b4e2,0xe6aa992e9b5b693d,0x31df4b4665b5b880,0x4e20e4288499aa98,0x434f1e4880e41e4b,0x443f40eed0df]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[0x2aa02aa02020202,w1,w0,w2,w3,w4,w6],[0x303000003ff0000,w1,w0,w2,w69,w5,w3,w6],[w31,w11,w1,w0,w5,w3,w6],[w31,w15,w1,w2,w5,w3,w6],[w31,w73,w1,w0,w2,w5,w3],[w31,w85,w1,w2,w5,w3,w6],[w31,w29,w1,w0,w2,w5,w3,w6],[w31,w29,w1,w0,w2,w3,w6],[w31,w95,w1,w0,w2,w5,w3],[w31,w1,w0,w2,w12,w3,w58],[w31,w1,w0,w2,w5,w3,w33],[w31,w1,w0,w12,w5,w3,w14,w6],[w31,w1,w2,w12,w5,w3,w33],[w31,w1,w2,w5,w3,w33],[w54,w59,w1,w0,w2,w3,w4],[w54,w110,w1,w0,w2,w3,w4,w6],[w257,w29,w1,w0,w2,w3,w4,w6],[0x3030303cccccccc,w1,w2,w12,w5,w3,w4],[w59,w1,w0,w2,w12,w3,w4],[w59,w1,w0,w2,w5,w3,w4],[w59,w1,w0,w2,w3,w4],[w184,w1,w0,w2,w3,w6,w53],[w21,w10,w0,w2,w3,w186,w4],[w21,w10,w0,w2,w3,w50,w6],[w21,w10,w0,w5,w3,w4,w6],[w21,w10,w5,w3,w4,w6],[w21,w38,w0,w5,w3,w4,w6],[w11,w110,w0,w5,w3,w4,w6],[w11,w38,w0,w5,w3,w4,w6],[w11,w1,w0,w36,w2,w3,w6,w53],[w11,w1,w0,w105,w5,w3,w4,w6],[w11,w1,w0,w69,w5,w3,w4,w6],[w11,w1,w0,w5,w3,w260,w4,w6],[w11,w1,w0,w5,w3,w51,w4,w6],[w11,w1,w0,w5,w3,w136,w6],[w11,w1,w5,w3,w68,w4,w6,w33],[w220,w1,w0,w12,w5,w3,w4],[0xfff0f0f00ff0000,w1,w0,w36,w2,w3,w6],[w185,w1,w0,w2,w3,w6,w53],[w225,w10,w2,w5,w3,w4,w6],[w229,w38,w2,w5,w3,w4,w6],[w15,w110,w2,w5,w3,w4,w6],[w15,w38,w2,w5,w3,w4,w6],[w15,w1,w0,w2,w66,w3,w6,w53],[w15,w1,w2,w69,w5,w3,w4,w6],[w15,w1,w2,w5,w3,w226,w4,w6],[w15,w1,w2,w5,w3,w51,w4,w6],[w15,w1,w2,w5,w3,w136,w6],[w15,w1,w5,w3,w14,w4,w6,w58],[0x3232323230303030,w10,w0,w2,w3,w4,w6],[w106,w1,w12,w5,w3,w14,w4,w6],[0x33ff333300ff0000,w1,w0,w2,w66,w3,w6],[w85,w38,w2,w5,w3,w4,w6],[w85,w1,w2,w5,w3,w136,w6],[0xa0a8a0a8aaaaaaaa,w1,w0,w2,w135,w3,w4,w6],[0xa2a0a2a0a2a2a2a2,w1,w0,w2,w3,w4,w6],[0xa2a2a2a2a2a0a2a0,w1,w0,w2,w3,w4,w6],[w52,w10,w0,w2,w5,w3,w4,w6],[w52,w10,w0,w2,w3,w4,w6],[w52,w10,w2,w5,w3,w4,w6],[0xa8a8a8a8a800a800,w1,w0,w2,w5,w3,w4,w6],[w29,w1,w0,w2,w105,w3,w4,w6],[w29,w1,w0,w2,w12,w3,w4,w58],[w29,w1,w0,w2,w69,w3,w4,w6],[w29,w1,w0,w2,w5,w3,w136,w6],[w29,w1,w0,w2,w221,w3,w4,w6],[w29,w1,w0,w2,w3,w260,w4,w6],[w29,w1,w0,w2,w3,w226,w4,w6],[w29,w1,w0,w2,w3,w51,w4,w6],[w29,w1,w0,w2,w3,w136,w6],[0xa8a8a8a8a8aaa8aa,w1,w0,w2,w5,w3,w4,w6],[w112,w1,w0,w2,w3,w68,w4,w6],[w112,w1,w0,w5,w3,w14,w4,w6],[w262,w1,w0,w2,w5,w3,w4,w6],[w262,w1,w0,w2,w3,w4,w6],[w157,w1,w0,w2,w25,w5,w3,w6],[w157,w1,w0,w2,w25,w3,w6],[w125,w1,w0,w2,w12,w3,w4,w6],[w125,w1,w2,w5,w3,w4,w6,w33],[0xaa22aa22a020a020,w1,w0,w2,w3,w4,w6],[w87,w10,w0,w2,w3,w4,w6],[w39,w1,w0,w5,w3,w4,w6,w58],[0xaaa8aaa8aa00aa00,w1,w0,w2,w5,w3,w4,w6],[w110,w1,w0,w2,w12,w3,w4,w6],[w95,w1,w0,w2,w105,w3,w4],[w95,w1,w0,w2,w69,w5,w3,w4],[w95,w1,w0,w2,w5,w3,w51,w4],[w261,w1,w0,w5,w3,w14,w4,w6],[w10,w0,w2,0xf0faf0faf0f8f0f8,w3,w4,w6],[w10,w0,w2,0xf2f2f2f2f0f0f0f0,w3,w4,w6],[w10,w0,w2,w12,w5,w3,w4],[w10,w0,w2,w12,w3,w4],[w10,w2,w12,w5,w3,w4],[w10,w2,w5,w3,w68,w4,w6],[w10,w5,w3,w14,w4,w6],[0xaaaaaaaaa0a8a0a8,w1,w0,w2,w135,w3,w4,w6],[w38,w1,w0,w2,w12,w5,w3,w4],[w38,w1,w0,w2,w12,w3,w4],[w38,w1,w0,w5,w3,w14,w4,w6],[w38,w0,w2,w12,w5,w3,w4],[w38,w0,w2,w12,w3,w4],[w38,w0,w2,w5,w3,w50,w6],[w38,w0,w5,w3,w14,w4,w6],[w1,w0,w2,w25,w5,w3,w74,w6],[w1,w0,w2,w25,w49,w3,w6],[w1,w0,w2,w25,w3,w74,w6],[w1,w0,w2,w12,w5,w41,w3,w6],[w1,w0,w2,w12,w5,w3,0xff03ff00ffffff00,w6],[w1,w0,w2,w12,w3,w51,w4,w58],[w1,w0,w2,w12,w3,w137,w58],[w1,w0,w2,w12,w3,w50,w58],[w1,w0,w2,w69,w5,w3,0xfffffcfcfffffc00,w6],[w1,w0,w2,w5,w41,w3,w6],[w1,w0,w2,w5,w49,w3,w6,w53],[w1,w0,w2,w5,w3,w228,w6],[w1,w0,w2,w5,w3,0xff03ff00ffffff00,w6],[w1,w0,w2,w5,w3,0xffffff00fffcff00,w6],[w1,w0,w2,w41,w3,w6],[w1,w0,w2,w49,w3,w6,w53],[w1,w0,w66,w14,w6,w53],[w1,w0,w156,w12,w5,w3,w4],[w1,w0,w12,w5,w3,w14,w137,w6],[w1,w0,w12,w5,w14,w51,w4,w6],[w1,w0,w69,w5,w14,w4,w6],[w1,w36,w2,w25,w5,w3,w6],[w1,w36,w2,w5,w3,w6,w53],[w1,w2,w105,w5,w3,w4,w33],[w1,w2,w12,w5,w3,w51,w4,w33],[w1,w2,w5,w3,w227,w4,w33],[w1,w2,w5,w3,w51,w4,w33],[w1,w12,w5,w3,w14,w4,w33],[w1,w5,w3,w223,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1944 [0xb4b4b90e72e9b3e7,0x9d1b1b0c4b2e7bbb,0xa0fa0f7bdbdb889d,0x5b5b0b0b1e5b7b7b,0x5bb2fdbdb2e5bd4f,0xb7b889b9d5b5bd1f,0xb5b0c660e5b5e9b7,0xc0e5b9e7b1e5b665,0x68e7b5e9bbe5b0c0,0xb0e0c7b0ea0f0e7b,0x5b1e7b5b5b65f4e5,0x8f0e6d4f6a7bdbdb,0xf5b5b66880e3cf9e,0x5baa99aa7b7b0ea0,0x6f5b5b241df5b61e,0xb9bc3f5bf8f5b5bc,0xf60e5b88e11df663,0xe5b6665f65b3e609,0xc5e9b0e5b66c6f60,0x6004b4b63b3ba9c9,0xc0c1e619f65b5b0e,0xae7b9b9ba2f6e9b0,0x9b9bf8fb2f9b5b66,0x61e7b0e629f64cfa,0x660b0b0e9b2e7b0e,0xf1e0b31d0e62e90f,0x4e5b0060e0c90f90,0x60b0b2e9b0e639f6,0xde0c1e690f0b0b2e,0xfd1f1e0d0df4e0c0,0xb90f5b66e8f0d0d,0x59f0c49fe4fe4f0b,0xdf1e0b1e90f2e0c,0xc660b0b90f0c3e0d,0xe4b5e21e5b0e66e0,0x242b922424122660,0x221e64e22e55b5b2,0x27e51e5b6e9b1e5b,0xc64b79f4b662669f,0x7c25e661fb7fa2f0,0x2e4bbe2422d6f27c,0xc6ed626e9b4458f2,0x4662621f4b4b83f0,0x444b4b0c410f422e,0x85f4b25e50e4b5e2,0xcbcb47f0071f0c4b,0xcbbbbb002b9ecb0,0xa0b0ba0e4667446e,0xf0e41e8d0b0bcb4a,0x8db8f97f4489f4c7,0xf5bf0e6d3000eb8f,0x5cf06d0e5bfae05b,0xb2e471e4770e45e0,0xa9f99f3e46cf1e40,0xcc8d8dcce91dff4f,0x4f402f7cf463f1e4,0x7e40b5e472e4c7f2,0xf32f9cf8cfde4b9f,0xe4acf4cc8d8dccb6,0x4c0fcc8d5cf8dcc1,0x45e23e489f472f2e,0x222bae23e4224224,0x5e21e42e282f1e2b,0xcb31e23e42242244,0xd5f40e5b80c9f0cb,0xb24931dfd9f47b7b,0x5e24488e9f7b7b42,0xf11883e422440e7b,0x6e622e522e82f4bc,0x3ebb3e0110e01022,0x2e82e01e3003e300,0x78f0e86ecb000ecb,0xc8f0e7c774ecb1e8,0xdf42e4b1eeb46e7c,0x4b0eeb0e46644041,0x5e7c224b4b0eeb0e,0xe7cf9f60e4662e4,0xe7e0df4e7cd3f4b,0x84b4b2e7e0df2b2b,0xe4662e44e7c440e6,0x8864f4b0e7c0af60,0xaf442b88cbcb0cb0,0xba81e14fa31df4b1,0x662e45e7c22887b0,0xfa6fa6f880e7b0e4,0xb7b17b13a6fccf2a,0xe4b1ebd7e4f01df7,0xe0b4b4b1ebd6e42,0x7e3000e30030b1d1,0x3e266ae07e30ebb0,0xe26e43e2664e26e4,0x1dfa0e24222b22b2,0xb4e7b2e7c3e7b014,0xb1e7b5ea3e7335e9,0x6cf64472e43e75e9,0xa1e46e3c43cd7f66,0xcbbbb4b4b0ba0b0b,0xc3c4a3f3af3e44e3,0xe474d91df1e46643,0x40b4b4b0b70b0b70,0x5fd7f1e4644b9f5e,0x44f4f3f4af4e7f4e,0xa662e5b1b4b445af,0xff7f34f2e4d6ff5f,0xe26420e43cfd11d,0xfed0dfd11df3cf4a,0x80e2992296aaed0d,0x40e2886af2b9949a,0x62e40e3cf929924e,0xe261e420e4881e4,0xde0df22b414aa224,0xe261e5b27c7c10e,0x2b2b25b5b3e7b1f7,0x22e7bbbb4b4b90e7,0xbf17f0e207f1e71e,0xecb3e8cb8860f8b,0xf881ecb88005ecb8,0x4414ecb1e80ecb50,0xdf13f9bc2dbdb466,0xec1df221df641121,0xe78e3b2e9b3e702b,0x33f0b8e47660e9c1,0xdf43c3bdcf5e3b1e,0xdf0e3b440b1e44b1,0x23f1e3b447af4fc1,0xf14f2b0e3b443b3b,0x2b3a6f14f2d1df2a,0xa884114f01df1b1b,0xc2b643f1eed0df49,0xc48864e73e61e79b,0xdfe11df4ecf4f7fd,0xba14f14f6af9cbf1,0xe41e5d0df1e48443,0xb1e4002fe3b1ebd7,0xe7cc8f7c7c5e40e3,0xb4b0b0ebd1ea0e44,0xf43c1ebd0e4bbbb4,0x63c63f55b5ba7fa7,0x6fcf4e5fcf1e7c46,0xe4dcdc772e4bfcf,0xb1edc29f4b660e9c,0x1e3c1e41e3cdc2e4,0xefcf7e53ec3f1edc,0x1c1c4e3c3edc7e57,0x7fa7f5acf1e53edc,0x4dc466e7fa7fc4fa,0xdc2e5444b4b0c4fd,0xfcd1df67e58af5dc,0x4b0c0cdcb0f60e1d,0x9f0c39f0c4bdd1df,0x4b0c1e4b6e2f6dc5,0xcf7ce3f0c4bed1df,0x66eeb47c7c5d1df9,0xb40e0b08f9e0b3e,0xb42e0b425f4e5f0e,0xe0b0eebae0b7af0,0xfce0b8af2e0b2eeb,0x22bce0b1e51e0b41,0xf0e2aa011df011df,0x7c1e260321df321d,0xe41e64422f5f27c,0x1f421e5b2e46625b,0xf9af2e5b4b4b0c4a,0x22e0af222ba6f105,0x27e9b422f5f27c7c,0x6222e4b1e2660e42,0x400f42454f462e46,0x4b2e26e5444b4b0c,0x8f4b62606f29e50e,0xb16f4b0c19f0c4b1,0x421df204b3d0f0c4,0xe33e2111df2421df,0x1dff9f24e016f02b,0xe20e71e21e74e21d,0xf200cb0e304430b4,0x7f5e231f2227f057,0xecbf6f7ecb0e0228,0x3ecb0e08e3cb00,0xcf1cf0df1df8ecb,0x90f2e06c98f6ca00,0x69f0b06fa090f0,0x64b0e9b3e618f65b,0x16f09af1e60079f6,0xb7f591df01e21e0,0xbbcbc731df3e085f,0xfcafbafaafac96f1,0xacc1faca35fa9c1d,0xacac0ef1df0e00e,0xc34f1df3ee1df330,0xcb3f1eac0cbcbbba,0xe30e0a00acacf2fa,0x3ac00ebf067f0cb0,0xe025d22daf20a5f,0x7f025e02e76e34e2,0x803fe34e0ae86e07,0xeac04feaee33e08e,0xfe1df000ebb000f,0xe0cbcb88f01fea0,0x5e0a3ecb02ecb5e3,0xfe003fe300fe01e3,0x1e1d339e9b3e5b06,0xa0b1d10e0b3a0bac,0xecf1b3d1df1af6b3,0xbc3e7b0e50e7b0e5,0xfabf441e1b110e1b,0x3e370f0d68fb5f07,0xf1df75f75f15f75f,0x4b0d0d000d3fbf36,0xf1f0d51f0d0d004b,0x37c9f078f395fcbf,0xf00bb0dbf00770ee,0xd1dfd5f9b6e08f1d,0xe0b2e71e9b2cf9b7,0xb0e1dcd1df5e72,0x62e6b6608f60e5b0,0x9fe31df2205e0b4e,0xe1df0b8d1df0b6be,0xb0b6b6b3e7b0b0b0,0xdf0b0b09e0b440b6,0xb8af0b9d1df0b4d1,0xb220e0b1d1d6b5e0,0xb52f2e0b0e6b0b6,0xe2b0e0b08fe2b0b,0x2fe0b62f04fe0b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 282 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w81,w22,w1,w0,w2,w5,w3,w4,w6],[w81,w8,w1,w0,w2,w5,w3,w6],[w81,w54,w1,w0,w2,w5,w3,w4],[w81,w54,w1,w0,w2,w3,w4],[w81,w73,w1,w0,w2,w5,w3,w4],[w81,w1,w0,w5,w3,w14,w4,w6],[0xfff0fff0,w8,w1,w0,w2,w14,w6],[0xfff0fff0,w1,w0,w5,w3,w14,w4,w6],[0x3000300000000,w1,w0,w2,w5,w3,w4,w6],[0xa800a800a800a8,w1,w0,w2,w5,w3,w4,w6],[w224,w10,w0,w2,w3,w4,w6],[w71,w8,w1,w0,w2,w74,w6],[w43,w8,w134,w1,w0,w2,w6],[w43,w8,w1,w0,w2,w66,w6],[w43,w8,w1,w0,w2,w74,w6],[w43,w8,w1,w0,w2,w6,w53],[w43,w8,w1,w0,w2,w6,w180],[w43,w8,w1,w36,w2,w6],[w222,w1,w0,w2,w5,w3,w4,w6],[w22,w8,w1,w0,w2,w5,w4,w6],[w22,w8,w1,w0,w2,w5,w6],[w22,w8,w1,w0,w2,w6],[w22,w57,w1,w0,w2,w5,w4,w6],[w22,w54,w1,w0,w2,w3,w4,w6],[w22,w1,w0,w2,w12,w5,w3,w4,w6],[w22,w1,w0,w2,w12,w3,w4,w6],[w22,w1,w0,w2,w5,w68,w4,w6],[w22,w1,w0,w5,w14,w4,w6],[w22,w1,w2,w5,w3,w4,w6,w33],[w8,0xff00ff00cc00cc,w1,w0,w2,w6],[w8,w54,w1,w0,w2,w5,w3,w6],[w8,w54,w1,w0,w2,w3,w6],[w8,w184,w1,w0,w2,w66,w3,w6],[w8,w184,w1,w0,w2,w3,w6],[w8,w11,w1,w0,w2,w3,w74,w6],[w8,0xc0f0c0c0c0f0c0c,w1,w0,w2,w3,w6],[w8,0xf000f0f00000000,w1,w0,w2,w3,w6],[w8,w134,w1,w0,w36,w2,w3,w6],[w8,w134,w1,w0,w66,w3,w6],[w8,0xf0f0f0f000f0000,w1,w0,w2,w3,w6],[w8,w220,w1,w0,w2,w3,w6],[w8,0xfff0f0f00ff0000,w1,w0,w2,w3,w6],[w8,w185,w1,w0,w2,w3,w6],[w8,w15,w1,w0,w2,w66,w3,w6],[w8,w15,w1,w0,w2,w3,w74,w6],[w8,0x3033303030333030,w1,w0,w2,w3,w6],[w8,0x3300333300000000,w1,w0,w2,w3,w6],[w8,w106,w1,w0,w2,w14,w6],[w8,w73,w1,w0,w2,w66,w3,w6],[w8,w73,w1,w0,w2,w182,w6],[w8,w73,w1,w0,w2,w14,w6],[w8,w73,w1,w36,w2,w3,w6],[w8,0x3333333300330000,w1,w0,w2,w3,w6],[w8,0x3333333330303030,w1,w0,w2,w3,w6],[w8,0x33ff333300ff0000,w1,w0,w2,w3,w6],[w8,w258,w1,w0,w2,w3,w6],[w8,0xa0aaa0a0a0aaa0a0,w1,w0,w2,w3,w6],[w8,w183,w1,w0,w2,w3,w6],[w8,w10,w0,w2,w3,w6],[w8,w1,w0,0xccffcccc00000000,w2,w3,w6],[w8,w1,w0,w36,w2,w49,w3,w6],[w8,w1,w0,w36,w2,w14,w6],[w8,w1,w0,0xcfcfcfcfcccccccc,w2,w3,w6],[w8,w1,w0,w2,w135,w6],[w8,w1,w0,w2,0xf0fff0f000000000,w3,w6],[w8,w1,w0,w2,w66,w49,w3,w6],[w8,w1,w0,w2,w156,w3,w6],[w8,w1,w0,w2,w25,w5,w3,w6],[w8,w1,w0,w2,w25,w3,w6],[w8,w1,w0,w2,w12,w5,w3,w6],[w8,w1,w0,w2,w12,w3,w6],[w8,w1,w0,w2,w5,w49,w3,w6],[w8,w1,w0,w2,w5,w3,w74,w6],[w8,w1,w0,w2,w5,w3,w6,w53],[w8,w1,w0,w2,w5,w3,w6,w58],[w8,w1,w0,w2,w49,w3,w6],[w8,w1,w0,w2,w74,w14,w6],[w8,w1,w0,w2,w182,w6],[w8,w1,w0,w2,w219,w14,w6],[w8,w1,w0,w2,w14,w6,w53],[w8,w1,w0,w2,w14,w6,w33],[w8,w1,w0,w66,w14,w6],[w8,w1,w0,w5,w14,w6],[w8,w1,w36,w2,w5,w3,w6],[w8,w1,w2,w5,w3,w6,w33],[w57,w10,w0,w2,w3,w4],[w57,w1,w181,w2,w5,w3,w4,w6],[w57,w1,w2,w5,w3,w4,w33],[w86,w1,w0,w2,w5,w3,w4,w6],[w86,w1,w0,w2,w5,w4,w6],[w117,w1,w0,w2,w5,w3,w4,w6],[w31,w1,w0,w2,w12,w5,w3,w4,w6],[w31,w1,w0,w2,w12,w5,w3,w6],[w31,w1,w0,w2,w5,w3,w6],[w54,w1,w0,w2,w12,w5,w3,w4],[w54,w1,w0,w2,w3,w68,w4,w6],[w54,w1,w0,w156,w5,w3,w4,w6],[w54,w1,w0,w5,w3,w14,w4,w6],[w257,w1,w0,w2,w5,w3,w4,w6],[w257,w1,w0,w2,w3,w4,w6],[w21,w10,w0,w2,w3,w4,w6],[w11,w1,w0,w5,w3,w68,w4,w6],[w11,w1,w0,w5,w3,w4,w6,w58],[w89,w10,w2,w3,w4,w6],[0xc0f0c0f0c0c0c0c,w1,w0,w2,w3,w4,w6],[0xf030f0300000000,w1,w0,w2,w135,w3,w4,w6],[0xf030f030f000f00,w1,w0,w2,w3,w4,w6],[w220,w1,w0,w5,w3,w4,w6],[w225,w10,w0,w2,w3,w4,w6],[w15,w1,w2,w5,w3,w68,w4,w6],[w15,w1,w2,w5,w3,w4,w6,w58],[0x3033303330303030,w1,w0,w2,w3,w4,w6],[0x3303330333003300,w1,w0,w2,w3,w4,w6],[w106,w1,w2,w5,w3,w68,w4,w6],[w106,w1,w5,w3,w14,w4,w6],[w73,w1,w0,w2,w12,w5,w3,w4],[w73,w1,w0,w2,w182,w14,w4,w6],[w73,w1,w0,w2,w14,w4,w155],[w85,w1,w2,w5,w3,w4,w6,w58],[w125,w1,w0,w2,w5,w3,w4,w6],[w261,w1,w0,w2,w5,w3,w4,w6],[w10,w0,w2,w259,w3,w4,w6],[w10,w0,w2,w5,w3,w4,w6],[w10,w0,w2,w3,0xffaaffaaff88ff88,w4,w6],[w10,w0,w2,w3,w14,w4,w6],[w10,w2,w5,w3,w4,w6],[w38,w0,w2,w5,w3,w4,w6],[w1,0xccc0ccc0fff0fff0,w0,w2,w3,w4,w6],[w1,w0,0xccccccccfffcfffc,w2,w3,w14,w4,w6],[w1,w0,0xcccfcccfcccccccc,w2,w3,w4,w6],[w1,w0,w36,w2,w3,w6,w53],[w1,w0,0xccffccffccfcccfc,w2,w3,w4,w6],[w1,w0,w2,0xf0f3f0f3f0f0f0f0,w3,w4,w6],[w1,w0,w2,w135,w3,w4,w6,0xfffffffff0fcf0fc],[w1,w0,w2,w66,w3,w6,w53],[w1,w0,w2,0xf0fff0fff0fcf0fc,w3,w4,w6],[w1,w0,w2,0xf3f3f3f3f3f0f3f0,w3,w4,w6],[w1,w0,w2,w105,w5,w3,w4,w6],[w1,w0,w2,w105,w3,w4,w6],[w1,w0,w2,w12,w5,w3,w51,w4,w6],[w1,w0,w2,w12,w5,w3,w4,w33],[w1,w0,w2,w12,w5,w3,w4,w58],[w1,w0,w2,w12,w5,w3,w137,w6],[w1,w0,w2,w12,w3,w68,w4,w6],[w1,w0,w2,w12,w3,w4,w33],[w1,w0,w2,w12,w3,w4,w58],[w1,w0,w2,w69,w5,w3,w4,w6],[w1,w0,w2,w69,w3,w4,w6],[w1,w0,w2,w5,w221,w3,w4,w6],[w1,w0,w2,w5,w3,w260,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 282) (nx := stop_x_7) (decHints stop_P 4641 [0xe9b6b2b6b6b0ef0f,0x83e02770e0b20e70,0x1e03300e30e06cf8,0x8e0b0df3ce00e6b,0xe04e3001e30e030,0xebf6600f025e01e7,0xc23e7422a1f2a1e6,0xe4bbe242260f27c7,0x2fe5ee1df47f5522,0x71e531f0e5b10f20,0x22e46620e4b1e20e,0xb5e2444b4b0c4fd4,0xc4b50f4b25e50e4,0x40e761e7ba5e600f,0xcf0df7c7c77e50e7,0xb532e4b3e75e7c2e,0xe51ef0f132df2b2,0x8e0b0e51ef0f6b51,0x2e0b0e7443e5d0df,0x34e0b24e70b0b0e7,0x1fe05e35e2b8e044,0xe2bce0ce302fe2b1,0xef0f6b1ef0f50e74,0xe0b5e2b5e0b1e1b1,0x2e0b3e70b0b2b2b1,0x1f22e5b2e0b1e53,0xb7e9b6e5b4e1b3e7,0xfecd001e65e1b3ea,0x2df0e3b8eebf4f2d,0xeebde3b1e40e3b23,0x5e3bebeb2e3b1e41,0xe3b01feebc2febeb,0xb1e201df1e3bb0fd,0x16fe04e3aa5e04e3,0xdf0ffe0ee302fea,0xdf13fe00eab002e,0x1eab3e05eab4e2e,0xe00e74f0079f10fe,0xe87e008fe9cb0df6,0xe74fae0f2f084e01,0xe00e30085f0afe06,0x82e051f2e01e316f,0x601df00fe003fe3,0xf03fe00e3008bf6e,0xed80dfbe07e3d80d,0xdf03fe003fe302f,0xdf1e318fe02e3d9,0x1df7e19e0ee3ded9,0x85e019e903af00c2,0x3f1f03e3f0df801e,0x6b0e53e5b1e01e30,0xb1b5c5c2e1b1e73e,0x9b80f5e9b9e5b2c1,0xc1b1b001e67e1b1e,0xb6e11b69f1b1b5c5,0x7b7be0f1b1b5c2e1,0xe1b22f23edb631df,0xe11edb0e19ee0f64,0xb3ebc4edb110b0b0,0xc001b6c0b0b6c0e1,0x12ee0f005c04d00b,0x18855f2e82e001fe,0x71f61f02d3f23e0,0x3e102fee0f1e11e,0x2f1e01e10e0111e,0xe0f8e912f21e0c0f,0x5ee0f1e104fe99e1,0x1e1b551b1b1e05e1,0xe3f663d0df1e6211,0xe1b9b9b13f2e9b66,0x4f5e9b6e3d0df112,0xc0e71e61e1b1e9b6,0x3f2b2b6e6c8e2446,0x6c24e6c90e213e2f,0xc12f6c1e20e6c26c,0xf1db220e71e6b6c6,0x661bbc11b0b23f41,0x6b722df446c02f22,0xa6c6c556e6c3e7be,0xd6c6c6b2b76f2b6c,0xe6c3e6bdb6c6b6ca,0x96c6c0e26b6c7711,0xc6cbcbc0e6c0e6b9,0x6e16c6cc0f3e6c96,0x86f14f22a3f27c7c,0xb1e13e9bc11df6e2,0x7e1b661b1b1e61e1,0x90df4e7b55e1b4e1,0xe0b9e7bdb1102fe1,0xe0b20b0b23f8e7b0,0xf5e0b7e1822df44a,0xdf0df2e0b40e0b80,0xe0b110b0b03f0b2e,0xe0b41f112e0b2b11,0xe102e0bdbdb0bdb0,0xdf09fe93e0b64f60,0x13e9089f003e1ad0,0xf2e05e15ead0df1e,0x4b24f220244f2035,0xe23e30e059f8824b,0xb90df6b210e2f9f0,0x1e272f1e2005e27e,0x20aa2212f22abab,0x2e70cea06febb00f,0xeab03fea3eab9aa0,0xb2e05e84f0ea0e09,0xaf221e83e29e02b2,0x2f6e20020088be0e,0x11df00e6fe6f4e09,0x6f1e06e80e2b1e08,0x11df0fe1df00e6fe,0x28cf2880e0611df6,0x2b2b7ee6f1e8242f,0x1e8bbbb1e0bbbb,0xf00711df2e2be92f,0x92f00bb0088f21d,0xfacf304fe0811df0,0xe00ea1e01ea0e837,0x80a07e37f04ea3,0xe32cce810fe3be0a,0xf11fe8be392e310,0xaa007ea0bfe02e2,0xfe00ea2e000feace,0x4ebbbe300ff1df05,0xbbbb31e01e3bb300,0x34e01e3005ebb7e0,0xbb6e0928fe0abab3,0xe00e901df2e000fe,0xfe0bbbb007ebb24f,0xb01df2e000febb02,0xab4e170df22fe00e,0xf7e09001eab3e05e,0xe000feab00fe170d,0x2ebbff1df0ebb04f,0xfe0bbbb007ebbbe0,0xa01df2e000febb07,0x2df02fe802fe00e,0x894e842f0e807e80,0x9bf04fe81e3a812e,0xbb33bb911df00fe8,0xdf880e2b4e80e3bb,0x1e820e802e8502,0x3f88003e842f21e8,0x1df101df8e800bb7,0xb101df101df9e810,0xbe3a33a0e73f2e8b,0x33ea001e837f8088,0xe337fae81e31ea3e,0xe810fe06ea33aa5,0x96e02e73f00c6f0,0xe73f2e01e85e012e,0xe0b2f008e73fae00,0xa0e30e06ea09fe39,0xe303fea12e393e3a,0xe3be11bfe88ea01f,0x6e16e2bd1f2bee89,0xafde033d02df37e0,0xbbbb01e35e02ebbf,0xde35ebbeaf334e0,0x3e3bbbb00100333e,0xe3aa0e30e01afebb,0x38ea04fe3bea5e11,0x4f2e04ec80df13fe,0x4e37cf2e392e33e8,0xe01102fe3bec80df,0x99e3faffaf0bfe35,0x307febb902ebb1e3,0xe06ebb18fe3105fe,0x12e393e3bbbb0e30,0xe38e703fe308febb,0x84f2e04eb80df0cf,0xdf5e37e2d92e33e,0xb6e7ee33e84fbeb8,0xbbce3d02df3e38eb,0x3e3bbbb0e303e37e,0x307febb10e312e39,0xf9e80ffe38e701fe,0xe392e310e300e85c,0xf00fe39bf4e38e8d,0xe6f0ffe05e3911d,0x2e09ae010e0a9f0e,0xe92f0e05e92f5e01,0xbb04fe0711df2e06,0xebb9cf6ebb3eaee,0xbfea00eabcfa001,0xeae21df1ea0337f0,0xcebbe1caea990df4,0xb0c4fb9f01eeb3e1,0xfeb01c1eebb0f1ee,0x3e00eeb99fceeb63,0xfe809fe31ae31eeb,0x36eade300e8ccf1e,0xf20f8e82e30dcb4e,0xe05e3f1f1e30e020,0xe33e0df0e374f331,0x7fe81efe310ecb8,0xe14e31e20f5af20f,0x33e20fb5f20f2e34,0x116e35e9b21df0e,0xfea80df01eab11fe,0xb9e07eab4e0aa003,0xa90df07fe09001ea,0xdf3e00e13af100e,0xf1e11e0d21df00cb,0x7fe001fe1dea90d,0x2af4e00afeade08c,0xe01ea4e00ea0e010,0xc5f2be012e0904f,0x21e0282219f0222e,0xe0a5f0033e20e00e,0x3e0df3e0df0e0332,0x73f73f221e020f00,0xdf302200ffe35e0,0xe84f0ea09fe3ee9a,0xdf2c5e37e2d93e37,0xd0d652df0d2c522,0xe2c0242df22c01e2,0xb6f0d142df2cf6f0,0x9f815f8e8f58ff8f,0xe0de1f0d804f84,0xe075f75f2e02e2c,0xe00d31af3c5f1e31,0xd25f00caf14ef6f0,0x68f0d71f0d61f1e0,0x2c622df2e2c24f00,0xc2c1ec5f001e0d2c,0xe2cf6f2c2c242df2,0xb0ec5f01e8342df2,0xd0e896f62f884cfc,0x800d91df0d32f0e0,0x3c5f001e307fe0d8,0xd7ef6f3ec5f33dcf,0xf1e0acb1e0acb0d0,0xf442df4b1df06be7,0x9f0caf2c70f0a42d,0xbc9fd5f3d3d68f0e,0x2ea8f303ce7b0df6,0xe6b04af00e6b3e0,0x226b317f3a8f1e3,0xb02f1e6b221e6b0e,0xbaa20d7f026bc0f6,0xb90ebbf42df01feb,0x5e6b0efebb0ea1eb,0x8f15eabe6ba8fa8f,0x242df24e2cceadea,0xf22cb42df4b4b22c,0x809f82229f220f83,0xe3002205e256f282,0xf0bf2201e2baf222,0xe202e9f2d3f220b,0x5e020078f14d2201,0x2f35e0342df142df,0xdf852f839f54f0a,0x30e0308800d6f0bf,0xbf0df2e06e31e02e,0xa023e0a0caf1e01e,0xf308b0dfbe0aac9f,0xdfb42df1e033752d,0x300be8b0df9e0052,0x72e04e31e04e30e0,0x7f2e0bb0d5f1e01e,0xfe0bb023e0bb00,0xefb0dfc42df1e02c,0xe2fb0df0800c7f08,0x7ab0e03e384f1e35,0xb221e0d7f021e01e,0xe2c00d0f02e2daba,0xf000bf2c2c242dfb,0x2201e82c2c0052d,0xe842f28895f591df,0x91df0bfb1f0e0bf0,0x74f3001e28800e,0x3b5f320f005e374f,0x3e0df4e0bf3e20f3,0xfe31e0a21e0acb2e,0xdf882e0b7f2e010,0xe90bfe007fe36e99,0x19edc0df801e106f,0xf09fe043f0e900be,0xfe30afe2bde9a21d,0x6e3060df10fe005,0xe060df04fe0152df,0xfe30bfe007fe308f,0x99f08ecc0df2e014,0x5f0100cc0df082e0,0xaaf03fe0de32e0e,0xe00e8c7e90e094e,0x801e80e9152df0e9,0xfa5f01e92f2e834f,0x5e03e95e3b2f03b5,0xb5fbaf31885af3e8,0xdf0e16e3dcf1af3,0x11d1f4e18c11dee9,0xe372f3317f9e1e5f,0xc652df8e2c112e81,0x2c2c0752df0012c2,0x2fe9bf845f8865f3,0x4e2c00332c0300,0x33511df511df1e1,0xe15af120f001e30e,0xe7f19155f2e11e01,0xdf11fe0bb44f00bb,0xe14e063f000fe690,0xf0e00e1ee0e5f000,0xb02fe08c08c4e04a,0xc1e53b752e73bebe,0xaf51eeb1c0e3b1c1,0x3f33f3b1eeb5f7f6,0xf5ceebf5feb9c9c3,0xe5b1eeb0e3b33f33,0x1b0e790e64edb112,0xe10edb3e9b4e5b2e,0x1e9b2e5b5e70e1b8,0x2e0c852df0e9b80f,0xa0df1e50e10c0e0b,0x7e54e14e5f5f5def,0x5661d1d0b164f1e1,0x14e2441b1e57e12e,0x71e1b3e2dabab0e2,0xf3e75c0e1b2c2c2e,0xb1b2422fc1df2527,0x1b1e73e1b2e78e21,0xdf1b3e71e1b0e73e,0x41b1e5d0f0e1b1d1,0xb770edb1b0e53e24,0x1f1b1b05f1b771b1,0x88f667bf1e71b1bc,0xafec1df5daf0e544,0xb4b1b449c1df2447,0x52e7b2e470e53e44,0xbc21b1b4e57b7b4e,0xfe520df9e51b1b0e,0xe0c0e3d44b5c3f2d,0xa0c0c3d3dbb3d3d2,0xf28f66bb0e3d9b9d,0xf4e9bbe5b70f542d,0xb0e616f2e60e0c38,0xb1b63b2e9b18f2e9,0xaf0e66c6ca6690f1,0xd42df06fe2ca0e69,0xdd1df6608f7b4e2c,0xf38fcd1df1e38f5b,0xd1df65b5bc8f0e1d,0x5b5b1b1b90f5b5b4,0x7b7b5b40f5b5b8af,0x2e7b2edb7b38f38f,0xdf60c0cd8f0c06f6,0xe38f1e1b1e90fed1,0xf90f1e1b90f90f2,0xc0c0e5b1e0c5b5b9,0x2252df22550e5b60,0xe5227e9b5e5b2e5,0xf2b2b222e4b1e266,0xe73eab994e2122d,0x46c6c57f3e6c3eab,0x5b250e6a7e6c3e9b,0x2df61e4b2e24e52e,0xb5e2557e9b5e5b25,0xf2b2b22e70e5b2e4,0xab1b1b0e22e5222d,0xb1d1d21eab0e71e,0x2553e21ede0df6b2,0xf0e20e50e20eab3e,0x4022df4425572fd9,0x25111e4b1e24e70e,0x27e9b42298f27c7c,0x557ea221e51e4b3e,0xea1b1b0ebc6ea1e7,0xbea5e57eabeab0af,0xe473e43c0e471e4,0x1fe45c0e43b0e43b,0xe6d1e43f1df40cf1,0xf8d6dde4b8f8d8d2,0xf7f2e4c4fb8f8d87,0x5e27c7c1e40f1df4,0xf2282f211e211e21,0x2bcd2422cbf20e82,0x45b1ed9f8e282f2e,0x50df0e2445e24424,0x2e4223e0af350df3,0xc221e4cd1e46f1df,0x1e2231df3e20e424,0xed9f1cfd9fd9fdaf,0xeeb53eeb44331df1,0x51e6d0df1eeb1e49,0xe7b3e6d0df9eebde,0x77e7b112df0e7b40,0xeab2b0e7b1ee7b0e,0x9b779b5e7b1e01f1,0xbe7b1e9b06fe7b0e,0x72e22b012df2b2b2,0x2dbdb22db27edb2e,0x8ea03edb224edbae,0xb09fea02fedb2eab,0x5edb43fdedb04fea,0xeab1e1bf2e350df4,0x350df5e5abab8e53,0xe21e57eab0e404fe,0xab3e5ef1df51e4b1,0xdf3c1e41eeb1e57e,0xe3c5eeb40e3c332,0x1df0e3c3b3c0ec3f,0xdf1eeb1e44e3c13,0xfeeb102df6444e7a,0x9eeb1e41e7a0df01,0x117a0df7a0df1e3c,0xb1e82f1e2bdb5e7c,0xdf61e82f6682f0e9,0x66e182f82f466302,0x21e61e4b14b4b11e,0xfc01df660e45e7c2,0xdf1e4663e0afc01d,0xe40af77cd1e4402,0x141d4f4b3e6350df,0x2df4b4b88f427f44,0xedb44431df1e4b90,0x6e708fedb3e74770,0xdb7e79edb3e79edb,0xeaee7b6e57ea04fe,0xbbe9de500fe7b09f,0xe17e2b0e9b2e17e2,0xdf211e63e4b1e1b6,0x7b8e2b1e63e1bc11,0xb2e10e1b0afe2bde,0x1b220b0bc02df1e1,0xe0b7e2b1e1bd1f7e,0x252df7c7c550e5b1,0x9b9e5b52e6550e7c,0xb660e7b0e56b6b9e,0x6b2e4b1e6bed1df4,0xea0e11e2f0df12ea,0xa2e7aa5e7aa8e7b0,0x80dfa5e3b3e7b0e,0x80df3e18e7b4e52e,0x8fe7b03fe100fe0,0x5e4c01df1e73e266,0x2ab3e2cd1e4e02df,0x7b7bf41e2d3e20e4,0x449d4c3f44f02df4,0x43ffe320df42fecd,0xebdb02df2e470ffe,0x4a11dfa11df8d8d2,0x43b0e43b0e4701fe,0xe97f8dbd7e45c0e,0x3e97f6af2e97fb9f,0xe50e4102df61e2bf,0x4412df312df50cf0,0xe51e5c1eeb443c64,0x2e5c8eeb1e41eeb5,0x5c5eeb5e54eeb7e5,0xe5532df5432df55e,0x3e3b7e43e5c9eeb5,0x3b03fe404feebde4,0x42e3b1e41eeb12fe,0x5e3b42e3ba22df3b,0xeeb1e5832df50eeb,0xf01fe3b771e3b06f,0x505fe3b1e51e3b99,0xdf4512df53f1df1e,0x51e5c4c2f4eb42d1,0xb8e5832df5ebeb3e,0x51e5ceb03f732dfe,0x563f2e5c1e5632df,0x60e3bf2e5c5f5f2e,0x4f1df41e3bf202df,0x42443d1df21e3bf4,0xe53e44b4b0c4d2f,0x775e50e4b2e22e47,0x23b2777e52042df2,0xc0c1e8d0c0c773b,0x25e5e32df5d32df5,0xe5c7f0c4bf32df4b,0xae2b8ef0f0dfe2b5,0xb08fe72e7b0e2b5c,0x2b7e77cf031dfce2,0x1e2b3e52b2b5e77e,0xe3b0e2b6ef0f1e3b,0xc6e3b1e533b8e2b5,0xceab1e01f220dfe3,0x2e8b8e7b9eab1e7a,0xdf5e3be90e8b6edb,0xe30e788dbf803002,0x52df09fe3752dfc,0x77e319e3601df7e3,0xe01f41e74e7b06fe,0x1f0e710afe75e91,0xbe75c5c37e95e70e,0xfe70afe3cee72edb,0xfe77edb7e7eedb09,0x2932df422db2db01,0xa0e2bedbabde22b2,0x9d25edb3e2d01e3b,0xe0bb502dfbb33b3b,0xe4f0df00fe1df5,0xe4f0df1e0052dfde,0x8c13fe0152dfee00,0xb1e74edb1e702fe0,0xe908fedb0bfe76ed,0x1e989f9ee75c5c07,0x7212df71e41e73e5,0xea0ffe71e7b2ea2e,0xb9b04fe7ee7b8e50,0x6712df46678f1df9,0xb1ef0f0e61e765b6,0x3e9b66852df661ed,0xe72e64b4b2e72e1b,0xbdb3e72e6cbcb1b1,0x640e74d0df4d0df5,0x5b5bcbcb1b3e72cf,0xb10dfe75b5be22df,0x8e75e4d0df3e71e7,0xbdb04fe71b1b0ebc,0x1660b452df952df0,0x2df776b6b6ca1bbc,0xdf58ea7f70f3da64,0xe6b7e50e6b1e5432,0xf1df0e52e6b2e4b2,0x206f4b660e7b0e5e,0xb0e5b554e4b1e6b2,0x22812df27c7c26b6,0x63e2d32df2a32df4,0x4ef1df3e2b11df3e,0xa3e4b1e2ebf1e60e,0x531df4e9bbe5b3e2,0x5e9b3d2e6001df66,0xc68a0df2e9b352df,0xc6ca662c3d6acbcb,0xe6742df661e3d66,0x2b9d1df2b6bbf3da,0xb0e621f6466d22df,0xe6c72e6c00fe9bd,0xe3cbe6c96c6cbcbc,0x6b01fe5532df504f,0xc4e8b3e6b01fe57e,0x21e57e6b58b8b1c1,0xc4e2f421e5b2e466,0x2df5b32df444b4b0,0x11df1e4b2e2ce5e3,0xf4b626642df2de5b,0x577f59af0c4b742d,0xc4b842df4b2ee1df,0xf5602df6b9e5d7f0,0x48d1df4612df9f1d,0x3f6b45d1df4912df,0xe6b8e570e5f22dfb,0xe51b552df1b51e70,0xe5c942df1b1e6b1,0x1e6b1e52c2cbd1df,0x50e6b1e51bbcbc1b,0xe55ea05fe6b0efea,0xea5c5c9ea5e52ea5,0xdf27c7c206fea991,0x425b322df5b22b12,0x1e73e7b3e9bdb5e2,0xb156e71e4b213f22,0x9b5e75c0e4b2c4b4,0x749b9bc12dffbf9b,0x61ef0f2e61e76466,0xe70e9b4ef0f1e52b,0x710e1b3ef0f1e1b0,0x1e50e1b8e71e1b7]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w0,w2,w5,w3,0xff03ff0300000000,w4,w6],[w1,w0,w2,w5,w3,w226,w4,w6],[w1,w0,w2,w5,w3,w227,w4,w6],[w1,w0,w2,w5,w3,w51,w4,w6],[w1,w0,w2,w5,w3,w136,w6],[w1,w0,w2,w221,w3,w4,w6],[w1,w0,w2,w3,0xff33ff33f030f030,w4,w6],[w1,w0,w2,w3,w223,w4,w6],[w1,w0,w2,w3,0xfff3fff3f0f0f0f0,w4,w6],[w1,w0,w2,w3,0xfffcfffccccccccc,w4,w6],[w1,w0,w156,w5,w3,w4,w6],[w1,w0,w12,w5,w3,w14,w4,w6],[w1,w0,w5,w3,w219,w14,w4,w6],[w1,w0,w5,w3,w14,w4,w6,w58],[w1,w0,w5,w14,w4,w6,w155],[w1,w181,w2,w5,w3,w4,w6],[w1,w2,w12,w5,w3,w4,w33],[w1,w2,w5,w3,w68,w4,w6,w33],[w1,w5,w3,w14,w4,w6,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 282) (nx := stop_x_7) (decHints stop_P 644 [0x1e9b1eab46e29e5b,0xab0e77eab2d2d2e2,0xb665b5b0e61d293e,0x2df20e1b4b4b7e23,0x1b2a22d12df2db70,0x3e7b0b0bae21b1b2,0xb3eab3edb1e1b1e2,0xb0ba1e1b0eab3e1,0xab1e1b66f9f1b3e2,0x5f0df6e9bbe5b60e,0x3e6b66a52df62e6b,0x74e6b9960e6b2e9b,0x5b3b3b1e61d1d93e,0xc2c00e5c664e6b1e,0xdfdb802df6b1e4b2,0xb6baecfae12dfbf1,0x32df41b1bc22df1,0xb4e6b0edb0e6bed,0xb2edb4e7b0bb52df,0x1b3e73e6b1e1b1e6,0xb66000e5b0b0ba1e,0xe6b2c2c05c5c0e1,0x44902df66f02df22,0x12dfa12df51cf0e5,0x1b1b2447d1df244f,0x6e7b2e475e51e2c4,0x1b776e51e1b774e5,0xf1b1b5e55e2c771e,0x1e75e52c1b1be42d,0x742e7422df71e01f,0x2fe72e5b4b4b1b1e,0x5e75e01f3e77b7b0,0xfe75c5c1e7991e75,0x22df2e3bdb22db0a,0x10fe2d5e3b42e3b9,0x6b0cfe2b1cfe3ba2,0xb06fe6b1e5d52df5,0xafe3baaf3b0ffe2,0xb0ebb0dfe70afe3c,0xf6b6b0afe3c1dfe3,0x6bde3b5e6b1e5f0d,0xdf1e71efe3b1e70e,0x11de757e706fe970,0x7252df61e4b05fe7,0xedd6ecd0df6b02fe,0x56bc02df0e6b3e51,0x452df0e76b5c52df,0x52df0b2b3e6b0e1b,0xb221b1b18f0e26f3,0x5525523e6b23f6b6,0x8e2b5517fabf0e6b,0x2b2b0e0b2e6b3e0b,0x1b4e6b776b6b0b0b,0xb0e1b31e0b2e50e,0x2df22b2b7e1b34e,0x2df2c32df2b22dfa,0x73e2270df22b2204,0xe20e520e73e24c1e,0xd1b21e2d1e0b30b4,0x1e0b1b21b1b222e2,0x8fe960df1e15526f,0x5ce7b2e5ae7b4110,0x9fe1b3e5552df2e,0x2e01f0afea50df11,0xb1edb2e01fdbdb7b,0x3f2e15e01fbe16e7,0x1a0e65b5b1e4b11e,0xdf506fea7f67767e,0xc52df56b6b8e5632,0xf6b52df952df6de5,0xd8f3d16f3e3d6b80,0x2e4b641f66b567f5,0xf7c5e54af2e3d2e5,0x6732df62e82fdf1d,0xb5e60e0b2e7c4e16,0xe0ba52dfae0bdbd,0xe0b40e65f0df0e64,0x832df506fe270df2,0xe0b2e10e0b1e12e5,0xb1e1bf2e0bc52df2,0xe0b1e51e0be5f9e0,0xfe0bd52dfd]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 169 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[0xcccccccc,w1,w2,w5,w3,w4,w6],[w81,w1,w0,w2,w5,w3,w4,w6],[0xfff0fff0,w1,w0,w2,w3,w14,w4,w6],[0xf000f00000000,w1,w0,w2,w3,w4,w6],[0x33003300000000,w1,w0,w2,w3,w4,w6],[w43,w8,w1,w0,w2,w6],[w43,w134,w1,w0,w2,w3,w4,w6],[w43,w1,w0,w2,w3,w4,w6,w180],[w22,w1,w0,w2,w5,w3,w4,w6],[w22,w1,w0,w2,w3,w4,w6],[w8,w134,w1,w0,w2,w3,w6],[w8,w73,w1,w0,w2,w3,w6],[w8,w1,w0,w36,w2,w3,w6],[w8,w1,w0,w2,w66,w3,w6],[w8,w1,w0,w2,w5,w3,w6],[w8,w1,w0,w2,w3,w74,w6],[w8,w1,w0,w2,w3,w6,w53],[w8,w1,w0,w2,w3,w6,w33],[w8,w1,w0,w2,w3,w6,w180],[w8,w1,w0,w2,w14,w6],[w57,w73,w1,w0,w2,w3,w4],[w57,w1,w0,w181,w2,w3,w4,w6],[w57,w1,w0,w2,0xf0fff0fff0f0f0f0,w3,w4,w6],[w57,w1,w0,w2,w5,w3,w4,w6],[w57,w1,w0,w2,w3,w4,w33],[0xff00ff00cc00cc,w1,w0,w2,w3,w4,w6],[0xff00ff00f000f0,w1,w0,w2,w3,w4,w6],[w54,w1,w0,w2,w5,w3,w4,w6],[w54,w1,w0,w2,w3,w4,w6],[w89,w1,w2,w3,w4,w6,w33],[w134,w1,w0,w2,w3,w45,w4,w6],[w220,w1,w0,w2,w3,w4,w6],[0xf0f0f0f0f000f00,w1,w0,w2,w3,w4,w6],[w106,w1,w0,w2,w3,w14,w4,w6],[w106,w1,w0,w2,w3,w4,w6],[0x33330000ffff0000,w1,w0,w2,w3,w6],[w73,w1,w0,w2,w156,w3,w4,w6],[w73,w1,w0,w2,w5,w3,w4,w6],[w73,w1,w0,w2,w3,w182,w4,w6],[w73,w1,w0,w2,w3,w14,w4,w6],[w73,w1,w0,w2,w3,w4,w155],[0x3333333330303030,w1,w0,w2,w3,w4,w6],[0x3333333333003300,w1,w0,w2,w3,w4,w6],[w10,w0,w2,w3,w4,w6],[w1,w0,w181,w2,w3,w4,w6],[w1,w0,0xcfcfcfcfcccccccc,w2,w3,w4,w6],[w1,w0,w2,0xf0f0f0f0fcfcfcfc,w3,w4,w6],[w1,w0,w2,w135,w3,w4,w6],[w1,w0,w2,0xf0fff0fff0f0f0f0,w3,w4,w6],[w1,w0,w2,0xf3f3f3f300000000,w3,w4,w6],[w1,w0,w2,w156,w3,w4,w6],[w1,w0,w2,w12,w5,w3,w4,w6],[w1,w0,w2,w12,w3,w4,w6],[w1,w0,w2,0xfcfcfcfcf0f0f0f0,w3,w4,w6],[w1,w0,w2,w5,w3,w68,w4,w6],[w1,w0,w2,w5,w3,w4,w6,w33],[w1,w0,w2,w5,w3,w4,w6,w58],[w1,w0,w2,w5,w3,w4,w6,w155],[w1,w0,w2,w3,0xff0fff0fff00ff00,w4,w6],[w1,w0,w2,w3,0xff33ff3300000000,w4,w6],[w1,w0,w2,w3,w182,w4,w6],[w1,w0,w2,w3,w45,w4,w6,w180],[w1,w0,w2,w3,w219,w14,w4,w6],[w1,w0,w2,w3,w219,w4,w6],[w1,w0,w2,w3,w14,w4,w6,w33],[w1,w0,w2,w3,w68,w4,w6],[w1,w0,w2,w14,w4,w6,w155],[w1,w0,w5,w3,w14,w4,w6],[w1,w2,w5,w3,w4,w6,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 169) (nx := stop_x_8) (decHints stop_P 3140 [0xce5dd5e5180df2e1,0x15e56e100fe180df,0xe13e50e001df0c1e,0xe5abf4e320df1e57,0xe5dddd7e512e54c2,0x55c0e510e59d1df0,0x10fe320df0e52c0e,0xe8a0df2e72e471e5,0xe500f57755fd5e50,0xa0df773bad3b677a,0xa0dfed521f4e55e8,0xe5f8e2b5e540f2e8,0xb2b2b5e9ae510e2b,0xe2b60f0cfe2b8e98,0xbfe2b6e3b2b1e97,0x3c6e9de3b3e910f9,0x930f9910e3cbbf8e,0xe7b1e30f03fe3cae,0xb7e90e56edb0e8b6,0xe9f5f0e917e3c3e8,0x2fe103fe3cae950,0x48f11be90e8b2edb,0xe145f2e13b0df5e1,0xe1e1f111e3b0df4,0xf9c2f9501df9f4f9,0xf5e15e3b0df1e1b0,0xb70f501dfd2f501d,0xeab8b8b3eab553ea,0xf3eab770dfab0ea0,0xb0eab36f3eab2e11,0x70dfaa0eab40eabb,0x3b3eab2e75eab4e7,0xb2edbc3f2c3f6c3b,0x5feabde770df1ea,0xb11f11f3b3b4e11f,0x48e3b70f921df4ea,0xe11f3e7070df0e3b,0xe2d50e3b104fe3b2,0x70df1e70e1df3b3,0x3b7e11f0dfe706fe,0xd4e3bd2f6e3bab3b,0xda1f1bce3b93b4e2,0xb180f07fe1dcf2ec,0xf1b2c25c1b5c22c1,0xfecd22cf251b5232,0x161f9e11edb3e10f,0xe11f1e112f111f5e,0x1b1b1e19180f0e15,0xb2f1f51f1b1b1ebc,0x56f3e12f2f23bad3,0xc1bbc1bb3f2e1b1f,0xb0e95ae9ee15ecdb,0xe11f02fe104fecd8,0x2e91e19e2f94e19,0x1ebb0a3f09013f09,0x8c0086f00abbbf3f,0xf60dfa1e036f36f0,0x10c0fa43f0abab4e,0xc8c03e94f101c1c0,0xf0e8c000fef60df8,0xcaa00a94f70f1e94,0x931e08c8c1c1c5e8,0x11ebb3d0f39372f3,0xf184f304f30e115f,0xa3faf33faf381f81,0xf84f1c1c14e780df,0xe18c3c0faa2f384,0xe780dfae139f152f,0xe162f1e11c1cae1b,0xe12e81e10ea33a0,0xf3312eec31e1ecec,0xf844f31e1ecec3f7,0xdf820fe0f823f8e0,0x7e1d6f119119e8c0,0xf58f8c315f3e1e1f,0xf4e120f20f76f349,0x30e1c3c4f32e8f0d,0x3320f0e154f11d0f,0x1e8caeec01e3f3f,0xdaf00cb0dfcb0df,0x92fe3f92f73fecec,0xf92f92f25f00e8c0,0x1eeaf92f92f55fd3,0x3f100e8c03e1f0df,0xaf05f073f73f49f8,0x4f0073feaff4f1ee,0x99591df98c009900,0xcb0df8c8c86f4e8c,0xa3f00e1c0b6f07e,0x1d50dfe0fe0f2c1e,0xf2c2c1e8c0e1d6f1,0x1b2fd4f2c2c49fc6,0xe1f8f2ce8f2c4d4d,0xe8c3e108fed50df1,0x95f18c5e1b7f5e11,0x2f1b1f4e11e8c1e1,0xf1c4cf65fd1f11e,0xbe1c1e1c0f02f1c4,0xfa0a41fa37e1c46f,0xa46fc1f0e46faa64,0xf01eae0f1e1ca35f,0x346fb0f1e46f03f8,0x9f001e1cd0f2e1c1,0xa3f2e1c8c046f002,0xe46f0092e1c12e1c,0xf30e50df2e1c9901,0xdf2e1cdaf1e1c3f7,0x8fee50df7e1c601,0x2f0ebb0df303e8f0,0x6f2e1c12e3bb0dfc,0x2e0bb0df0019f009,0xdf2e1c03f2e1c8c,0xbe1c1be1c9906ebb,0xbeea0df690df01e1,0xa0dfe0f2e1c34f1c,0x1cce1b7f10ea0dfe,0x2e010009f001c11c,0x8e12e1c22f2e1c8c,0x9e1ca4fee1c71f1c,0x6fe670dfd90df3,0x3a4fd2f1ea4f0e8c,0x1c9e8c24f2e1c12e,0xc092e1c13e1c8c1c,0xdfe90dfe90df91c1,0x1df8c8c1954f1590,0x9f92e3a0df1e8c59,0xc100fe590df29f91,0x42f199110e8c95f8,0xf1e8c0e162f109f1,0xb18e8b6e1910f959,0x15e3cfaf2e8b13e8,0x7bde102fe3c18e8b,0x92e1ee3c15eca0df,0xfe3c6e92e799770e,0x8b8b02fe179f1110,0xe7b7e77b7b770e7b,0xe3c02fe72edb9e18,0xe3c7e96e54e94e78,0xb7e7eedb09fe70df,0x4e340df604fe77ed,0x7553e157f179f0e1,0xf77932f1b1b2e30f,0x7950f1b1b08f8d1d,0x72c6557ec1df7bf7,0x340df4e12c75c65c,0x5f58e11e53e10cfe,0x3f4e15e30f8e1558,0xb1b1ebc1b1b1191b,0x56e15b5b1e55b5b1,0x752e12e3c6556115,0x11c0e3b1c1c1e53b,0x9ffb9e7c0df3c54e,0x18bae185f112efb6,0xe11e53b33f33f51e,0xdf0e93c0e91e3b9,0xe50e927f0e95e16a,0xe1de6a0df6e18e91,0x71f94e11e53e904f,0xf0e93c0e93efb1e9,0xe910e96af0e9980d,0xdf2efbbe92e30f0,0xea4f0e30f502fe98,0x96e30f1e92e73e91,0x20dfe91df23efb7e,0x506f4c7cf21e53e5,0x50f2bd1df2abab1e,0x2c4b5c25c4b2c212,0xc0efe520dfdd63f6,0x60e4b2e22e5ab1e4,0x8cf2abab0e4c0e56,0x2f2c7f2abab7e4c2,0x3f62e4bf2bb4ba2f,0xbfed521f0e58b8b6,0xe4bf6655202f2e4,0x90e8b4c8b8b57e3c,0x90e8b5c0e8b10e8b,0xbf2eab1e4c05fe3c,0x2e4bf9e4c3e8b0e4,0x55ae153e15e8bc0f,0xf57e1d0df1e12e51,0x9d0df5de105fe5bc,0xeab4e640df20e16e,0xb99aa9948eab2e75,0xdbbc2bc6c3b3b1ea,0xbfeab0afe640df2e,0x91f91f3b3b9e91f0,0xeabbb0eab36fdeab,0xdf40e3baa0eab40,0x13e58b51e1bf4ef5,0x51ece0df90e590e5,0xd5f5502fef50df7e,0xe0dfce0df2eab0e5,0xfce0dfab00fe51cc,0xdf45e522f0e801d,0xe5a9f0e5abab4ec5,0xe55c0e5993e94f13,0xeab1e502fec50df7,0x1e94f3e50e8d0df2,0x57e94f3e53e8d0df,0xb6e7b07fe17e2b1e,0x8fe2b3e7b0e3b2b2,0xe18e9ae2b2af2b10,0x2b1e942f906fe2b5,0x92b2b992b2b3e92e,0xe10e94ef70df2b2e,0xb2b995c2b5c7b99d,0xdf1e18b7b52b57b8,0xe11e3c0df11def70,0xdf97e15e3c0df00f,0x1e1c1e1beec0e701,0x17e2d0df3c38f1e1,0xe18b8b1c1c8b00fe,0x72e55e8b0e57e3c0,0xc5e78b8b778b8b6e,0xe4c0ea0cfe706fe3,0x5fe79d0e7bb7e79,0xe54e740df6770e8b,0xc1e57e4c06f4c773,0x75c65c72c65e15e4,0xe10afe740df4e12c,0x5e4c8e1558e11e53,0x81f4b81f6bb4b5e1,0xfd0e58b8bccf6bb6,0x9f0df69e15b5bfb5,0x1e7aa770ea17ea2e,0x70e33f0ea2e13e8b,0x7aaf0dfe708fea6e,0x33f33f3ba1e7aa1e,0xbbbb52fbbaeabbbb,0xe7aa770ea8b8b2e1,0xeb40dfa771ea4e13,0x91aaf0e13e4c2e54,0x9aa99778b2baa3e1,0xe33f3b3b4af2b779,0xe109feb40df3e7b1,0xc1e14c4c3e15507f,0xe162f2c0df4e18e4,0x2c0df3b1155a5f50,0xe2c0df0ea1e5aa4e,0x77a71e52e470dfa2,0x470df3e177a7a2e1,0x50e1a5f02fe100fe,0xbfb5e11e50e6c0df,0x55e950df2e6c0dff,0x2d97972d2d3e4c2e,0x1e9c0df5c71c1c2d,0xe4c02fe950df5efb,0xc3efb0e9c0df2e73,0xefb24f2e9c0df9e4,0x88f72e54ee70dfa5,0xca5c7995e155a9fa,0x9e1dee70df9e1995,0xdf1e13efb1e1e0df,0xf1efb7e11e51e1e0,0x60dfe9fe60dfe60d,0x1fb5feb59cf17f5e,0xf51efb1ef90dfeb3,0xf2eeb5bcfebe7fba,0xb53af50efb1e7a0d,0xf90df1e51ef90dfe,0xdffb69f2efb34f2e,0xed70df7b1e12ef90,0xfe157f1191105f,0xaf7b08f701f01f8b,0xb5c7995e101f01fc,0xe9e0df99e1995c7,0x1e9e0df7e18b778b,0xe8b08fe760df4ab,0xe50edb0df2eab3e5,0xedb0df90e590e51c,0x43f2edb0df02fe53,0xfe380df1e51e15e5,0x7e50e9d5511fe104,0xe51c1c0e9d0e52e1,0xf1e11f1e11e57e15,0x11f11fe104fe580d,0xbdb991e9d993e17e,0x18b68f5db59c1df8,0xdf1e145faf0df4e,0x8fe560df3c71eaf,0x71708f72d2d1e30f,0x1e70eab0df2e778f,0xe30f1ea4fdbdb0e9,0xab0df1e30f1e58b6,0x90e57ea4f3e30f5e,0xe10afe3c0eab0df9,0xe4c0e155de18b8b5,0x970e9d0e8b5e104f,0x11df411df1e8bce1,0xc4c08fe860df3c74,0xe71e4c552e4c06f4,0xe8b0e5770e890df2,0xd97972d2d8bae4c1,0x2d3e4c5e890df2d2,0xf1e7a2f1e890df0e,0xd18fec30df1e890d,0x2e6b6e55edd6b1ed,0x5598f57af0e63d3d,0xfdd6b6b6edd6ccf6,0x1df6b6b1e5aedd18,0x66b6b32f6dd1dffc,0xd3d4d3d2d1df3d2c,0x63f699f2cb9f6cf3,0xf51f3d1df66b6b4c,0x51d1df55e28fa6f1,0xf8b8b63f6555d1df,0xe28f66556d1f2e28,0x6b2e57edd0cfe3c0,0xb0e54d1df51e9d2e,0x8b90e8b01fedd2e8,0xe8bec98b6e28f10e,0x1e15e8b65f2e28f0,0xfe104fe480df1edd,0xe18b6edd7e10e506,0x8b8b3edd5eac0df5,0xd7f1e11eac0df7e1,0x30df91f89f1e91f1,0xf3e11edb3e10afe6,0xde167f3e13c0dff9,0x3e19180f2e15e91f,0xdf61b1b0ebc21b1b,0xf12c7f23b63b63d1,0x5c1b5c22c1b7e180,0xf25656cd1df62c2,0xf512fe2bf61b4b65,0x1e45e10e2bf2e5ba,0x1555e10c10e5c8e1,0x5f4e54c8e54e10e5,0x1df57af55e4d5e1d,0xb8b4c58e1bf6e54d,0xaf20e1be4d02fe18,0xf55cf0e54407f661,0xfcd2e55af504fe3b,0xb2e22e471e53bf3b,0xf21e74c54c4e50e4,0xb23b277d5fae52d8,0x52ebc0df20c0c773,0x4c4e55d1df51d1df,0x2e54cf2ebc0df8b5,0x5d91df58bf2e5151,0xf5c2e5ed1df52c2e,0xf1e10e5bc0dfbc0d,0xe11e43e116fef30d,0x51e147f15be12e58,0xb1b1ebc1b1b5e1de,0x6e57d1df5ecf6e51,0x3e51559e1a9f5acf,0xdf4ab0e15c2e52c,0x2e53eab1e50afe85,0xe908fe52e7b4b1df,0xafe3c8e55e93e56,0xb58b8af0e8b0cfe1,0x3e8bbbbb9d9d98b8,0x3b4e90e9d0e8bee1,0x870dfadb1e13b93b,0xdf10e90afe106fe,0x1e9c9f2e92f0df2f,0x39f94e11e8b3b3ba,0x1e71e94e17e91e19,0xe3b41e3b4e71e91f,0x91f13fe74eae0df6,0xb117fe3bab3b3bce,0xbce3b93b3e2d50e3,0x1e3b7e2b16f14fe2,0xe2b6e3b2b1e91e2b,0x959f5e94e50e90ef,0xe926f2e3b53e2b3e,0xafe3c2e91e3b04f,0xaf3b3e6b0e050df5,0xb33f33f98b8b13b9,0xafe050df0e8bbbb,0x6e8b4ebe0df992e5,0x4e8becec1e8b4d4d,0x790df3b1e11e41e1,0x790df2b2e53af5ee,0x11e577f50e1790df,0xfe51e14e515504fe,0xe51e3b09f3b4e101,0xe50e3bc8f0afe3b1,0xdf1e1ee3b93b3b3,0xf8e12e97e106fe63,0x950e98b04fe95e91,0xf5108fe660df413e,0x5a5f1e56e7b0e547,0x994e53e99e52e93e,0x6fed60df3e1de94c,0x7f3e12af8e14c110,0xe26f1b8e112f5e17,0xc118cf00fd8f18f0,0x147f1195f26f4e14,0x1b60f1b16f1e1b0e,0xf506fe2bf0e26f1b,0x1fe577f5114e5e7,0x98f51e4d161f67f1,0x7f2e4d553e1bf4e5,0xe16e4d2e585f2e5b,0x0]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 69 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[0xcccccccc,w1,w0,w2,w3,w4,w6],[w43,w1,w0,w2,w3,w4,w6],[w8,w1,w0,w2,w3,w6],[w57,w1,w0,w2,w3,w4,w6],[w89,w1,w0,w2,w3,w4,w6],[w134,w1,w0,w2,w3,w4,w6],[w73,w1,w0,w2,w3,w4,w6],[w1,0xcccccccc00000000,w0,w2,w3,w4,w6],[w1,w0,w2,w5,w3,w4,w6],[w1,w0,w2,w3,w45,w4,w6],[w1,w0,w2,w3,w14,w4,w6],[w1,w0,w2,w3,w4,w6,w33],[w1,w0,w2,w3,w4,w6,w180],[w1,w0,w2,w3,w4,w6,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 69) (nx := stop_x_9) (decHints stop_P 684 [0x4a0df10e180df0e1,0x4d8e14c0e1d0f3e1,0xa0df1e1fb11ec0e1,0x51e1fbee1ad11de4,0x1efb7e11e51c9d9d,0x3e15a0df0e1cd0e1,0xe14d3e14c0e142f,0x1e1c4f0e1fb0e1ec,0xd9d905fe1de5a0df,0xe110f11f60f11f99,0xf0df1e100f7f0df4,0xf3b0df3b0dfec1e7,0xf4f8c1ec70f1390d,0xecd2fec0e81f8cec,0xb0f100fe390dfc2f,0xe1f17d00f1e7d8c1,0x8c0e7d56f7d1c1f1,0xdf91e7d31f8c32f,0x1fd941fe2f114e65,0xed904fb3f30f30f1,0xdfec90efb30f30f,0xe650df1e1ec91eca,0xdf2e130f1f2f103f,0xb51ffb19ca0dfca0,0xca0df91e7db1f8bf,0x7d8bfbfb8b9ca0df,0x8bfbfb9fb1fbfb6e,0x2e1490df0e1cd0e1,0xb0e1ec0e14d8e1fc,0xe490df1e152f0e1f,0xe171f7e14c3e100f,0xb1eff0df7e15efc4,0xb05f518b4eb50df8,0x4f518b0efb1561f8,0xe4c5e36f15ed8b3,0x94f1efc02feb50df,0x8b1e36f94f10f02f,0xfcfcfbfb8efc8b55,0x8b8b558b31f2e36f,0xfb4e460df8b0e36f,0x1f8b62fa3f4c4c0e,0xd8b58f86f114c4c6,0x460df1e15e81f11f,0x1f2e14c1f3f101fe,0x3f1fb10efb110e8,0x8bfbfb8b1e81f14c,0xfb22ffb1c1f2e81f,0xd0e12e81f8bb1f8b,0x4f3e105fea70df1c,0x148f48f9e14c0e12,0xbbe181f1176fec1e,0xf0df9d9ddd3e10ef,0xf0df7e18bfbfb8b6,0xfc110efef40df1e6,0x10e48f2e12e4c1fc,0xc1e1f3fad1b2f44f,0x83f72f118efcd4ff,0x15f5e48f11a1f50f,0x12ffb40ffb25f96f,0x135f1b0f2e48f61f,0xdf91f1e11e48ff2f,0x183f0bfe105fec70,0xf91f0e8e0df9114c,0xe14dde102f91f54,0xe0dffd0e1fb0e1ec,0xfe360dfd60df11e8,0x93e10efcd4ffc108,0xf26f164f55f1983f,0x2efc103f1b6f1926,0x3a0df4e7d8efc1e1,0xdf7d7d1a2f9156f,0x21ffb945f43f5e3a,0xbf10e3a0df9ed9fb,0xbe3ffb02fee60df2,0x1e60dfe60dfcd2ef,0x4d2e1571f1b2f44f,0x1fb81f3efb111c4d,0xc2e51c4d4d515b6f,0xda0df4d1c0f2efb4,0xb1fb51f2efbe1f0e,0x1aeda0dffbf1f2ef,0xf1efc0afe750df0e,0xdf1ca4f60f54fa4,0x13f2efb12efb0e4b,0xb0dffbfcfbfbbefc,0xf2efb12efb32f2e4,0xe4c4e4b0df2efb80,0xcfe250df470df10,0xdf6c0df2e15135f1,0xfb1fb22f2efb96c0,0xf57d19a2f9123f2e,0xb4c2e596c0df6c0d,0x7dfbfb9e7dd3f2ef,0xe14d2efbec3efb]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 14 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w1,w0,w2,w3,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 14) (nx := stop_x_10) (decHints stop_P 35 [0xfd50ffc02fe090df,0xa0df7d40fa1f7dfc,0xfc10fadc1f60f1e2,0xfc1e2a0df7dfc31f,0xf2e2a0df00ffc70f,0x2a0dfed7df4f7d21,0x1e]) stop_cfg (stop_l_10) stop_n_10 rfl (by decide +kernel)
def stop_x_11 := toC16 stop_d_11
theorem stop_n_11 : 1 = stop_d_11.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12223800324917267331
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [12]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [17, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 26) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128112__k14

theorem PEqualNP.Outside.V_meta_128112__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12223800324917267331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12223800324917267331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128112__k14.upper, PEqualNP.Outside.V_meta_128112__k14.lower⟩
