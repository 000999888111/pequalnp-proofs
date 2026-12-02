import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127872__k14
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xaaaaaaaaaaaaaaaa
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xcccccccccccccccc
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xaaaa0000aaaa0000
def Jh : Nat := 0xfffffffff0f0f0f0
def Ji : Nat := 0x00f000f000f000f0
def Jj : Nat := 0x4444cccc4444cccc
def Jk : Nat := 0xfff0fff0fff0fff0
def Jl : Nat := 0xffffaaaaffffaaaa
def Jm : Nat := 0xfafaf0f0fafaf0f0
def Jn : Nat := 0xaaaaaaaa00000000
def Jo : Nat := 0xffff000000000000
def Jp : Nat := 0xffffffffaaaa0000
def Jq : Nat := 2863311530
def Jr : Nat := 4294901760
def Js : Nat := 0x5555ffff5050f0f0
def Jt : Nat := 0xff00ff00f000f000
def Ju : Nat := 2863267840
def Jv : Nat := 0x0000ff000000ff00
def Jw : Nat := 0x5555000055550000
def Jx : Nat := 0x0000aaaa0000aaaa
def Jy : Nat := 0x5500550055005500
def Jz : Nat := 0xaa00aa00aa00aa00
def JA : Nat := 0xf000f000f000f000
def JB : Nat := 0xaaaaaaaaa0a0a0a0
def JC : Nat := 0xffff0000f0f00000
def JD : Nat := 0xff000000ff000000
def JE : Nat := 0xccccccccc0c0c0c0
def JF : Nat := 0x5555aaaa5555aaaa
def JG : Nat := 0x00ff00ff00f000f0
def JH : Nat := 0x5500ff005500ff00
def JI : Nat := 0x0f0f0f0f00000000
def JJ : Nat := 0xffffffff00f000f0
def JK : Nat := 0xaafa00f0aafa00f0
def JL : Nat := 0x00cccccc00cccccc
def JM : Nat := 0x44cc44cc44cc44cc
def JN : Nat := 0xff00aa00ff00aa00
def JO : Nat := 0x0a0a0a0a0a0a0a0a
def JP : Nat := 0x0f0f00000f0f0000
def JQ : Nat := 0x0000aaaaaaaaaaaa
def JR : Nat := 0x55550000ffff0000
def JS : Nat := 0xff00ff0000000000
def JT : Nat := 0xaaaa000000000000
def JU : Nat := 0xa0a0a0a0a0a0a0a0
def JV : Nat := 0xf0f00000f0f00000
def JW : Nat := 0x0f0f0f0f0a0a0000
def JX : Nat := 0x5050f0f05050f0f0
def JY : Nat := 0x5555ffff00000000
def JZ : Nat := 4210749680
def J0 : Nat := 0x00ff000000ff0000
def J1 : Nat := 0xc0c0ccccc0c0cccc
def J2 : Nat := 0xc4c4c4c4c4c4c4c4
def J3 : Nat := 0xff0fff00ff0fff00
def J4 : Nat := 0x0000ffff0000f0f0
def J5 : Nat := 0x00cc44cc00cc44cc
def J6 : Nat := 0x5555555550505050
def J7 : Nat := 0xf000ff00f000ff00
def J8 : Nat := 0xf500f500f500f500
def J9 : Nat := 0xff0aff0aff0aff0a
def Ka : Nat := 0xffffffff5050f0f0
def Kb : Nat := 0x00aa00aa00aa00aa
def Kc : Nat := 0xaaaaaaaa0000aaaa
def Kd : Nat := 0xffff000055550000
def Ke : Nat := 4278255360
def Kf : Nat := 0x5050505050505050
def Kg : Nat := 0xffaaff00ffaaff00
def Kh : Nat := 0x0000ffff00000000
def Ki : Nat := 0x5555555500000000
def Kj : Nat := 0xaaffaaffa0f0a0f0
def Kk : Nat := 0xccc0ccc0ccc0ccc0
def Kl : Nat := 0xfafafafaf0f0f0f0
def Km : Nat := 0xffff00fff0f000f0
def Kn : Nat := 0xffffaaaaf0f0a0a0
def Ko : Nat := 0xfffff0f0f0f0f0f0
def Kp : Nat := 0x0f000f000f000f00
def Kq : Nat := 0xaaaaaa00aaaaaa00
def Kr : Nat := 0xf0f0f0f0fafaf0f0
def Ks : Nat := 0xfff0fff0f0f0f0f0
def Kt : Nat := 0xfffffffffafaf0f0
def Ku : Nat := 4042322160
def Kv : Nat := 0xffaa0000ffaa0000
def Kw : Nat := 0xa0a0aaaaa0a0aaaa
def Kx : Nat := 0xffffffffaaaaaaaa
def Ky : Nat := 0xffffffffffff0000
def Kz : Nat := 0x0000f0f00000f0f0
def KA : Nat := 0x00ff00ff00000000
def KB : Nat := 0x3333000033330000
def KC : Nat := 0xf5f50000f5f50000
def KD : Nat := 0xffffffffff00ff00
def KE : Nat := 0x0a0a00000a0a0000
def KF : Nat := 0x5550fff05550fff0
def KG : Nat := 0x5555ffffaaaa0000
def KH : Nat := 0xaa0aaa0aaa0aaa0a
def KI : Nat := 0xc0c0c0c0c0c0c0c0
def KJ : Nat := 0xfafaf0f0f0f0f0f0
def KK : Nat := 0xffffccccffffcccc
def KL : Nat := 0x0000aaaa0a0aaaaa
def KM : Nat := 0x0fff00000fff0000
def KN : Nat := 0x555500005f5f0000
def KO : Nat := 0xaaa0aaa0aaa0aaa0
def KP : Nat := 0xaaaaaaaaaaaa0000
def KQ : Nat := 0xf0f0f0f000000000
def KR : Nat := 0xff0fff0f00000000
def KS : Nat := 0xffff0000aaaa0000
def KT : Nat := 0x00ff00ff00aa0000
def KU : Nat := 0xaa000000aa000000
def KV : Nat := 0xaaaaffffa0a0f0f0
def KW : Nat := 0xaaff00ffaaaa0000
def KX : Nat := 0xff0f0000ff0f0000
def KY : Nat := 0xffff5555f0f05050
def KZ : Nat := 0xfffff0f0fffff0f0
def K0 : Nat := 0xffffff00ffffff00
def K1 : Nat := 0xffffffff0a0a0000
def K2 : Nat := 0xffffffff0a0a0a0a
def K3 : Nat := 0xffffffff0f0f0000
def K4 : Nat := 0x00f000f0aafa00f0
def K5 : Nat := 0xaaaa0000a0a00000
def K6 : Nat := 0xffffaaaa5555aaaa
def K7 : Nat := 0xffffffffa0a0a0a0
def K8 : Nat := 0xfffffffff0f00000
def K9 : Nat := 0x00ffffff00f0f0f0
def Qa : Nat := 0x0a0aaaaa0a0aaaaa
def Qb : Nat := 0x44cccccc44cccccc
def Qc : Nat := 0x55ff55ff50f050f0
def Qd : Nat := 0xa0a00000a0a00000
def Qe : Nat := 0xaaaaa0a0aaaaa0a0
def Qf : Nat := 0xafaf0f0faaaa0000
def Qg : Nat := 0xf5f5fffff0f0f0f0
def Qh : Nat := 0xfaf0faf0faf0faf0
def Qi : Nat := 0xfafaf0f0aaaa0000
def Qj : Nat := 0xfff0f0f0fff0f0f0
def Qk : Nat := 0xfffff000fffff000
def Ql : Nat := 0xffffffff0000f0f0
def Qm : Nat := 0xffffffff50505050
def Qn : Nat := 0x00aaaaaa00aaaaaa
def Qo : Nat := 0x0aaa0aaa0aaa0aaa
def Qp : Nat := 0x5a5af0f05a5af0f0
def Qq : Nat := 0x5f5f00005f5f0000
def Qr : Nat := 0x8888888888888888
def Qs : Nat := 0xaaff00ffa0f000f0
def Qt : Nat := 0xafaf0f0f00000000
def Qu : Nat := 0xbbbb3333b0b03030
def Qv : Nat := 0xf0f0f0f0a0a00000
def Qw : Nat := 0xf0f0f0f0fafafafa
def Qx : Nat := 0xf0f0f0f0fffff0f0
def Qy : Nat := 0xfafa0000fafa0000
def Qz : Nat := 0xfafaf0f000000000
def QA : Nat := 0xfafafafafafafafa
def QB : Nat := 0xfcccfcccfcccfccc
def QC : Nat := 0xff005500ff005500
def QD : Nat := 0xff00ff000000ff00
def QE : Nat := 0xff00ff0055005500
def QF : Nat := 0xff0fff0faa0a0000
def QG : Nat := 0xffaaffaaffaaffaa
def QH : Nat := 0xfff00000fff00000
def QI : Nat := 0xffffffffaa00aa00
def QJ : Nat := 0xffffffffff000000
def QK : Nat := 168430090
def QL : Nat := 252641280
def QN : Nat := 0x0000ff00aaaaff00
def QO : Nat := 0x0000ff00aaaaffaa
def QP : Nat := 0x0000ff00ff00ff00
def QQ : Nat := 0x0000fff00000fff0
def QR : Nat := 0x00aa000000aa0000
def QS : Nat := 0x00f000f0f0f0f0f0
def QT : Nat := 0x0ff00ff00ff00ff0
def QU : Nat := 0x3030303030303030
def QV : Nat := 0x3300330033003300
def QW : Nat := 0x4444cccc4040c0c0
def QX : Nat := 0x55005500ff00ff00
def QY : Nat := 0x55005500ffaa5500
def QZ : Nat := 0x55005500ffff5500
def Q0 : Nat := 0x55ff000055ff0000
def Q1 : Nat := 0xaa00ff00aa00ff00
def Q2 : Nat := 0xaaaa0000aaaa0a0a
def Q3 : Nat := 0xaaaa0000aaaaaaaa
def Q4 : Nat := 0xaaaa0000afaf0000
def Q5 : Nat := 0xaaaa0000fafaf0f0
def Q6 : Nat := 0xaaaa0000ffaaff00
def Q7 : Nat := 0xaaaa0000ffff0000
def Q8 : Nat := 0xaaaaaaaa00aa00aa
def Q9 : Nat := 0xaaaaffaa0000ff00
def Va : Nat := 0xaafa00f000f000f0
def Vb : Nat := 0xf0f0ffff00000000
def Vc : Nat := 0xf5f5f5f500000000
def Vd : Nat := 0xfaaaf000faaaf000
def Ve : Nat := 0xfaf0f0f0faf0f0f0
def Vf : Nat := 0xff0faa0aff0faa0a
def Vg : Nat := 0xffaaff00aaaa0000
def Vh : Nat := 0xfff0aaa0fff0aaa0
def Vi : Nat := 0xffff000000ff0000
def Vj : Nat := 0xffff550055005500
def Vk : Nat := 0xffffffff00aa0000
def Vl : Nat := 0xfffffffff000f000
def Vm : Nat := 2868510960
def Vn : Nat := 4289396480
def Vo : Nat := 0x0000ff000f00ff00
def Vp : Nat := 0x0044cccc0044cccc
def Vq : Nat := 0x444444cc444444cc
def Vr : Nat := 0x5050f0f0f0f0f0f0
def Vs : Nat := 0x550055005f005f00
def Vt : Nat := 0x5500ff00ff00ff00
def Vu : Nat := 0x88aa88aa88aa88aa
def Vv : Nat := 0x8a8a8a8a8a8a8a8a
def Vw : Nat := 0xaa00aa00a000a000
def Vx : Nat := 0xaa00aa00aaaaaaaa
def Vy : Nat := 0xaaaa00aaaaaa00aa
def Vz : Nat := 0xaaaa0a0aaaaa0a0a
def VA : Nat := 0xaaaa555500000000
def VB : Nat := 0xaaaa8888aaaa8888
def VC : Nat := 0xaaaaaaaa0000a0a0
def VD : Nat := 0xaaaaaaaaaa00aa00
def VE : Nat := 0xaafa00f000000000
def VF : Nat := 0xaafaaafa00f000f0
def VG : Nat := 0xccc0ccc0c0c0c0c0
def VH : Nat := 0xeeeecccceeeecccc
def VI : Nat := 0xf0f0f0f0fff0fff0
def VJ : Nat := 0xf500ff00f500ff00
def VK : Nat := 0xfafaf0f00a0a0000
def VL : Nat := 0xfcfcfcfcfcfcfcfc
def VM : Nat := 0xff000000f0000000
def VN : Nat := 0xff000000ffff0000
def VO : Nat := 0xff0aff00ff0aff00
def VP : Nat := 0xffaaff00ff00ff00
def VQ : Nat := 0xffccffccffccffcc
def VR : Nat := 0xffff000050500000
def VS : Nat := 0xffff0000ff000000
def VT : Nat := 0xffff00f000f000f0
def VU : Nat := 0xffffffff0000aaaa
def VV : Nat := 0xffffffff55550000
def VW : Nat := 0xffffffffa0a00000
def VX : Nat := 2852170240
def VY : Nat := 4278190080
def VZ : Nat := 4293984240
def V0 : Nat := 4294945450
def V1 : Nat := 0x00aa00aaaaaaaaaa
def V2 : Nat := 0x00c0cccc00c0cccc
def V3 : Nat := 0x00cc00cc00cc00cc
def V4 : Nat := 0x00cccccc0ccccccc
def V5 : Nat := 0x00f000f0aafaaafa
def V6 : Nat := 0x00f000f0ffff00f0
def V7 : Nat := 0x00f0aafa00f0aafa
def V8 : Nat := 0x00f0f0f000f0f0f0
def V9 : Nat := 0x00fa00f0fafaf0f0
def Xa : Nat := 0x00ff0000ffff0000
def Xb : Nat := 0x00ff00f000ff00f0
def Xc : Nat := 0x00ffffff00000000
def Xd : Nat := 0x0a0aff0a0a0aff0a
def Xe : Nat := 0x0ccc0ccc0ccc0ccc
def Xf : Nat := 0x0f00ff000f00ff00
def Xg : Nat := 0x30f030f030f030f0
def Xh : Nat := 0x3333300033333000
def Xi : Nat := 0x3f3f00003f3f0000
def Xj : Nat := 0x4040cccc4040cccc
def Xk : Nat := 0x4444c4c44444c4c4
def Xl : Nat := 0x44c444c444c444c4
def Xm : Nat := 0x44cc44cc4ccc4ccc
def Xn : Nat := 0x5050a0a05050a0a0
def Xo : Nat := 0x50f0f0f050f0f0f0
def Xp : Nat := 0x5500aa005555aaaa
def Xq : Nat := 0x5500ff005000f000
def Xr : Nat := 0x5505aa0a5505aa0a
def Xs : Nat := 0x5505ff0f00000000
def Xt : Nat := 0x5555aaaa00000000
def Xu : Nat := 0x5555aaaaffffaaaa
def Xv : Nat := 0x5555ffff5500ff00
def Xw : Nat := 0x55f500f055f500f0
def Xx : Nat := 0x55ff55ff00000000
def Xy : Nat := 0xa0a05050a0a05050
def Xz : Nat := 0xaa00aaaaaa00aaaa
def XA : Nat := 0xaaa0aaa0a0a0a0a0
def XB : Nat := 0xaaaa000000aa0000
def XC : Nat := 0xaaaaaaaa00a000a0
def XD : Nat := 0xaaaaff00aaaaff00
def XE : Nat := 0xaaee44ccaaee44cc
def XF : Nat := 0xaafaaafaaafa00f0
def XG : Nat := 0xaaff0000aaff0000
def XH : Nat := 0xafaf0000afaf0000
def XI : Nat := 0xafafaaaaafafaaaa
def XJ : Nat := 0xbb33bb33b030b030
def XK : Nat := 0xbbbb333300000000
def XL : Nat := 0xc4c4ccccc4c4cccc
def XM : Nat := 0xcc00cc00cc00cc00
def XN : Nat := 0xcccc0000cccc0000
def XO : Nat := 0xcccccccc4444cccc
def XP : Nat := 0xf0c0f0c0f0c0f0c0
def XQ : Nat := 0xf0f000f0f0f000f0
def XR : Nat := 0xf0f0c0c0f0f0c0c0
def XS : Nat := 0xf0f0fafaf0f0fafa
def XT : Nat := 0xf0f0fffff0f0f0f0
def XU : Nat := 0xf333f000f333f000
def XV : Nat := 0xf5f5f0f0f5f5f0f0
def XW : Nat := 0xf5f5f5f5f0f0f0f0
def XX : Nat := 0xfbfbf3f3f0f0f0f0
def XY : Nat := 0xfc00fc00fc00fc00
def XZ : Nat := 0xff000f00ff000f00
def X0 : Nat := 0xff00aa00ffffaaaa
def X1 : Nat := 0xff00cc00ff00cc00
def X2 : Nat := 0xff00f000ff00f000
def X3 : Nat := 0xff00ff00aa00aa00
def X4 : Nat := 0xff00ff00ff000000
def X5 : Nat := 0xff0a0a0aff0a0a0a
def X6 : Nat := 0xff333333f0303030
def X7 : Nat := 0xffaa5500ffaa5500
def X8 : Nat := 0xffaaaa00ffaaaa00
def X9 : Nat := 0xfff00000f0f00000
def Ya : Nat := 0xfff0ccc0fff0ccc0
def Yb : Nat := 0xffff000000f00000
def Yc : Nat := 0xffff00f0aafa00f0
def Yd : Nat := 0xffff0a0affff0a0a
def Ye : Nat := 0xffffaaaa5050a0a0
def Yf : Nat := 0xffffaaaaff00aa00
def Yg : Nat := 0xffffffff0000ff00
def Yh : Nat := 0xffffffff4444cccc
def Yi : Nat := 0xffffffff55005500
def Yj : Nat := 0xffffffff5555aaaa
def Yk : Nat := 0xffffffffaafa00f0

def s0_T : Nat := 0xe8e8e8e8e8e8e8e8
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xa8c0a8c0a8c0a8c0
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [64,128,2048,8192,32768]
def s2_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[3,4,1,5,7,8,0,2,6,9,10,11]]
def s2_d_2 : List (List Nat) := [[Xe,Jz,Jb],[Xg,Jz,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[V3,Jz,Je,Jb],[Ji,Jz,Je,Jb],[Xe,Jc,Jb,Ja],[Xg,Jc,Je,Ja],[Jz,XM,Je,Jb],[Jz,Je,JA,Jb],[KH,Je,Jb,Ja],[0xaa22aa22aa22aa22,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 5 [4355]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 8 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[V3,Jc,Je,Jb,Ja],[Ji,Jc,Je,Jb,Ja],[Jz,Je,Jb,Ja],[Jc,KI,Je,Jb,Ja],[Jc,XM,Je,Jb,Ja],[Jc,Je,JA,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 8) (nx := s2_x_3) (decHints s2_P 16 [0x758421504190a60b,3]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 6 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 6) (nx := s2_x_4) (decHints s2_P 11 [0x0000012504728369]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 1 = s2_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 0x6666666666666666
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[Jc,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x0bb80bb80bb80bb8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (255,3,[0,2,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(255,3,[0,2,1],false),(3855,3,[0,3,1],false),(8738,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,128,256,512,2048]
def s4_QM : List Nat := [1,2,4,64,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,3,0,2,4]]
def s4_d_4 : List (List Nat) := [[Jc,Je,Jb,Ja,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 5 [4900]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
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
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x99f899f899f899f8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (61440,3,[0,1],true) := mkSlice (w := 12) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,3,[2,3,0],false),(21845,3,[2,3,1],false),(61440,3,[0,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,6,7,8,11,12,15],[0,1,2,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,64,128,256,2048,4096,32768]
def s6_QM : List Nat := [1,2,4,512,1024,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,3,0,2,4]]
def s6_d_4 : List (List Nat) := [[Jc,Je,0xeeeeeeeeeeeeeeee,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 5 [143620]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x6868686868686868
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (170,3,[1,2],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (204,3,[0,2],false) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (240,3,[0,1],false) := mkSlice (w := 4) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(170,3,[1,2],false),(204,3,[0,2],false),(240,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64]
def s7_QM : List Nat := [1,2,4,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 31 3 5 32 (ofL [1057]) (ofL [32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,0,1,3,6,4,5,7,8,9,10]]
def s7_d_2 : List (List Nat) := [[Qr,JU,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [515]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[0x2a2a2a2a2a2a2a2a,Jc,Je,Jb],[0x4c4c4c4c4c4c4c4c,Jc,Je,Jb],[0x7070707070707070,Jc,Je,Jb],[0x8080808080808080,Jc,Je,Jb],[Qr,JU,Je,Jb],[Qr,Jc,KI,Jb],[JU,Jc,KI,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 10 [214800871445]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 7 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Qr,Jc,Je,Jb],[JU,Jc,Je,Jb],[Jc,KI,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 7) (nx := s7_x_3) (decHints s7_P 31 [0x250410872061420a,0x0010190832419217]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 10 [5940518964]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x88b088b088b088b0
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,2048,32768]
def s8_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_3 : List (List Nat) := [[Ji,Jc,Je,Ja],[Qr,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 5 [131380]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 0x9898989898989898
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (240,3,[0,1],true) := mkSlice (w := 4) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(240,3,[0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [1,2,4,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_3 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x0bb1b8800bb1b880
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (4294901760,6,[2,3,1,0],true) := mkSlice (w := 16) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (572662306,6,[2,3,4],false) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (16711935,5,[2,0,4,1],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (252645135,5,[3,0,4,1],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (858980352,4,[2,3,0],true) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (65280,3,[0,2,1],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (15728880,3,[0,4,1],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (16711680,3,[1,0,2],true) := mkSlice (w := 16) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (251662080,3,[0,4,1],false) := mkSlice (w := 8) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_13 : SliceProp true s10_R s10_T (252641280,3,[1,0,3],true) := mkSlice (w := 16) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_14 : SliceProp true s10_R s10_T (269488144,3,[3,4],false) := mkSlice (w := 4) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_15 : SliceProp true s10_R s10_T (285217024,3,[2,4],false) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_16 : SliceProp true s10_R s10_T (538976288,3,[3,4],false) := mkSlice (w := 5) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_17 : SliceProp true s10_R s10_T (570434048,3,[2,4],false) := mkSlice (w := 9) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_18 : SliceProp true s10_R s10_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(65535,6,[0,2,3,1],false),(4042322160,6,[0,1,3,4],false),(4278255360,6,[0,1,2,4],false),(4294901760,6,[2,3,1,0],true),(572662306,6,[2,3,4],false),(16711935,5,[2,0,4,1],false),(252645135,5,[3,0,4,1],false),(43690,4,[1,2,3],false),(858980352,4,[2,3,0],true),(65280,3,[0,2,1],false),(15728880,3,[0,4,1],false),(16711680,3,[1,0,2],true),(251662080,3,[0,4,1],false),(252641280,3,[1,0,3],true),(269488144,3,[3,4],false),(285217024,3,[2,4],false),(538976288,3,[3,4],false),(570434048,3,[2,4],false),(2290614272,3,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,s10_s_4,s10_s_5,s10_s_6,s10_s_7,s10_s_8,s10_s_9,s10_s_10,s10_s_11,s10_s_12,s10_s_13,s10_s_14,s10_s_15,s10_s_16,s10_s_17,s10_s_18,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(18,[]),(14,[]),(0,[]),(6,[]),(4,[]),(11,[]),(1,[]),(2,[]),(5,[]),(3,[]),(17,[]),(7,[]),(9,[]),(4,[(0,0,1)]),(8,[]),(13,[]),(6,[(2,2,3)]),(10,[]),(16,[]),(2,[(1,2,3)]),(0,[(0,1,2)]),(5,[(2,2,3)]),(4,[(0,0,2)]),(4,[(0,1,2)]),(12,[]),(4,[(0,0,1),(3,3,2)]),(6,[(0,0,1)]),(4,[(0,0,2),(3,3,1)]),(4,[(0,1,2),(3,3,0)]),(3,[(1,0,1)]),(0,[(2,2,3)]),(0,[(2,1,3)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,11,12,13,15,16,20,21,23,24,25,27],[0,1,2,3,4,5,6,8,9,10,14,17,18,19,22,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,2048,4096,8192,32768,65536,1048576,2097152,8388608,16777216,33554432,134217728]
def s10_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,16384,131072,262144,524288,4194304,67108864,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 33 33 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,4,3,9,8,6,7,10,5,11,14,13,15,12],[18,19,16,25,21,24,23,17,37,20,33,36,39,40,41,34],[35,38,43,44,45,48,50,53,54,55,61,22,26,42,46,47],[49,51,56,59,63,65,68,69,77,79,28,52,57,58,64,67],[70,78,80,27,29,30,31,32,60,62,66,71,72,73,74,75],[76,82,83,87,104,105,107,112,113,122,123,129,81,84,85,86],[88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103],[106,108,109,110,111,114,115,116,117,118,119,120,121,124,125,126],[127,128,130,131]]
def s10_d_5 : List (List Nat) := [[0x0330033003300330,QT,Jc,Je,JA,Jd],[0x0ff000000ff00000,QT,Jc,Je,JA,Jd],[QT,KB,Jc,Je,JA,Jd],[KM,KO,Jc,Je,JA,Jd],[KM,Jc,Je,QB,Jk,Jd],[Xh,Jc,Je,JA,Jk,Jd],[KO,Jc,Je,JA,Jd,Qk],[Jc,Je,JA,XU,Jk,Jd],[Jc,Je,JA,Ya,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 13 [0xf0b0cb72beb00bfb,7351168]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 9 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[Kb,KM,Jc,Je,JA,Jb,Jd],[Kb,Jc,Je,JA,Jb,Jd,Qk],[0x00aaf0fa00aaf0fa,Jc,Je,Jb,Ja,Jd],[Ji,Jc,Je,Jb,X1,Jd],[V8,Jc,Je,Jb,Ja,KK],[0x00fcfcfc00fcfcfc,Jc,Je,Jb,Ja,Jd],[J0,Jc,Je,Jb,XY,Jd],[JO,KM,Jc,Je,JA,Ja,Jd],[JO,Jc,Je,JA,Ja,Jd,Qk],[Xd,Jc,Je,Jb,Ja,Jd],[Qo,KM,Jc,Je,Jb,Ja,Jd],[Qo,Jc,Je,Jb,Ja,Jd,Qk],[Kp,Jc,Je,XR,Ja,Jd],[Xf,Jc,Je,Jb,Ja,KK],[0x0f0cffcc0f0cffcc,Jc,Je,Jb,Ja,Jd],[JP,Jc,Je,XP,Ja,Jd],[QT,Jc,Je,JA,Jd],[KM,Jc,Je,JA,Jk,Jd],[KM,Jc,Je,Jb,QB,Ja,Jd],[0x0fff0ccc0fff0ccc,Jc,Je,Jb,Ja,Jd],[KB,Jc,Je,JA,Jk,Jd],[KB,Jc,Je,XQ,Jb,Ja],[KB,Jc,Je,Jb,XZ,Ja],[Xh,Jc,Je,JA,Jb,Ja,Jd],[0x888a888a888a888a,Je,Jb,Ja,Jd],[0x88aa888888aa8888,Je,Jb,Ja,Jd],[Vu,Je,JV,Jb,Ja,Jd],[0x8a8a88888a8a8888,Je,Jb,Ja,Jd],[Vv,Je,Jb,JD,Ja,Jd],[0x8aaa8aaa8aaa8aaa,Je,Jb,Ja,Jd],[KO,Jc,Je,JA,Jd],[VB,Je,JA,Jb,Ja,Jd],[VB,VH,Jb,Ja,Jd],[Jc,Je,JA,Jb,XU,Ja,Jd],[Jc,Je,JA,Jb,Vd,Ja,Jd],[Jc,Je,JA,QB,Jk,Jd],[Jc,Je,JA,Jk,Jd,KK],[Jc,Je,JA,Jk,Jd,Qk],[Jc,Je,0xf0c0ffccf0c0ffcc,Jb,Ja,Jd],[Jc,Je,Jb,0xf0fa00aaf0fa00aa,Ja,Jd],[Jc,Je,Jb,0xf0ffc0ccf0ffc0cc,Ja,Jd],[Jc,Je,Jb,0xfc00fcfcfc00fcfc,Ja,Jd],[Jc,Je,Jb,Ja,X5,Jd],[Jc,Je,Jb,Ja,0xff0fcc0cff0fcc0c,Jd],[Jc,Je,Jb,Ja,Ya,Jd],[Jc,0xeccceccceccceccc,Jb,Ja,Jd],[Jc,VH,JA,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 9) (nx := s10_x_5) (decHints s10_P 217 [0x15b128b15eb52b2d,0x1490f7b747b4b072,0x4710b013eb32b172,0xb27b0136b00b19b7,0xb012b18bfd77b474,0x030b5b74c0fb5b00,0x72b700b05c7030b7,0x3b72bcb2b3db0c2b,0xb1d7077b1d74db1d,0xcb5c07032b2c7077,0xccb3b109bcb12b10,0x123230215b071026,0x80f0b00b00b1010b,0x0302ccb120700c1c,0x0b02b72b0db30307,0xeb1c03c707072b07,0x123eb73eb6c70b70,0xb07b04b010728bfd,0x0209b2020b23c722]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 47 = s10_d_6.length := rfl
def s10_d_7_0 : List (List Nat) := [[Jx,Jc,Je,JA,Jb,Ja,Jd],[Kz,Kb,Jc,Je,Jb,Ja,Jd],[Kz,KB,Jc,Je,Jb,Ja],[Kz,Jz,Jc,Je,Jb,Ja,Jd],[Jv,JO,Jc,Je,Jb,Ja,Jd],[Jv,KB,Jc,Je,Jb,Ja],[Jv,JU,Jc,Je,Jb,Ja,Jd],[Kb,Jc,Je,JA,Jb,Jd],[Kb,Jc,Je,JV,Jb,Ja,Jd],[Qn,Jc,Je,Jb,Ja,Jd],[Ji,KB,Jc,Je,Jb,Ja,Jd],[Ji,Jz,Jc,Je,Jb,Jd],[Ji,Jc,Je,Jb,Ja,Jd,KK],[V8,Jc,Je,Jb,Ja,Jd],[J0,QU,Jc,Je,Jb,Ja,Jd],[J0,Jc,Je,Jb,VL,Ja,Jd],[JO,Jc,Je,JA,Ja,Jd],[JO,Jc,Je,Jb,JD,Ja,Jd],[Qa,Jc,Je,Jb,Ja,Jd],[Qo,Jc,Je,JA,Jb,Ja,Jd],[Qo,Jc,Je,Jb,Ja,Jd],[Kp,KB,Jc,Je,Jb,Ja,Jd],[Kp,JU,Jc,Je,Ja,Jd],[Kp,Jc,Je,Jb,Ja,Jd,KK],[Xf,Jc,Je,Jb,Ja,Jd],[JP,QV,Jc,Je,Jb,Ja,Jd],[JP,Jc,Je,Jb,Ja,VQ,Jd],[KM,Jc,Je,JA,Jb,Ja,Jd],[0x3000300030003000,Jc,Je,Jb,Ja,Jd],[QU,Vv,Je,Jb,Ja,Jd],[QU,Jc,Je,Jb,JD,Ja,Jd],[QV,Vu,Je,Jb,Ja,Jd],[QV,Jc,Je,JV,Jb,Ja,Jd],[0x3330333033303330,Jc,Je,Jb,Ja,Jd],[KB,Jc,Je,JA,Jb,Ja,Jd],[KB,Jc,Je,Jb,Ja,Jk,Jd],[0x3333303033333030,Jc,Je,Jb,Ja,Jd],[0x3333330033333300,Jc,Je,Jb,Ja,Jd],[JX,Jc,Je,Jb,Ja,Jd],[0x50f050f050f050f0,Jc,Je,Jb,Ja,Jd],[JH,Jc,Je,Jb,Ja,Jd],[0x5f005f005f005f00,Jc,Je,Jb,Ja,Jd],[Vu,Je,Jb,Ja,Jd],[Vv,Je,Jb,Ja,Jd],[0xa000a000a000a000,Jc,Je,Jb,Ja,Jd],[JU,Jc,Je,JA,Ja,Jd],[JU,Jc,Je,Jb,JD,Ja,Jd],[Kw,Jc,Je,Jb,Ja,Jd],[0xa0aaa0aaa0aaa0aa,Jc,Je,Jb,Ja,Jd],[Jz,Jc,Je,JA,Jb,Jd],[Jz,Jc,Je,JV,Jb,Ja,Jd],[Xz,Jc,Je,Jb,Ja,Jd],[KH,Jc,Je,Jb,Ja,Jd],[KO,Jc,Je,Jb,Ja,Jd],[Jg,Jc,Je,JA,Jb,Ja,Jd],[Vy,Jc,Je,Jb,Ja,Jd],[Vz,Jc,Je,Jb,Ja,Jd],[VB,Je,Jb,Ja,Jd],[Qe,Jc,Je,Jb,Ja,Jd],[Kq,Jc,Je,Jb,Ja,Jd],[Jc,0xc0c0f0f0c0c0f0f0,Je,Jb,Ja,Jd],[Jc,0xc0f0c0f0c0f0c0f0,Je,Jb,Ja,Jd],[Jc,0xcc00ff00cc00ff00,Je,Jb,Ja,Jd],[Jc,Je,0xccccfcfcccccfcfc,Jb,Ja,Jd],[Jc,Je,0xccccffccccccffcc,Jb,Ja,Jd],[Jc,Je,0xccfcccfcccfcccfc,Jb,Ja,Jd],[Jc,Je,0xccffccccccffcccc,Jb,Ja,Jd],[Jc,Je,0xcf00cf00cf00cf00,Jb,Ja,Jd],[Jc,Je,0xcfcccfcccfcccfcc,Jb,Ja,Jd],[Jc,Je,0xcfcfcccccfcfcccc,Jb,Ja,Jd],[Jc,Je,JA,Jb,QB,Ja,Jd],[Jc,Je,JA,Jb,Ja,Jd],[Jc,Je,JA,Jb,Ja,Jd,KK],[Jc,Je,JA,Jb,Ja,Jd,Qk],[Jc,Je,JA,Jk,Jd],[Jc,Je,0xf000f0f0f000f0f0,Jb,Ja,Jd],[Jc,Je,J7,Jb,Ja,Jd],[Jc,Je,0xf050f050f050f050,Jb,Ja,Jd],[Jc,Je,XP,Jb,Ja,Jd],[Jc,Je,JV,Jb,Ja,VQ,Jd],[Jc,Je,JV,Jb,Ja,KK],[Jc,Je,XQ,Jb,Ja,Jd],[Jc,Je,0xf0f05050f0f05050,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 47) (nx := s10_x_6) (decHints s10_P 1061 [0x9b01b02504b7070f,0x42128b235c8b2070,0xcb2cb1ec3b418b12,0x24b21274b210b16b,0x04015b05b052d5b0,0x0d00d13babdc15b1,0x204b010107b016b1,0xf4b2fb4c501b626b,0x8bbb2bb4b98b4211,0xb0103b0240ab0212,0x0202b0327b040101,0xb0104010702620cb,0xb07b07b2b0b051f7,0x53030313031300c7,0x458b534b8b5390f4,0x00bab8b1020453db,0x1f10203203b0108b,0xb015b11c010105b3,0x5b4b02c3c321b800,0x05b0ab04b904041f,0x251b0b024024025b,0x07c8c501b2309b70,0x2123b2021b240102,0x027070727242121b,0x72124217208020d2,0x29c72027276b221f,0xfd49505051505157,0x353d4535b34535b3,0x125b24b15b120247,0xc121201f2b142b12,0xb73179b700b02b2a,0xb731d6dfb72c37c4,0x120e0f1a53bc2b39,0xfc14b12120121b73,0x323ab170512c0f10,0x4b1010211bc0f012,0x7bb1232310b0f8d1,0x101610f2a0b0f5b0,0x239b3bf0f9b71b10,0x1cb9b201b71b7073,0x2b22b00dcb2cc024,0xcc022b10a03b2b01,0x012123b025210402,0x2420526103b10902,0x040210b252120b21,0x05a1a276b45156b1,0x203a10a0b15218d5,0x0100ba60f01fc213,0xb010321b30636024,0xb10232304b0406b4,0x6b0806b04b06b4b0,0x701b5285820206b1,0x1270724b2420b4b2,0xb2024010240b0462,0x029d06b00b10b080,0x01b0250140f01bed,0x9022b23b090209b2,0x2030fa02ada903b2,0x0b0962906b2906b9,0x3033b6b8b2321202,0x103040901048b3b5,0x53b13523b0b5b050,0x1232310151241314,0x0309505104121315,0x302040a20f101632,0x0252724295261016,0x12101242ad0f18b1,0x79bbd536d150731b,0xf71b738431501b9b,0x7174709b1b171b30,0x37bcd000f7b13173,0xc73c38c17675787b,0x57d7b013b130b704,0x8300b07350feb39b,0xcccd03bd0b00b09d,0x0300b08bc50f35d8,0x4b2464646301340b,0x4845852154b256b2,0x9361b63212361b48,0xb142b1bb16ac3643,0xb9bb2b288b38b4d2,0x192927b27b23d49b,0x133b13b12b530313,0x95394303dc952b53,2562269266]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[Jc,Je,XR,Jb,Ja,Jd],[Jc,Je,0xf0f0f000f0f0f000,Jb,Ja,Jd],[Jc,Je,Jb,J8,Ja,Jd],[Jc,Je,Jb,XY,Ja,Jd],[Jc,Je,Jb,QB,Ja,Jd],[Jc,Je,Jb,0xfcfcccccfcfccccc,Ja,Jd],[Jc,Je,Jb,VL,JD,Ja,Jd],[Jc,Je,Jb,JD,Ja,KK],[Jc,Je,Jb,XZ,Ja,Jd],[Jc,Je,Jb,QC,Ja,Jd],[Jc,Je,Jb,X1,Ja,Jd],[Jc,Je,Jb,X2,Ja,Jd],[Jc,Je,Jb,Ja,0xffccccccffcccccc,Jd],[Jc,Je,Jb,Ja,Jk,Jd,KK],[Jc,VH,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 47) (nx := s10_x_6) (decHints s10_P 190 [0x1099c395303bb70f,0x961610301010b030,0x5471581b01058096,0x1b120301b1531b1c,0x5123233bbb4bb131,0x6c5b145bab1ab101,0x4ab9ab5b15b16151,0x1515b310949707db,0x5153b13b15b31505,0xb950309735305ec9,0x212521290c53525a,0x315051ab19812521,0xd722b0b013bab421,0xa0bdda0f0a0f402c,283716420269]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ s10_d_7_1)
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 s10_l_7_1)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 98 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[Jx,Jc,Je,Jb,Ja,Jd],[Kz,Jc,Je,Jb,Ja,Jd],[Jv,Jc,Je,Jb,Ja,Jd],[Kb,Jc,Je,Jb,Ja,Jd],[Ji,Jc,Je,Jb,Ja,Jd],[J0,Jc,Je,Jb,Ja,Jd],[JO,Jc,Je,Jb,Ja,Jd],[Kp,Jc,Je,Jb,Ja,Jd],[JP,Jc,Je,Jb,Ja,Jd],[QU,Jc,Je,Jb,Ja,Jd],[QV,Jc,Je,Jb,Ja,Jd],[KB,Jc,Je,Jb,Ja,Jd],[JU,Jc,Je,Jb,Ja,Jd],[Jz,Jc,Je,Jb,Ja,Jd],[Jg,Jc,Je,Jb,Ja,Jd],[Jc,Je,JA,Jb,Ja,Jd],[Jc,Je,JV,Jb,Ja,Jd],[Jc,Je,Jb,VL,Ja,Jd],[Jc,Je,Jb,JD,Ja,Jd],[Jc,Je,Jb,Ja,VQ,Jd],[Jc,Je,Jb,Ja,Jk,Jd],[Jc,Je,Jb,Ja,Jd,KK],[Jc,Je,Jb,Ja,Jd,KZ],[Jc,Je,Jb,Ja,Jd,K0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 98) (nx := s10_x_7) (decHints s10_P 624 [0x34f96b3f989a984f,0xd2f62f9a920fba4a,0x4c0c183124f9694a,0x83835c913b13b183,0xf989ae2f52f9a984,0xb13b165db1c164a3,0xa64695656c956513,0xc2c6a6a46983f686,0xf6af2f32f6a64c23,0xb00b08c638046991,0x683836867c9c0380,0x463f684a03f22f4a,0x64644dac040b00b0,0x8a8a489e3f868a84,0x23f12f8a8db0bc5d,0x25628ec248991f8a,0x5868dc7d2566b26b,0x468a33f70f4a4656,0x420f8d24b24b273f,0x62fc1a851fe0fa48,0x8a4191914113f261,0x0fa4d19d2132323a,0xb2f08180fc1641f3,0xd505a6a40919041a,0xa2f4849a01520f1a,0xcbd40f41b4ac2f46,0x0606dd0a86c5cdc7,0xa81b46b9096b431f,0xc0ed2323ec2060f3,0x40a11f2808dd2a61,0x061f5a6a40b9090b,0xfa4965050c71f28c,0xa9a21f4601f48474,0x00f1bdd31b42081f,0xc661f535d860f3cc,0xc304f43ffb81f1b2,0x8640fa1f1b56538f,0x1f684d0f93953f43,0xd4a4bb656583838b,0x4a14f43c71fbb836,0x49d1f4adc1fbb383,0x8a8a8a4838310f46,0xbac1e1f898486f3f,0xab4b652d4a4bceda,0xf45654a64f49de1f,0xa6a46945653d48f1,0x6468d1c1f893f616,0x06b00b0a42f66b69,0xb1f68bd02f0f0f8a,0xa1f4a72f9a898468,0x98c3f9d1f7d9c02f,0x882f1212a644ff1f,0x654f984cd8a1212a,0x61010a92f90b0109,0x094968d3f950f6a1]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_8 : 24 = s10_d_8.length := rfl
def s10_d_9 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 24) (nx := s10_x_8) (decHints s10_P 26 [0xfb4d0c3d1c9ca10f,0xcac8cdc7c00f2dbc,0xd6d3c4cec5d2cdbc,443847]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
def s10_x_9 := toC16 s10_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_9 : 1 = s10_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)

def s11_T : Nat := 0x02ea02ea02ea02ea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512]
def s11_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_4 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 0xa8bfc0c0a8bfc0c0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,22,23),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (4294901760,5,[3,1,2,0],true) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (4456516,3,[2,4],false) := mkSlice (w := 2) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (5242960,3,[1,4],false) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(4278255360,6,[0,1,2,4],false),(4294901760,5,[3,1,2,0],true),(2852170240,4,[1,2,4],false),(4456516,3,[2,4],false),(5242960,3,[1,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,s12_s_4,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(3,[]),(2,[]),(0,[(0,1,2)]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,14,15,16,17,18,19,20,21,23,27,29,31],[0,1,2,3,4,5,8,9,10,11,12,13,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,4,8,16,32,256,512,1024,2048,4096,8192,4194304,16777216,33554432,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,6,10,7,9,11,12,4,5,8,13]]
def s12_d_4 : List (List Nat) := [[Xi,Jw,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[0x0c0ccccc0c0ccccc,Jc,Je,Jb,Ja,Jd],[0x3030f0f03030f0f0,Jc,Je,Jb,Ja,Jd],[Xi,Jc,Je,Jb,Ja,Jd],[Jw,KI,Je,Jb,Ja,Jd],[Jc,0xc0c00000c0c00000,Je,Jb,Ja,Jd],[Jc,KI,XN,Jb,Ja,Jd],[Jc,KI,Je,JV,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 11 [0x0000020304104306]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 7 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[Jw,Je,Jb,Ja,Jd],[Jg,Je,Jb,Ja,Jd],[Jc,KI,Je,Jb,Ja,Jd],[Jc,XN,Je,Jb,Ja,Jd],[Jc,Je,JV,Jb,Ja,Jd],[Jc,Je,Jb,JD,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 7) (nx := s12_x_5) (decHints s12_P 53 [0x270121010127032b,0x0512a098201b150a,0x1010942510121826,16912400]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 6 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 6) (nx := s12_x_6) (decHints s12_P 19 [0x0b217201b4316029,753685]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0x0bfc0bfc0bfc0bfc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1285,3,[1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (8738,3,[2,3],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(1285,3,[1,3],false),(8738,3,[2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s13_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 7 [1052690]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0x035a035a035a035a
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (204,3,[0,2],false) := mkSlice (w := 2) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4369,3,[2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(204,3,[0,2],false),(4369,3,[2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,64,256,512]
def s14_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2]]
def s14_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 5 [4114]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 0x88fa88fa88fa88fa
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s15_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x00afbfb000afbfb0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1431655765,6,[3,1,4,2],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (4042322160,4,[4,3,1,0],true) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (52428,3,[0,3,2],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (1114129,3,[2,4],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (33686018,3,[3,4],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (134744072,3,[3,4],false) := mkSlice (w := 3) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(1431655765,6,[3,1,4,2],false),(3435973836,6,[0,2,3,4],false),(4042322160,4,[4,3,1,0],true),(52428,3,[0,3,2],false),(1114129,3,[2,4],false),(33686018,3,[3,4],false),(134744072,3,[3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,s16_s_2,s16_s_3,s16_s_4,s16_s_5,s16_s_6,s16_s_7,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(3,[]),(4,[]),(6,[]),(2,[]),(0,[]),(2,[(1,2,3)]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,7,8,9,10,11,12,13,15,16,17,18,19,21,23],[0,1,2,3,6,14,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,128,256,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608]
def s16_QM : List Nat := [1,2,4,8,64,16384,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 9 9 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4,9,10,11,12,13,14,15,6,8,5,7],[16,17]]
def s16_d_3 : List (List Nat) := [[QQ,J0,Kf,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[QQ,J0,Jc,Je,Jb],[QQ,Kf,Je,Ja,Jd],[J0,Kf,Je,Jk,Jd],[Xb,Kf,Je,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 5 [348246]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[QQ,Jc,Je,Jb,Ja,Jd],[J0,Kf,Je,Jb,Ja,Jd],[J0,Jc,Je,Jb,Jk,Jd],[Xb,Jc,Je,Jb,Ja,Jd],[Kf,Je,Jb,Ja,Jd,K0],[Kf,Je,Ja,Jk,Jd],[Kf,Je,Ja,Jd,KZ],[Jc,Je,Jb,Ja,J3,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 29 [0x1028517702156019,0x0000824020627140]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 8 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[J0,Jc,Je,Jb,Ja,Jd],[JP,Jc,Je,Jb,Ja,Jd],[Kf,Je,Jb,Ja,Jd],[Jc,Je,Jb,Ja,Jk,Jd],[Jc,Je,Jb,Ja,Jd,KZ],[Jc,Je,Jb,Ja,Jd,K0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 8) (nx := s16_x_5) (decHints s16_P 73 [0x317361302010316b,0xa403415b2402b201,0x102104101a26910b,0x1202040120b05237,0x0131202014b91082]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 6 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 6) (nx := s16_x_6) (decHints s16_P 15 [0x901801b3b1b72b0b,23062]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 1 = s16_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 0x8380ffc08380ffc0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,22,23),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1431655765,5,[3,1,2,4],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3435973836,4,[2,0,3,4],false) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (4042322160,4,[1,0,3,4],false) := mkSlice (w := 4) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (2852126720,3,[1,2],true) := mkSlice (w := 25) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(1431655765,5,[3,1,2,4],false),(3435973836,4,[2,0,3,4],false),(4042322160,4,[1,0,3,4],false),(2852126720,3,[1,2],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,s17_s_1,s17_s_2,s17_s_3,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,23,24,25,31],[0,1,2,3,4,5,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,256,512,1024,2048,4096,8192,16384,32768,8388608,16777216,33554432,2147483648]
def s17_QM : List Nat := [1,2,4,8,16,32,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,4,5,3]]
def s17_d_4 : List (List Nat) := [[0x3f003f003f003f00,Jc,Je,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[Jc,KI,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 5 [143380]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 1) (nx := s17_x_5) (decHints s17_P 9 [1378881556]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 1 = s17_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 0x3cc43cc43cc43cc4
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (43690,6,[1,2,3],false) := mkSlice (w := 1) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(43690,6,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_s_0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,6,7,10,11,12,13],[0,1,3,4,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,64,128,1024,2048,4096,8192]
def s18_QM : List Nat := [1,2,8,16,32,256,512,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1]]
def s18_d_6 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 0x3ce83ce83ce83ce8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (21845,6,[1,2,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(21845,6,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_s_0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,6,7,10,11,12,13],[0,1,2,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,64,128,1024,2048,4096,8192]
def s19_QM : List Nat := [1,2,4,16,256,512,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1]]
def s19_d_6 : List (List Nat) := [[Jc,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 1 = s19_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 0x88b0fff088b0fff0
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,22,23),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s20_B s8_B s8_L (by decide +kernel)
def s20_Z : List SliceD := [(4294901760,5,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_s_0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,20,21,23,27,31],[0,1,2,3,16,17,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,8388608,134217728,2147483648]
def s20_QM : List Nat := [1,2,4,8,65536,131072,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1]]
def s20_d_5 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 0x3e3e3e3e3e3e3e3e
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (85,3,[1,2],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(85,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_s_0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32]
def s21_QM : List Nat := [1,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1]]
def s21_d_3 : List (List Nat) := [[Jc,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def stop_T : Nat := 0x5515bb3ffa1ab030
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,0,4),(3,7,15),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,10,[3,2,0,4,5],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[3,0,4,1,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,1,2,5,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[3,1,2,5,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,0,4,1,3],true) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (868082074056920076,7,[3,5,0,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1080880403494997760,7,[1,5,0,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14699973487531969536,7,[2,0,4,5],false) := mkSlice (w := 10) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,6,[4,3,5,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3435973836,6,[3,0,4,2],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,6,[5,1,4,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71776119077928960,6,[5,1,0,2],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (2459565876494606882,6,[3,2,5,4],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,6,[3,2,5,0],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (9838263505978427528,6,[3,2,4,5],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,6,[3,2,0,5],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395255531667456,6,[0,4,2,3],true) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (864704322795998208,6,[0,4,5],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4042322160,5,[1,0,4,3],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (225176545447116,5,[0,3,5,2],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,3,5,2],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,5,1,3],true) := mkSlice (w := 5) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,5,1,3],true) := mkSlice (w := 20) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2449995581255328256,4,[2,4,5],false) := mkSlice (w := 9) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (365072220245,3,[5,2,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (150117696964744,3,[3,5,2],false) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (225176545394688,3,[2,3,0],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919056694140731392,3,[3,5,2],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4919131751843889152,3,[2,3,4],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2228258,3,[2,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3342336,3,[0,2],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (562958543486978,3,[4,5],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (844424930328576,3,[0,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2251834173947912,3,[4,5],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3377699721314304,3,[0,5],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (216172782164115456,3,[0,5],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (576469548530665472,3,[4,5],false) := mkSlice (w := 11) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (864691128656461824,3,[0,5],false) := mkSlice (w := 26) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (864704322594668544,3,[0,4],false) := mkSlice (w := 42) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (13835269161514696704,3,[0,4],false) := mkSlice (w := 46) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,10,[3,2,0,4,5],false),(4294967295,8,[3,0,4,1,2],false),(12297829382473034410,8,[3,1,2,5,4],false),(18446462603027742720,8,[3,1,2,5,0],false),(17361641481138401520,7,[5,0,4,1,3],true),(868082074056920076,7,[3,5,0,4],false),(1080880403494997760,7,[1,5,0,4],false),(14699973487531969536,7,[2,0,4,5],false),(6148914691236517205,6,[4,3,5,2,1],false),(3435973836,6,[3,0,4,2],false),(47851476196393130,6,[5,1,4,2],false),(71776119077928960,6,[5,1,0,2],false),(2459565876494606882,6,[3,2,5,4],false),(3689292520605548544,6,[3,2,5,0],false),(9838263505978427528,6,[3,2,4,5],false),(14757170082422194176,6,[3,2,0,5],false),(14757395255531667456,6,[0,4,2,3],true),(864704322795998208,6,[0,4,5],false),(4042322160,5,[1,0,4,3],true),(225176545447116,5,[0,3,5,2],false),(4919131752989213764,5,[4,3,5,2],false),(11574427654092267680,4,[4,5,1,3],true),(17361376567555522560,4,[0,5,1,3],true),(3422604288,4,[0,2,4],false),(2449995581255328256,4,[2,4,5],false),(365072220245,3,[5,2,1],false),(150117696964744,3,[3,5,2],false),(225176545394688,3,[2,3,0],true),(4919056694140731392,3,[3,5,2],false),(4919131751843889152,3,[2,3,4],true),(2228258,3,[2,4],false),(3342336,3,[0,2],false),(562958543486978,3,[4,5],false),(844424930328576,3,[0,5],false),(2251834173947912,3,[4,5],false),(3377699721314304,3,[0,5],false),(216172782164115456,3,[0,5],false),(576469548530665472,3,[4,5],false),(864691128656461824,3,[0,5],false),(864704322594668544,3,[0,4],false),(13835269161514696704,3,[0,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,stop_s_29,stop_s_30,stop_s_31,stop_s_32,stop_s_33,stop_s_34,stop_s_35,stop_s_36,stop_s_37,stop_s_38,stop_s_39,stop_s_40,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(32,[]),(40,[]),(36,[]),(17,[]),(27,[]),(20,[]),(30,[]),(11,[]),(16,[]),(19,[]),(1,[]),(12,[]),(6,[(0,2,3)]),(18,[]),(29,[]),(4,[]),(25,[]),(37,[]),(2,[]),(39,[]),(3,[]),(23,[]),(35,[]),(3,[(1,2,3)]),(10,[]),(21,[]),(4,[(0,1,2)]),(1,[(0,1,2)]),(2,[(1,2,3)]),(13,[]),(17,[(0,1,2)]),(17,[(0,0,2)]),(6,[(0,2,3),(3,4,1)]),(0,[(0,2,3)]),(9,[]),(22,[]),(3,[(1,3,4)]),(19,[(2,2,3)]),(28,[]),(15,[]),(2,[(3,3,4)]),(3,[(1,2,4)]),(3,[(3,0,2)]),(6,[(0,1,3),(0,4,2)]),(3,[(3,3,4)]),(5,[(0,2,3)]),(4,[(0,1,2),(3,5,3)]),(2,[(1,3,4)]),(3,[(3,0,2),(1,2,3)]),(2,[(3,0,2)]),(2,[(3,2,4)]),(0,[(0,2,3),(1,5,1)]),(6,[(0,1,3),(3,4,2)]),(6,[(0,1,2),(3,4,3)]),(2,[(3,0,2),(1,2,3)]),(7,[(0,1,2)]),(2,[(1,2,4)]),(0,[(0,2,3),(1,1,4)]),(3,[(3,2,4)]),(0,[(0,2,3),(1,5,4)]),(6,[(0,2,3),(0,1,3)]),(14,[]),(6,[(0,2,3),(0,1,2)]),(34,[]),(1,[(3,0,4)]),(0,[(0,0,3)]),(0,[(3,1,3),(3,5,0)]),(0,[(0,0,2)]),(0,[(3,1,2),(3,5,0)]),(0,[(3,1,3)]),(0,[(2,3,4)]),(2,[(1,2,3),(2,5,4)]),(0,[(1,1,4)]),(0,[(2,2,4)]),(0,[(3,1,2)]),(0,[]),(0,[(1,1,4),(0,5,0)]),(0,[(2,0,4)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(1,1,4),(0,5,3)]),(3,[(3,3,4),(1,2,3)]),(1,[(0,2,4)]),(0,[(1,1,4),(0,5,2)]),(1,[(0,1,4)]),(33,[]),(0,[(0,2,3),(1,5,4),(3,1,6)]),(8,[(2,2,3)]),(24,[]),(0,[(0,2,4),(1,1,4)]),(3,[(3,0,2),(1,2,3),(2,6,4)]),(3,[(3,0,2),(1,2,4)]),(0,[(0,2,3),(1,1,4),(3,5,6)]),(0,[(0,3,4),(1,1,4)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,3),(3,5,2)]),(0,[(3,1,4)]),(3,[(3,3,4),(1,2,3),(2,6,4)]),(0,[(2,2,4),(3,5,3)]),(0,[(2,3,4),(3,5,2)]),(1,[(3,0,4),(0,1,2)]),(1,[(0,0,4)]),(3,[(1,2,3),(2,5,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,0,4),(1,5,1)]),(3,[(3,0,2),(1,3,4)]),(0,[(0,2,4),(1,5,1)]),(0,[(3,0,1),(0,2,3),(1,1,4),(3,6,7)]),(3,[(3,3,4),(3,0,2)]),(3,[(3,3,4),(3,0,2),(1,2,3)]),(3,[(1,2,4),(2,5,3)]),(2,[(3,3,4),(3,0,2),(1,2,3),(2,7,4)]),(2,[(3,2,4),(1,5,3)]),(2,[(3,0,2),(1,2,4),(2,6,3)]),(1,[(0,3,4)]),(1,[(0,1,2),(3,5,4)]),(38,[]),(26,[]),(1,[(3,0,4),(0,1,2),(3,6,4)]),(0,[(0,2,3),(1,2,3),(1,1,4)]),(0,[(0,2,3),(0,0,3)]),(0,[(2,2,3),(1,1,4)]),(0,[(0,0,4)]),(0,[(0,2,3),(0,5,0)]),(0,[(3,2,3),(1,1,4)]),(0,[(0,0,2),(0,2,3)]),(2,[(3,3,4),(1,2,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(3,1,3),(0,5,2)]),(0,[(1,0,1),(0,2,3),(1,1,4),(3,6,7)]),(7,[(0,1,2),(1,0,3)]),(0,[(0,2,3),(1,2,3),(1,5,4),(3,1,7)]),(0,[(0,2,3),(1,2,3),(1,1,4),(0,6,7)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(1,2,3),(1,5,4)]),(0,[(0,2,3),(3,5,0)]),(0,[(0,2,3),(1,5,1),(1,2,3)]),(0,[(2,0,4),(0,2,3)]),(0,[(0,2,3),(0,0,4),(1,6,1)]),(0,[(0,2,3),(1,1,4),(0,6,0)]),(2,[(3,0,2),(1,2,3),(2,6,4)]),(2,[(3,0,2),(1,2,4)]),(0,[(1,2,3),(1,1,4)]),(0,[(3,3,4)]),(0,[(2,0,4),(3,5,3)]),(0,[(0,3,4),(3,5,0)]),(0,[(1,3,4)]),(0,[(3,2,4)]),(0,[(1,2,4)]),(0,[(0,2,4),(3,5,0)]),(0,[(3,2,3),(1,1,4),(3,5,6)]),(0,[(2,2,3),(1,1,4),(0,6,3)]),(0,[(2,2,3),(1,1,4),(3,5,6)]),(0,[(1,1,4),(1,2,3),(0,6,5)]),(0,[(3,2,3),(1,1,4),(0,6,2)]),(1,[(0,1,2),(0,2,4)]),(0,[(0,2,3),(1,2,3),(3,1,4),(1,7,5)]),(0,[(3,1,4),(0,2,3),(1,2,3),(3,6,7)]),(0,[(0,2,3),(1,2,3),(3,5,4)]),(0,[(0,2,3),(1,5,4),(1,2,3),(0,7,0)]),(0,[(1,1,4),(0,2,4),(3,6,3)]),(0,[(2,0,3),(0,2,3),(1,6,4)]),(0,[(0,2,3),(3,5,0),(1,5,4)]),(0,[(1,2,3),(0,2,3),(3,6,4),(1,6,1)]),(0,[(0,2,3),(3,5,1),(3,5,4)]),(0,[(0,2,3),(3,5,4),(1,5,1)]),(0,[(2,0,3),(0,2,3)]),(0,[(3,1,4),(0,2,3)]),(0,[(0,2,3),(3,1,4),(1,6,5)]),(0,[(0,2,3),(1,2,3),(0,6,0)]),(0,[(3,1,4),(0,2,3),(1,2,3)]),(0,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,2,3),(3,5,4)]),(0,[(0,2,3),(1,5,1),(1,0,1)]),(0,[(0,2,3),(0,0,4)]),(0,[(2,0,1),(0,2,3)]),(0,[(1,1,4),(0,3,4),(3,6,2)]),(2,[(3,3,4),(1,2,3),(2,6,4)]),(0,[(2,0,2)]),(0,[(2,0,2),(0,2,3)]),(0,[(2,0,2),(0,2,3),(1,6,4)]),(0,[(2,0,4),(3,5,2)]),(0,[(0,0,2),(3,5,3)]),(0,[(0,2,3),(0,5,0),(1,6,1)]),(0,[(0,0,3),(3,5,2)]),(0,[(2,0,3)]),(0,[(3,1,3),(0,5,2),(3,6,0)]),(0,[(1,1,2)]),(1,[(0,1,4),(0,1,2)]),(1,[(0,2,4),(3,5,1)]),(1,[(0,2,4),(0,5,1)]),(1,[(0,1,4),(3,5,2)]),(0,[(1,1,3)]),(0,[(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,12,13,15,17,19,20,25,27,28,29,30,31,32,33,34,35,36,37,40,41,43,44,45,47,48,50,52,56,58,60,62],[0,1,2,3,6,7,8,9,10,11,14,16,18,21,22,23,24,26,38,39,42,46,49,51,53,54,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,4096,8192,32768,131072,524288,1048576,33554432,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,1125899906842624,4503599627370496,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,64,128,256,512,1024,2048,16384,65536,262144,2097152,4194304,8388608,16777216,67108864,274877906944,549755813888,4398046511104,70368744177664,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 196 196 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,5,6,7,4,8,9,10,14,13,23,16,11],[15,18,25,17,12,20,22,21,28,26,32,19,27,31,24,30],[29,36,41,39,45,56,64,46,86,59,33,37,51,89,38,118],[35,48,85,42,83,65,44,47,53,54,43,57,49,196,34,40],[117,197,103,82,199,50,855,55,201,204,222,198,200,72,102,202],[205,206,213,214,216,226,116,203,207,215,219,220,233,253,257,69],[208,209,210,211,212,217,223,224,230,252,61,218,221,225,228,229],[231,278,280,284,331,402,52,60,67,88,132,227,236,237,254,263],[264,266,267,268,272,296,303,352,353,377,388,410,419,63,101,234],[235,248,256,265,269,271,276,279,295,297,298,306,307,314,317,350],[351,355,368,378,387,395,401,403,411,413,667,1213,58,62,77,115],[232,238,241,244,247,249,251,255,260,270,274,275,281,282,283,285],[286,291,292,293,294,308,315,316,318,320,329,330,333,334,339,345],[346,354,356,365,369,375,376,385,389,390,400,407,408,412,68,81],[84,93,96,240,242,245,246,258,259,261,262,273,277,287,288,289],[290,299,300,301,302,304,312,319,321,323,326,332,335,338,341,347],[348,357,358,360,362,363,364,366,367,370,374]]
def stop_d_4 : List (List Nat) := [[Ju,J5,Js,Jb,Ja],[Ju,Js,Je,JN,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [118354447]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 2 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Ju,Jv,Ji,Js,Jc,Je],[Ju,J5,Jg,Jb,Ja,Jh],[Ju,Ji,Jy,Js,Je,Jd],[Ju,Ji,Js,Je,Ja,Jl],[Ju,Js,Je,Jb,JN,Ja],[Ju,Js,Je,Ja,Jk,Jl],[Ju,Jg,Je,JN,Jk,Jh],[JZ,J5,Jg,Jb,Ja,Jf],[JZ,Jg,Je,JN,Jk,Jf],[JQ,Ji,Js,Je,Ja,Jd],[JQ,Js,Je,Ja,Jk,Jd],[QN,Ji,Jg,Jc,Je,Jh],[J5,KT,Jg,Jb,Jf,Jp],[J5,JW,Jg,Jb,Ja,Jf],[J5,Js,Jg,Jb,Ja,Jf],[J5,Jg,Jb,Kr,Ja,Jf],[J5,Jg,Jb,Ja,Jf,K1],[J5,Jg,Jb,Ja,Jf,Kt],[J5,Jg,Jm,Ja,Jf,Jh],[Ji,QY,Jg,Je,Jd,Jh],[Ji,JR,Js,Jc,Je,Ja],[Ji,Jg,Je,Ja,K6,Jh],[K4,Jj,Jc,Ja,Jd,Jh],[K4,Jg,Je,Ja,Jl,Jh],[0x5505ff0faa0a0000,Jc,Je,Jb,Ja,Jd],[0x5505ff0faafa00f0,Jc,Je,Jb,Ja,Jd],[JR,Js,Jc,Je,Ja,Jk],[Js,Jg,Je,JN,Jk,Jf],[Js,Jc,Va,Je,Ja,Jd],[Jg,XE,Jb,Ja,Jf,Jp],[Jg,Je,Ja,Jk,K6,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 2) (nx := stop_x_4) (decHints stop_P 27 [0x0df20f2b070df01f,0x060f160f60f20f07,0x20f2b0270dfe60df,0x0b50df60f13032b0,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 31 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[Ju,Jv,Ji,Jg,Jc,Je,Jh],[Ju,Jv,Js,Jc,Je,Jb,Ja],[Ju,J5,Jg,Jb,Ja,Jf],[Ju,Ji,Jj,Jc,Ja,Jd,Jh],[Ju,Ji,Jy,Jg,Je,Jd,Jh],[Ju,Ji,JH,Jc,Je,Jd,Jh],[Ju,Ji,Js,Jc,Je,Ja,Jd],[Ju,Ji,Jg,Je,Ja,Jl,Jh],[Ju,Jj,Jc,Ja,Jk,Jd,Jh],[Ju,Jy,Js,Je,Jb,Ja,Jd],[Ju,KF,Jc,Je,Ja,Jd,Jh],[Ju,Js,Jc,Je,Ja,Jk,Jd],[Ju,Js,Je,Jb,Ja,Jl],[Ju,Jg,Jc,Kk,Ja,Jd,Jh],[Ju,Jg,Je,Jb,JN,Ja,Jh],[Ju,Jg,Je,Jb,JN,Jk,Jf],[Ju,Jg,Je,Ja,Jk,Jl,Jh],[Ju,Jc,JK,Je,Ja,Jd,Jh],[Jq,Ji,Js,Jc,Je,Ja,Jd],[Jq,Js,Jc,Je,Ja,Jk,Jd],[Jq,Jc,JK,Je,Ja,Jd,Jh],[Vm,Xs,Jc,Je,Jb,Ja,Jd],[Vm,Jc,JK,Je,Ja,Jd,Jh],[JZ,Jv,Ji,Jg,Jc,Je,Jf],[JZ,Ji,Jj,Jc,Ja,Jd,Jf],[JZ,Ji,Jy,Jg,Je,Jd,Jf],[JZ,Ji,JH,Jc,Je,Jd,Jf],[JZ,Ji,Jg,Je,Ja,Jl,Jf],[JZ,Jj,Jc,Ja,Jk,Jd,Jf],[JZ,Jg,Je,Jb,JN,Ja,Jf],[JZ,Jg,Je,Ja,Jk,Jl,Jf],[Jr,Ji,Js,Jc,Je,Ja,Jd],[Jr,Js,Jc,Je,Ja,Jk,Jd],[Jr,Jc,JK,Je,Ja,Jd,Jh],[JQ,Ji,Jg,Je,Ja,Jd,Jh],[JQ,Ji,JB,Je,Ja,Jd,Jh],[JQ,Js,Je,Jb,Ja,Jd],[JQ,Jg,Je,Ja,Jk,Jd,Jh],[Jv,Ji,Js,Jg,Jc,Je,Jf],[Jv,Ji,Jg,JB,Je,Jf,Jh],[Jv,Ji,Jg,Jc,Je,Kr,Jf],[Jv,Ji,Jg,Jc,Je,Jf,Kt],[QN,Ji,Jg,Jc,Je,Jb,Jf],[QN,Jg,Jc,Je,Jb,Ja,Jh],[QO,Ji,Jc,Je,Jd,Jh],[J4,Ji,J6,Jg,Je,Ja,Jf],[J4,Jc,JK,Je,Ja,Jf,Jh],[0x005500ff00aa0000,KG,Jc,Je,Jb,Ja,Jd],[J5,KE,Jg,Jb,Ja,Jf],[J5,Jg,Jb,Jm,Ja,Jf],[J5,Jg,Jb,Ja,Jf,Jp],[J5,Jg,Jb,Ja,Jf,Jh],[JL,JW,Jg,Jc,Jb,Ja,Jf],[JL,Jg,JB,Jb,Ja,Jf],[Ji,QW,Js,Jc,Ja,Jd,Jf],[Ji,Jj,Js,Jc,Ja,Jd,Jf],[Ji,Jj,Jc,Kr,Ja,Jd,Jf],[Ji,Jj,Jc,Ja,Jd,Jf,Kt],[Ji,Jy,Js,Jg,Je,Jd,Jf],[Ji,Jy,Jg,Je,Kr,Jd,Jf],[Ji,Jy,Jg,Je,JC,Jf,Jh],[Ji,Jy,Jg,Je,Jd,Jf,Kt],[Ji,QY,Jg,Je,Jb,Jd,Jf],[Ji,QZ,Jc,Je,Jd,Jh],[Ji,Xq,Js,Jc,Je,Jd,Jf],[Ji,JH,Js,Jc,Je,Jd,Jf],[Ji,JH,Jc,Je,Kr,Jd,Jf],[Ji,JH,Jc,Je,Jd,Jf,Kt],[Ji,JR,Jg,Jc,Je,Ja,Jh],[Ji,JR,Jc,Je,Ja,JC,Jh],[Ji,JF,Jg,Je,Jm,Ja,Jf],[Ji,JF,Jg,Je,Ja,Jf,Jh],[Ji,Js,JT,Jc,Je,Ja,Jd],[Ji,Js,Jg,Je,Ja,Jl,Jf],[Ji,Js,Jn,Jc,Je,Ja,Jd],[Ji,Js,Jc,JE,Ja,Jd,Jf],[Ji,Js,Jc,Je,Jt,Jd,Jf],[Ji,Js,Jc,Je,Ja,Jo,Jd],[Ji,KG,Jc,Je,Jb,Ja,Jd],[Ji,Jg,Jc,Je,Km,Jf,Jh],[Ji,Jg,Kj,Je,Jd,Jf,Jh],[Ji,Jg,Je,Jb,Ja,K6,Jf],[Ji,Jg,Je,Kr,Ja,Jl,Jf],[Ji,Jg,Je,Ja,Kn,Jf,Jh],[Ji,Jg,Je,Ja,Jl,Jf,Kt],[Ji,Jn,Jc,Je,Jd,Km,Jh],[Ji,Jc,Q9,Je,Jd,Jh],[Ji,Jc,Qs,Je,Jd,Jf,Jh],[Ji,Jc,Kj,Je,Jo,Jd,Jh],[Ji,Jc,Qu,Ja,Jd,Jf,Jh],[Ji,Jc,Je,Jd,Vj,Jh],[K4,Jj,Jc,Jb,Ja,Jd,Jf],[K4,JY,Jc,Je,Jb,Ja,Jd],[K4,Jg,Jc,Je,Ja,Jd,Jh],[K4,Jg,Je,Jb,Ja,Jl,Jf],[V9,Jg,Jc,Je,Ja,Jd,Jh],[KT,KG,Jc,Je,Jb,Ja,Jd],[KT,Jg,Je,Jb,JN,Jf,Jp],[JG,Jj,Jc,Jm,Jd,Jf],[JG,JF,Jg,Je,Jb,Jf],[JG,Jg,Je,Jb,Kn,Jf],[JG,Jg,Je,Jm,Jl,Jf],[JG,Jc,Qu,Jb,Jd,Jf],[0x05050f0f0a0a0000,KG,Jc,Je,Jb,Ja,Jd],[JI,JF,Jg,Je,Jb,Ja,Yj],[JI,Jg,Je,Jb,Ja,K6],[0x0f0f0f0f05050a0a,JF,Jg,Je,Jb,Ja,Jf],[JW,Jj,JX,Jc,Ja,Jd,Jf],[JW,Jj,Jg,Jb,Ja,Jl,Jf],[JW,JM,Jg,Jb,Ja,Jd,Jf],[JW,Qb,Jc,Jb,Ja,Jd,Jf],[JW,JX,Jg,Je,Ja,Jl,Jf],[JW,JF,Jg,Je,Jb,Ja,Jf],[JW,KG,Jc,Je,Jb,Ja,Jd],[JW,Jg,Je,Jb,JN,Ja,Jf],[QW,Js,Jc,Ja,Jk,Jd,Jf],[Jj,Js,Jc,Ja,Jk,Jd,Jf],[Jj,Jg,Jb,Ja,Kn,Jf],[Jj,Jc,JK,Ja,Jd,Jf,Jh],[Jj,Jc,Jb,Ja,QF,Jd,Jf],[Jj,Jc,VK,Jm,Ja,Jd,Jf],[Jj,Jc,Jm,Ja,Jd,JJ],[JM,Jg,Jb,Ja,JC,Jf],[Xn,Jg,VA,Je,Jb,Ja,Jf],[JX,Jg,Je,Ja,Kn,Jf],[0x5050f0f0a0a00000,KG,Jc,Je,Jb,Ja,Jd],[QY,Jg,Je,Jb,Ja,Jd,Jh],[Xp,Jg,KW,Je,Jb,Ja,Jf],[Xp,Jg,Je,Jb,Ja,Jf],[JH,Jc,Je,Jb,QF,Jd,Jf],[JH,Jc,Je,Jm,Jd,JJ],[Xr,Jg,JK,Je,Jb,Ja,Jf],[Xr,Jg,Je,Jb,Ja,Jf],[KF,JT,Jc,Je,Ja,Jd,Jh],[JR,Js,Jc,Je,Jb,Ja],[JR,Jg,Jc,Je,Ja,Jk,Jh],[J6,JK,Je,Ja,Jd,Jf,Jh],[Xt,Xy,Jg,Je,Jb,Ja,Jf],[0x5555aaaa5050a0a0,Jg,Je,Jb,Ja,Jf],[JF,Jg,VA,Je,Jb,Ja,Jh],[JF,Jg,JK,Je,Jb,Ja,Jf],[JF,Jg,KW,Je,Jb,Ja,Jf],[JF,Jg,Qt,Je,Jb,Ja],[JF,Jg,Qf,Je,Jb,Ja,Jf],[JF,Jg,0xafaf5f5f00000000,Je,Jb,Ja],[JF,Jg,Je,Jb,0xf0f0f0f0f5f5fafa,Ja,Jf],[JF,Jg,Je,Jb,0xf5f5fafaf0f0f0f0,Ja,Jf],[JF,Jg,Je,Jb,Qi,Ja,Jf],[JF,Jg,Je,Jb,0xfafaf5f5f0f0f0f0,Ja,Jf],[JF,Jg,Je,Jb,Ja,KR],[JF,Jg,Je,Jb,Ja,JJ],[JF,Jg,Je,Jb,Ja,0xffffffff5050a0a0],[JF,Jg,Je,Jb,Ja,Ka],[JF,Jg,Je,Jb,0xff05ff0aff05ff0a,Jf],[JF,Jg,Je,Jm,Ja,Jk,Jf],[JF,Jg,Je,Ja,Jk,Jf,Jh],[Xu,Jg,Je,Jb,Ja,Jh],[Js,JT,Jc,Je,Ja,Jk,Jd],[Js,Jg,Je,Jb,JN,Ja,Jf],[Js,Jg,Je,Ja,Jk,Jl,Jf],[Js,Jn,Jc,Je,Ja,Jk,Jd],[Js,Jc,Je,Ja,Jk,Jo,Jd],[KG,Jc,Je,Qv,Jb,Ja,Jd],[KG,Jc,Je,Jb,Ja,Jk,Jd],[0x55f5aafa55f5aafa,Jg,Je,Jb,Ja,Jf],[0x55ffaaff5555aaaa,Jg,Je,Jb,Ja,Jf],[0x5a5af0f000000000,Qp,Jc,Je,Ja,Jd,Jf],[Qp,0xa5a50f0f00000000,Jc,Je,Ja,Jd,Jf],[Qp,Jc,Je,Qz,Ja,Jd,Jf],[JT,Jc,JK,Je,Ja,Jd,Jh],[JT,Jc,Je,Jb,Ja,QF,Jd],[Jg,0xaaaa5555a0a05050,Je,Jb,Ja,Jf],[Jg,JB,Je,Jb,Ja,Km,Jf],[Jg,Jc,Va,Je,Ja,Jd,Jh],[Jg,Jc,Je,Jm,Ja,Km,Jf],[Jg,Jc,0xeeeaccc0eaeac0c0,Ja,Ks,Jd,Jf],[Jg,XE,Jb,Ja,Jf],[Jg,JK,Je,Ja,Jl,Jf,Jh],[Jg,KW,Je,Jb,JN,Jf],[Jg,Kj,Je,Jb,Ja,JC,Jf],[Jg,Kj,Je,Jm,Ja,Jd,Jf],[Jg,JE,Jb,Ja,Kn,Jf],[Jg,Je,Jb,Kr,JN,Ja,Jf],[Jg,Je,Jb,0xf5f5aaaaf0f0a0a0,Ja,Jf],[Jg,Je,Jb,JN,Ja,Jf,K1],[Jg,Je,Jb,JN,Ja,Jf,Kt],[Jg,Je,Jb,JN,Kg,Jf,Jp],[Jg,Je,Jb,JN,Jk,Jf,Jp],[Jg,Je,Jb,0xff00aa00ff55aaaa,Ja,Jf,Jp],[Jg,Je,Jb,Jt,Kn,Jf],[Jg,Je,Jb,Ja,Vf,Jf,Jp],[Jg,Je,Jb,Ja,QF,Jl,Jf],[Jg,Je,Jb,Ja,X8,Jf,Jp],[Jg,Je,Jb,Ja,Vh,Jf,Jp],[Jg,Je,Jb,Ja,Jk,K6,Jf],[Jg,Je,Jb,Ja,Ye,Jf],[Jg,Je,Jb,Ja,Ye,Ka],[Jg,Je,Jb,Ja,K6,Jh],[Jg,Je,Jb,Ja,0xffffaaaafafaa0a0,Jf],[Jg,Je,VK,Jm,Ja,Jl,Jf],[Jg,Je,Jm,JN,Ja,Jf,Jh],[Jg,Je,Jm,JN,Jk,Jf],[Jg,Je,Jm,Ja,Vf,Jf],[Jg,Je,Jm,Ja,Vh,Jf],[Jg,Je,Jm,Ja,Kn,Jf],[Jg,Je,Jm,Ja,Jl,JJ],[Jg,Je,JN,Jk,Jf,Jh],[Jn,Jc,JK,Je,Ja,Jd,Jh],[JB,JK,Je,Ja,Jd,Jf,Jh],[Jc,VE,JK,Je,Ja,Jd,Jh],[Jc,VE,Je,Jb,Ja,Jd,Yk],[Jc,Va,Je,Jb,Ja,Jd,Jp],[Jc,JK,JE,Ja,Jd,Jf,Jh],[Jc,JK,Je,Qg,Ja,Jd,Jf],[Jc,JK,Je,KJ,Ja,Jd,Jf],[Jc,JK,Je,Kl,Ja,Jd,Jf],[Jc,JK,Je,Jt,Jd,Jf,Jh],[Jc,JK,Je,Ja,Jo,Jd,Jh],[Jc,JK,Je,Ja,JC,Jf,Jh],[Jc,JK,Je,Ja,Jd,Ko,Jf],[Jc,Qs,Je,Jm,Ja,Jd,Jf],[Jc,0xbbbb333310103030,Jb,Ja,Jd,Ka],[Jc,Qu,Jb,Jt,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 31) (nx := stop_x_5) (decHints stop_P 417 [0x20fe60df10d1f04f,0xf8b02b8b20f260df,0xb03f60f08b08b382,0xb01fe60df16e1f1b,0xf1f20f90f01f0b1b,0x01bbe60df90f1a2f,0xd0f0b00b01f260df,0x11f90fd0f4260df4,0x0f11f6b0260260df,0x0df41f013eb041f6,0xfbb41f0d0fa1f1d6,0x1f03270df13fe80d,0x651fb50dfe0fe0fc,0xb50df061f51f61f4,0x212d1fd1feb20f1b,0x092f8b138b12b201,0xf081f18b18b12b8b,0xf71f308b23fc1f71,0x1f2b02b8b352f062,0x30172f71f8b60f08,0xfeb01f1b50df0414,0xdf2b0770df22b2e1,0x0148c91f00b41770,0x0df90f91f51f1c2f,0x602f451f2b91f1b5,0x0eb48ba2f048b8c0,0x0bb030bb1010eb2b,0x8b0f1f03f2403f2b,0x36b434352f1f1f2b,0x162feb403d43d434,0x8be1f36beb405b04,0x1ff0f41028b16b14,0x8b06b18b3eb0f0f9,0x6b4141406b2b046b,0x32bf0f61f1404013,0x2fd0fb2f72f11f30,0x36b8c046561ff0fb,0xf0b0bb0bb0402f12,0x2b023f8b2b0260c2,0x8beb82f0420eb06b,0x3030eb6b71f392f0,0x2d08b31a60df1eb0,0x1f41418b1a1f4030,0x130381f0eb40a2fa,0x6bc50df1e0feb16b,0x141416b416b138b1,0xeb0b2feb41f0136b,0xb02f13f1013010f1,82176]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 223 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[QK,JL,Jc,Jb,Ja,Jd,Jf],[QL,JM,Jc,Jb,Ja,Jd,Jf],[1431677610,JF,Jg,Je,Jb,Ja,Jf],[Ju,Jv,Ji,Jg,Jc,Je,Jb,Jf],[Ju,Jv,Jg,Jc,Je,Jb,Ja,Jh],[Ju,Ji,Jj,Jc,Jb,Ja,Jd,Jf],[Ju,Ji,Jy,Jg,Je,Jb,Jd,Jf],[Ju,Ji,JH,Jc,Je,Jb,Jd,Jf],[Ju,Ji,JY,Jc,Je,Jb,Ja,Jd],[Ju,Ji,Jg,Jc,Je,Ja,Jd,Jh],[Ju,Ji,Jg,Je,Jb,Ja,Jl,Jf],[Ju,JI,Jj,Jc,Jb,Ja,Jd],[Ju,JI,Jg,Je,Jb,Ja,Jl],[Ju,Jj,Jc,Jb,Ja,Jk,Jd,Jf],[Ju,Jj,Jc,Jb,Ja,Jd,Jh],[Ju,Jy,Jg,Je,Jb,Ja,Jd,Jh],[Ju,JH,Jc,Je,Jb,Ja,Jd,Jh],[Ju,KF,Jc,Je,Jb,Ja,Jd,Jf],[Ju,JY,Jc,Je,Jb,Ja,Jk,Jd],[Ju,Js,Jc,Je,Jb,Ja,Jd],[Ju,Jg,Jc,Kk,Jb,Ja,Jd,Jf],[Ju,Jg,Jc,Je,Ja,Jk,Jd,Jh],[Ju,Jg,Je,Jb,JN,Ja,Jf],[Ju,Jg,Je,Jb,Ja,Jk,Jl,Jf],[Ju,Jg,Je,Jb,Ja,Jl,Jh],[Ju,Jc,JK,Je,Jb,Ja,Jd,Jf],[Jq,Jx,Ji,Jc,Je,Ja,Jd,Jh],[Jq,Jx,Jc,Je,Ja,Jk,Jd,Jh],[Jq,Jv,Ji,Jc,Je,Jd,Jh],[Jq,JL,Jc,Jb,Ja,Jd,Jh],[Jq,Ji,Jg,Jc,Je,Ja,Jd,Jh],[Jq,V7,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jj,Jc,Jb,Ja,Jd,Jh],[Jq,JM,Jc,Jb,Ja,Jd,Jh],[Jq,Js,Jc,Je,Jb,Ja,Jd],[Jq,Jg,Jc,Je,Ja,Jk,Jd,Jh],[Jq,Jc,JK,Je,Jb,Ja,Jd,Jf],[Jq,Jc,Kk,Ja,Jd,Jh],[Jq,Jc,Je,Jb,Ja,Jd,KY],[Vm,Jc,JK,Je,Jb,Ja,Jd,Jf],[Ku,Jj,Jc,Jm,Ja,Jd,Jf],[Ku,JF,Jg,Je,Jb,Ja,Jf],[Ku,Jg,Je,Jm,Ja,Jl,Jf],[JZ,Jv,Jg,Jc,Je,Jb,Ja,Jf],[JZ,Ji,Jg,Jc,Je,Ja,Jd,Jf],[JZ,Jj,Jc,Jb,Jm,Ja,Jd,Jf],[JZ,Jj,Jc,Jb,Ja,Jd,Jf],[JZ,Jy,Jg,Je,Jb,Ja,Jd,Jf],[JZ,JH,Jc,Je,Jb,Ja,Jd,Jf],[JZ,Jg,Jc,Je,Ja,Jk,Jd,Jf],[JZ,Jg,Je,Jb,Jm,Ja,Jl,Jf],[JZ,Jg,Je,Jb,Ja,Jl,Jf],[Ke,Jj,Jc,Jb,Kg,Jd,Jf],[Vn,Jj,Jc,Jb,Ja,Jd,Jf],[Vn,Jg,Je,Jb,Ja,Jl,Jf],[Jr,JL,Jc,Jb,Ja,Jd,Jh],[Jr,Ji,Jy,Jc,Je,Jd,Jh],[Jr,Ji,Jw,Jc,Je,Ja,Jd,Jh],[Jr,Ji,Jg,Jc,Je,Ja,Jd,Jh],[Jr,Jj,Jc,Jb,Ja,Jd,Jh],[Jr,JM,Jc,Jb,Ja,Jd,Jh],[Jr,Jw,Jc,Je,Ja,Jk,Jd,Jh],[Jr,Js,Jc,Je,Jb,Ja,Jd],[Jr,Xw,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jg,Jc,Je,Ja,Jk,Jd,Jh],[Jr,Jc,KV,Je,Jb,Ja,Jd],[Jr,Jc,JK,Je,Jb,Ja,Jd,Jf],[Jr,Jc,Kk,Ja,Jd,Jh],[Jx,JL,Jc,Jb,Ja,Jf,Jh],[Jx,Ji,Jc,Je,Ja,JC,Jf,Jh],[Jx,JG,Jc,Je,Jb,JC,Jf],[Jx,JR,Jc,Je,Jb,Ja,Jh],[Jx,Jc,JE,Jb,Ja,JC,Jf],[Jx,Jc,Je,Jb,Jt,JC,Jf],[Jx,Jc,Je,Jb,Ja,Kd,Jh],[KL,Ji,Jc,Je,Ja,Jd,Jf,Jh],[KL,JG,Jc,Je,Jb,Jd,Jf],[KL,J6,Je,Jb,Ja,Jd,Jf],[KL,Jc,JE,Jb,Ja,Jd,Jf],[KL,Jc,Je,Jb,JS,Ja,Jd,Jh],[KL,Jc,Je,Jb,Jt,Jd,Jf],[0x0000aaaaaa0aaaaa,Jc,Je,Jb,Ja,Jd,JJ],[JQ,Ji,Jg,Je,Jb,Ja,Jd,Jf],[JQ,Ji,Jc,Je,Ja,Jd,Jh],[JQ,JG,Jc,Je,Jb,Jd,Jh],[JQ,Jw,Je,Jb,Ja,Jd,Jh],[JQ,J6,Je,Jb,Ja,Jd,Jh],[JQ,Jg,Je,Jb,Ja,Jk,Jd,Jf],[JQ,Jg,Je,Jb,Ja,Jd,Jh],[JQ,JB,Je,Jb,Ja,Jd,Jh],[JQ,Jc,JE,Jb,Ja,Jd,Jh],[JQ,Jc,Je,Jb,Jt,Jd,Jh],[JQ,Jc,Je,Jb,Ja,JC,Jd,Jh],[JQ,Jc,Je,Jb,Ja,Jd,JJ],[JQ,Jc,Je,Jb,Ja,Jd,K8],[JQ,Jc,Je,Jb,J3,Jd,Jf],[JQ,Jc,Je,Ja,Jk,Jd,Jh],[Jv,Ji,Jg,Jc,Je,Jb,Jf,Jp],[Jv,Ji,Jg,Jc,Je,Jm,Jf],[Jv,Ji,Jg,Jc,Je,Jf,Jh],[Jv,Ji,Jn,Jc,Je,Jd,Jh],[Jv,Ji,JB,Jc,Je,Jd,Jf,Jh],[Jv,Ji,Jc,JE,Jd,Jf,Jh],[Jv,Ji,Jc,Je,Kl,Jd,Jf],[Jv,JW,Jg,Jc,Je,Jb,Ja,Jf],[Jv,Js,Jg,Jc,Je,Jb,Ja,Jf],[Jv,Jg,JB,Je,Jb,Ja,Jf],[Jv,Jg,JB,Je,Jb,Ja,Jf,Jh],[Jv,Jg,Jc,Je,Jb,Kr,Ja,Jf],[Jv,Jg,Jc,Je,Jb,Ja,Jf,K1],[Jv,Jg,Jc,Je,Jb,Ja,Jf,Kt],[Jv,Jg,Jc,Je,Jm,Ja,Jf,Jh],[Jv,Jc,VF,Je,Jb,Jd,Jf],[0x0000ff000a0aff0a,Jc,Je,Jb,Ja,Jd,Jf],[Vo,Ji,Jc,Je,Jd,Jf,Jh],[QN,Jg,Jc,Je,Jb,Ja,Jf],[QO,Ji,Jc,Je,Jb,Jd,Jf],[QO,Jc,Je,Jb,Ja,Jd,Jh],[QP,Ji,Jc,Je,Jd,Jh],[J4,Ji,J6,Jc,Je,Ja,Jd,Jf],[J4,Ji,Jg,Jc,Je,Ja,Jf,Jh],[J4,JG,Jg,Jc,Je,Jb,Jf],[J4,KN,Jc,Je,Jb,Ja,Jf],[J4,JR,Jc,Je,Jb,Ja,Jh],[J4,J6,Jg,Je,Jb,Ja,Jf],[J4,Jg,JB,Je,Jb,Ja,Jf],[J4,Jg,Jc,Je,Jb,Ja,Ka],[J4,Q4,Jc,Je,Jb,Ja,Jf],[0x005500aa005500aa,JF,Jg,Je,Jb,Ja,Jf],[J5,Jg,Jb,Ja,Jf],[J5,Jc,Jb,Ja,Jd,Jf,Jh],[0x00cccccc00c0c0c0,Jc,Jb,Ja,Jd,Jf,Jh],[0x00cccccc00ccc0cc,Jc,Jb,Ja,Jd,Jf,Jh],[JL,Jg,Jc,Jb,Jm,Ja,Jf],[JL,Jg,Jc,Jb,Ja,Jf,Jp],[JL,Jg,Jc,Jb,Ja,Jf,Jh],[JL,Jn,Jc,Jb,Ja,Jd,Jh],[JL,JB,Jc,Jb,Ja,Jd,Jf],[JL,JB,Jc,Jb,Ja,Jd,Jf,Jh],[JL,Jc,Jb,Jm,Ja,Jd,Jf],[JL,Jc,Jb,Kl,Ja,Jd,Jf],[JL,Jc,Jb,Jt,Jd,Jf,Jh],[JL,Jc,Jb,Ja,Jo,Jd,Jh],[JL,Jc,Jb,Ja,Jd,Ko,Jf],[JL,Jc,Jb,Ja,Jd,Jf,Jp],[JL,Jc,Ja,Qj,Jd,Jf,Jh],[JL,Jc,Ja,0xfff3f3f3f0f0f0f0,Jd,Jf],[V4,Jc,Jb,Jt,Jd,Jf,Jh],[V4,Jc,Jb,Ja,Jd,Jf,Jh],[Ji,Jj,Jg,Jc,Jm,Ja,Jd,Jf],[Ji,Jj,Jg,Jc,Ja,Jd,Jf,Jh],[Ji,Jj,Jc,Jb,Ja,Jd,Jf,Jp],[Ji,Jj,Jc,Jm,Ja,Jd,Jf],[Ji,Jj,Jc,Ja,Jd,Jf,Jh],[Ji,Jy,Jg,Je,Jb,Jd,Jf,Jp],[Ji,Jy,Jg,Je,Jm,Jd,Jf],[Ji,Jy,Jg,Je,Jd,Jf,Jh],[Ji,Jy,Jc,JE,Jd,Jf,Jh],[Ji,Jy,Jc,Je,Jo,Jd,Jh],[Ji,Jy,Jc,Je,JC,Jd,Jf,Jh],[Ji,Jy,Jc,Je,Jd,Ko,Jf],[Ji,Vs,Jc,Je,Jd,Jf,Jh],[Ji,QX,Jc,Je,Jd,Jh],[Ji,QZ,Jc,Je,Jb,Jd,Jf],[Ji,JH,Jg,Jc,Je,Jm,Jd,Jf],[Ji,JH,Jg,Jc,Je,Jd,Jf,Jh],[Ji,JH,Jc,Je,Jb,Jd,Jf,Jp],[Ji,JH,Jc,Je,Jm,Jd,Jf],[Ji,JH,Jc,Je,Jd,Jf,Jh],[Ji,Jw,JB,Je,Ja,Jd,Jf,Jh],[Ji,KN,Jc,Je,Ja,Jd,Jf,Jh],[Ji,JR,Jg,Jc,Je,Jb,Ja,Jf],[Ji,JR,Jc,Je,Ja,Jd,Jh],[Ji,J6,Jg,Je,Ja,Jd,Jf,Jh],[Ji,JF,Jg,Je,Jb,Ja,Jf],[Ji,Js,Jg,Jc,Je,Ja,Jd,Jf],[Ji,Js,Jc,Je,Ja,Jd,Jf],[Ji,Js,Jc,Je,Ja,Jd,Jf,Jh],[Ji,Q1,Jc,Je,Jd,Jf,Jh],[Ji,JT,Jg,Jc,Je,Ja,Jd,Jh],[Ji,JT,Jc,Je,Jb,Ja,Jd,Jp],[Ji,K5,Jc,Je,Ja,Jd,Jf,Jh],[Ji,Jg,Jn,Jc,Je,Ja,Jd,Jh],[Ji,Jg,JB,Je,Ja,Jd,Jf,Jh],[Ji,Jg,Jc,JE,Ja,Jd,Jf,Jh],[Ji,Jg,Jc,Je,Jb,Vg,Jd,Jf],[Ji,Jg,Jc,Je,Kr,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Qg,Ja,Jd,Jf],[Ji,Jg,Jc,Je,KJ,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Jm,JS,Jd,Jf],[Ji,Jg,Jc,Je,Kl,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Jt,Jd,Jf,Jh],[Ji,Jg,Jc,Je,Ja,Jo,Jd,Jh],[Ji,Jg,Jc,Je,Ja,JC,Jf,Jh],[Ji,Jg,Jc,Je,Ja,Jd,Ko,Jf],[Ji,Jg,Jc,Je,Ja,Jd,Jf,Kt],[Ji,Jg,Jc,Je,Ks,Jd,Jf],[Ji,Jg,Je,Jb,Ja,Jl,Jf,Jp],[Ji,Jg,Je,Jm,Ja,Jl,Jf],[Ji,Jg,Je,Ja,Jl,Jf,Jh],[Ji,Q2,Jc,Je,Ja,Jd,Jf,Jh],[Ji,Q4,Jc,Je,Ja,Jd,Jf,Jh],[Ji,Jn,Jc,JE,Ja,Jd,Jh],[Ji,Jn,Jc,Je,Jt,Jd,Jh],[Ji,Jn,Jc,Je,Ja,JC,Jd,Jh],[Ji,Kc,Jc,Je,Ja,Jd,Jh],[Ji,JB,Jc,Je,Jt,Jd,Jf],[Ji,JB,Jc,Je,Ja,Jo,Jd,Jh],[Ji,Jc,Q9,Je,Jb,Jd,Jf],[Ji,Jc,KV,Je,Ja,Jd,Jf,Jh],[Ji,Jc,Kj,Je,Jd,Jf,Jh],[Ji,Jc,JE,Jt,Jd,Jf],[Ji,Jc,JE,Ja,Jo,Jd,Jh],[Ji,Jc,Je,Jb,Jd,Vj,Jf],[Ji,Jc,Je,QC,Jd,Jf,Jh],[Ji,Jc,Je,Jt,Jo,Jd,Jh],[Ji,Jc,Je,Jt,JC,Jd,Jf],[Ji,Jc,Je,Ja,Kd,Jd,Jh],[Ji,Jc,Je,Ja,Jd,KY,Jf,Jh],[Ji,Jc,Je,Ja,Jd,Kn,Jf,Jh],[Ji,Jc,Je,Jd,Km,Jf,Jh],[0x00f000f050f0f0f0,Jg,Jc,Je,Ja,Jd,Jf,Jp],[K4,Jg,Jc,Je,Jb,Ja,Jd,Jf],[V5,Jc,Je,Ja,Jd,Jh],[QS,Jj,Jg,Jc,Ja,Jd,Jf],[QS,Jj,Jc,Ja,Jd,Jf],[V6,Jc,Je,Ja,Jd,Jh],[0x00f400fc00f400fc,Jj,Jc,Jb,Jd,Jf],[0x00fa00f000f000f0,Jg,Jc,Je,KJ,Ja,Jd,Jf],[V9,Jg,Jc,Je,Jb,Ja,Jd,Jf],[KA,JF,Jg,Je,Jb,Ja,Jf],[KA,Jg,Je,Jb,JN,Jf],[KT,Jj,Jc,Jb,Ja,Jd,Jf,Jp],[KT,JH,Jc,Je,Jb,Jd,Jf,Jp],[KT,JT,Jc,Je,Jb,Ja,Jd,Jp],[KT,Jg,Je,Jb,Ja,Jl,Jf,Jp],[JG,Jj,Jg,Jc,Jb,Jd,Jf],[JG,Jj,Jc,Jb,Jd,Jf],[JG,Jj,Jc,Jb,Jd,Jf,Jh],[JG,Jw,JB,Je,Jb,Jd,Jf],[JG,KN,Jc,Je,Jb,Jd,Jf],[JG,JR,Jc,Je,Jb,Jd,Jh],[JG,J6,Jg,Je,Jb,Jd,Jf],[JG,Js,Jc,Je,Jb,Jd,Jf],[JG,K5,Jc,Je,Jb,Jd,Jf],[JG,Jg,JB,Je,Jb,Jd,Jf],[JG,Jg,Jc,JE,Jb,Jd,Jf],[JG,Jg,Jc,Je,Jb,JC,Jf],[JG,Jg,Jc,Je,Jm,Jd,Jf],[JG,Jg,Je,Jb,Jl,Jf],[JG,Jg,Je,Jb,Jl,Jf,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 1681 [0x058b41328b1bc15f,0x048b33cf408b035b,0x0df14f16b067f48b,0xf80f10fe0df20fd6,0x3e2fbb12bf420f60,0x6c7f16bcaf90f040,0xaf16bbb411fd60df,0x4bf20f7f3bfd0f4f,0x41fd0f90f271f160,0x36b5bf420fc1f11f,0xdfc1f048b1bf063f,0xd43d10bb3d03dd60,0x3d43d8bf03d13d03,0xb5de0f40131cdbb0,0xdf43d90fe0f41415,0xbb11f51f80f16241,0x1f2016b0bd0fab21,0x45b0b40465761df6,0x41fd1f52f451f5b0,0x6162f020266b060f,0x2f92fd1f61fe0f21,0x038b386f8b06b8b6,0x82f01f08b08b038b,0x40e9f131eb06b72f,0x80f4148c8b82f92f,0xf52f480f414981df,0xbbb480f72f0c1f92,0x8af62626271f6216,0xc16262121e60df01,0x2121291f62629b2b,0x15b4d34d21c0f81f,0xb1215bbc625b1434,0x1fe1f421f5b05b45,0x26306e1f21212628,0xf5b05b2636291f0b,0xb8c41cd3c8f03fa2,0x14141a6f41404148,0x02f20bf1ff60df10,0x04f1fb2f13f0bf0f,0xd02fc2f403055bcd,0xb2302bd13ff60dfc,0x4a1f0bc2f20bf0fa,0xdf4f60df03054eb0,0xf23febb2fa1f4f60,0x0238b38b3031f60d,0x2b02daf02b2342b2,0x43f020202022b236,0x4305b10f004f2032,0x045b02022b325b43,0xf04f33f470f3b0df,0xf22b32028c08c170,0x010243f620126033,0x632eb430230bc042,0xb1c05beb5b05b05b,0xf0125b65b65b05b8,0xdd5b6c5bdd8bfb0d,0x0245b6c026c5b464,0xddbb8b5b8b6c5bdd,0xf64056bb5b4bb202,0x53fd2f6bb326ddd2,0x65b46bb320bdd6bb,0x01260df0b65b6464,0xf57f480f080f12f4,0x3f0b64625b6d2f12,0xb40b200b65b43205,0x5b4bb202dd640b65,0xbaddbb5b4d8b30bb,0x0b60b612f3210b40,0xf16b124fa60df0b6,0xf24f1bc318b1f80d,0x6bc008f1c0f16bf1,0xf6bc55f45f24f20f,0x0bebbb10618f1228,0x1216c120b3155f20,0xf60f2b070f6b03eb,0x55fbc76f18b18b45,0xb170df3014feb25f,0xeb324f2b070f6b0e,0x210101b01b8b2ecf,0x38b2b120b2b1218b,0xf6171fe0df67f68b,0x31fbb18af21ab28a,0x09af177f201fc2b1,0x0245b2435b377f02,0x470f414043b0df04,0x477f1c2425b21f5b,0x325b35b2b42408c1,0xb8b04382470f1434,0xf0387faaf1471df9,0x97f3bc097f101fba,0x141a30bc3012b301,0x65f416a040401414,0x461a7f4140bc9b46,0xb121fb010abbc1ac,0x141fb14bc6a7f418,0x641016430bc01214,0x0bc0bc02bc414260,0x6f1dc324530bcdc3,0x1b7f22f90f0f3f02,0x438b3122fb8f4104,0xf6302f22fdc3136f,0x8b2b32fa60df3048,0xdc2bc50df2b50f1b,0xf050f613f32f2b6b,0x32f11f010b5f2b10,0x20bdceb175f2b34f,0xbb083f6358f6dc20,0x6c2eb2075f0b6c2b,0x1f2b12bc0f2beb10,0x45daf02b72b1ad13,0xd0f02b35f1b12b1b,0x35f541df14eaf44f,0xb1b1fbf418b2b44f,0x8f10b2b61f0f44f0,0xb02b21c0df1262b3,0x020bb54f065b4d08,0x085fbb0bb54f0bb1,0x18cf8c77f12060cf,0x4141051df841df8b,0x164f32b349f0159f,0xfcb7fc60df12374f,0xf95f34f41f84feaf,0x0d7fc60dfaf0df45,0x81fe7fe80df84ffc,0xf770dfb50dfc60df,0xfbd2b0b1f0104f0b,0xb061fc94fc60dfa5,0xd2f2bb89f99f2b06,0x084f0b0bb0bb54f1,0xf100bf7fccf40af6,0xbbc6f8bfc0320c0d,0xdf1054f1e7f20202,0xf8b55f02eb0df491,0x12410a5f2032011a,0xfaf21e2fab451c12,0x20991df14f63fc7f,0x8c4d05f26020fc20,0xf1c1212460210204,0x202af102302051d6,0xbc18b094f28b2020,0xf2b0bf203e6f2b8b,0x5f2d90dfe91df6d2,0x03204d2f91df8b17,0xffc20b44f22f2601,0x5f11c12b24f73f32,0x6f4104281df012b3,0x18b2d0a60df173f9,0x64f136bb6f4e81df,0xf31c50dfb2f73f13,0xfc1f74f036b0571d,0x6c5f3010f6b95f73,0xc2032610fc103201,0x0bbc01200b10126f,0xbb102085f6b02b20,0x53f3028b28b20202,0xfeb0fb66b28f6121,0xc0b63083f20fb0b5,0xc136158f02b22b2d,0x2c8b2b630b62b30b,0x2b202e60df162620,0x0f08f02c016bc5f0,0x202026c10f218f11,0xf5bf3bf2bf260610,0x2010cc8b60cc264b,0x2302048c4d05f201,0x1df8c068f1212b60,0x0151df441df8b096,0x36b8fcf3436b8b34,0x88f081df078f2030,0x3132d3498f35bac4,0xbed46c6b303f5f5b,0xd5b0b20ed5b4ed4e,0x35bfc4242d46b0be,0xd45b24770dffc024,0xc25f4bd1c2d425bb,0x31c2d243435b4241,0xb45b6b425bf2f134,0x45b6b98f425b1b46,0x4034d5fe5f36be5f,0x00003a4feb6b2d43]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[JG,Q2,Jc,Je,Jb,Jd,Jf],[JG,Q4,Jc,Je,Jb,Jd,Jf],[JG,Jc,KV,Je,Jb,Jd,Jf],[JG,Jc,Je,Jb,Jd,KY,Jf],[JG,Jc,Je,Jb,Jd,Kn,Jf],[K9,Jg,Jc,Je,Jb,Ja,Jf],[K9,Jn,Jc,Je,Jb,Ja,Jd,Jh],[K9,JB,Jc,Je,Jb,Ja,Jd,Jf],[K9,Jc,Je,Jb,Jt,Jd,Jf],[0x05050a0a05050a0a,JF,Jg,Je,Jb,Ja,Jf],[KE,Jg,Je,Jb,JN,Ja,Jf],[0x0acecece0acecece,Jc,Jb,Ja,Jd,Jf],[JI,JF,Jg,Je,Jb,Ja,Jf],[JW,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[JW,Jj,Jc,Jb,Ja,Jd,Jf],[JW,Jj,Jc,Jb,Ja,Jd,Jf,Jp],[JW,JX,Jg,Jc,Je,Ja,Jd,Jf],[JW,Jy,Jg,Je,Jb,Ja,Jd,Jf],[JW,JH,Jc,Je,Jb,Ja,Jd,Jf],[JW,KU,Jc,Je,Jb,Ja,Jd,Jf],[JW,Jz,Jg,Je,Jb,Ja,Jd,Jf],[JW,JT,Jc,Je,Jb,Ja,Jd,Jp],[JW,Jg,Jc,Je,Jb,JD,Ja,Jf],[JW,Jg,Je,Jb,Ja,Jl,Jf],[JW,Jg,Je,Jb,Ja,Jl,Jf,Jp],[0x0fff0fff0aaa0000,Jg,Jc,Je,Jb,Ja,Jd,Jf],[0x4040c0c0f0f0f0f0,Jj,Jc,Ja,Jd,Jf],[0x4400cc00ff00ff00,Jj,Jc,Jb,Jd,Jf],[QW,Js,Jc,Jb,Ja,Jd,Jf],[QW,Jc,Jb,Ja,Jd,Jf,Jh],[0x4444cccc4040cccc,Jc,Jb,Ja,Jd,Jf,Jh],[0x4444cccc4444c4c4,Jc,Jb,Ja,Jd,Jf,Jh],[Jj,JX,JY,Jc,Jb,Ja,Jd,Jf],[Jj,JX,Jc,Jb,Ja,Jd,Jf,Jp],[Jj,JX,Jc,Ja,Jd,Jf,Jh],[Jj,Vr,Jc,Ja,Jd,Jf],[Jj,Xo,Jc,Ja,Jd,Jf],[Jj,Vt,Jc,Jb,Jd,Jf],[Jj,JF,Jg,Jb,Ja,Jf],[Jj,JY,Jc,Jb,Jm,Ja,Jd,Jf],[Jj,Js,Jc,Jb,Ja,Jd,Jf],[Jj,JT,Jc,Jb,Ja,Jd,Jh],[Jj,Jg,Jc,JK,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,KW,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,Qt,Jb,Ja,Jd],[Jj,Jg,Jc,Qf,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,Jb,Qi,Ja,Jd,Jf],[Jj,Jg,Jc,Jb,Jt,Jd,Jf],[Jj,Jg,Jc,Jb,Ja,KR,Jd],[Jj,Jg,Jc,Jb,Ja,Jd,JJ],[Jj,Jg,Jc,Jb,Ja,Jd,Ka],[Jj,Jg,Jc,Jm,Ja,Jk,Jd,Jf],[Jj,Jg,Jc,Ja,Ks,Jd,Jf],[Jj,Jg,Jc,Ja,Jk,Jd,Jf,Jh],[Jj,Jg,Jb,Jm,Ja,Jl,Jf],[Jj,Jg,Jb,JN,Ja,Jf],[Jj,Jg,Jb,Ja,Jl,Jf,Jp],[Jj,Jg,Jb,Ja,Jl,Jf,Jh],[Jj,Q5,Jc,Jb,Ja,Jd,Jf],[Jj,Q6,Jc,Jb,Ja,Jd,Jf],[Jj,Jn,Jc,Jb,Ja,Jd,Jh],[Jj,Jc,JK,Jb,Ja,Jd,Jf],[Jj,Jc,KW,Jb,Ja,Jd,Jf],[Jj,Jc,Qt,Jb,Ja,Jd],[Jj,Jc,Qf,Jb,Ja,Jd,Jf],[Jj,Jc,XK,Jb,Ja,Jd,Jh],[Jj,Jc,J7,Jb,Jd,Jf],[Jj,Jc,Qv,Jb,Ja,Jd,Jf,Jp],[Jj,Jc,Jb,Kr,Ja,Jd,Jf],[Jj,Jc,Jb,0xf400fc00f400fc00,Jd,Jf],[Jj,Jc,Jb,J8,Jd,Jf],[Jj,Jc,Jb,VJ,Jd,Jf],[Jj,Jc,Jb,Qg,Ja,Jd,Jf],[Jj,Jc,Jb,Vd,Ja,Jd,Jf],[Jj,Jc,Jb,Qz,Jm,Ja,Jd,Jf],[Jj,Jc,Jb,Qi,Ja,Jd,Jf],[Jj,Jc,Jb,KJ,Ja,Jd,Jf],[Jj,Jc,Jb,Jm,Ja,Jd,Jf,Jp],[Jj,Jc,Jb,Kl,Ja,Jd,Jf],[Jj,Jc,Jb,XX,Ja,Jd,Jf],[Jj,Jc,Jb,Jt,Jd,Jf],[Jj,Jc,Jb,Jt,Jd,Jf,Jh],[Jj,Jc,Jb,Ja,KR,Jd],[Jj,Jc,Jb,Ja,Vg,Jd,Jf],[Jj,Jc,Jb,Ja,Kg,Jd,Jf,Jp],[Jj,Jc,Jb,Ja,Jk,Jd,Jf,Jp],[Jj,Jc,Jb,Ja,Jo,Jd,Jh],[Jj,Jc,Jb,Ja,Jd,Ko,Jf],[Jj,Jc,Jb,Ja,Jd,Jf,Vk],[Jj,Jc,Jb,Ja,Jd,Jf,JJ],[Jj,Jc,Jb,Ja,Jd,Jf,K1],[Jj,Jc,Jb,Ja,Jd,Jf,Ka],[Jj,Jc,Jb,Ja,Jd,Jf,VW],[Jj,Jc,Jb,Ja,Jd,Jf,K7],[Jj,Jc,Jb,Ja,Jd,Jf,0xffffffffb0b03030],[Jj,Jc,Jb,Ja,Jd,Jf,K8],[Jj,Jc,Jb,Ja,Jd,Jf,Kt],[Jj,Jc,Jb,Ja,Jd,JJ],[Jj,Jc,Jb,Ja,Jd,Yh,Jh],[Jj,Jc,Jb,Ja,Jd,Ka],[Jj,Jc,Jb,VO,Jd,Jf],[Jj,Jc,Jb,J9,Jd,Jf],[Jj,Jc,Jb,J3,Jd,Jf],[Jj,Jc,Jb,VP,Jd,Jf],[Jj,Jc,Jb,0xffbbff33ff00ff00,Jd,Jf],[Jj,Jc,Ve,Ja,Jd,Jf],[Jj,Jc,KJ,Ja,Jd,Jf],[Jj,Jc,Jm,Ja,Jk,Jd,Jf],[Jj,Jc,Jm,Ja,Jd,Jf,Jh],[Jj,Jc,XX,Ja,Jd,Jf],[Jj,Jc,Ja,Ks,Jd,Jf],[Jj,Jc,Ja,Jk,Jd,Jf,Jh],[0x4444cccc4c4ccccc,Jc,Jb,Ja,Jd,Jf,Jh],[0x44cc44cc40c040c0,Jc,Jb,Ja,Jd,Jf,Jh],[0x44cc44cc40cc40cc,Jc,Jb,Ja,Jd,Jf,Jh],[JM,Jw,Jb,Ja,Jd,Jf,Jh],[JM,Jg,Jb,Jm,Ja,Jd,Jf],[JM,Jg,Jb,Ja,Jd,Jf,Jp],[JM,Jg,Jb,Ja,Jd,Jf,Jh],[JM,Jn,Jc,Jb,Ja,Jd,Jh],[JM,Jc,Jb,Jm,Ja,Jd,Jf],[JM,Jc,Jb,Kl,Ja,Jd,Jf],[JM,Jc,Jb,Jt,Jd,Jf,Jh],[JM,Jc,Jb,Ja,Jo,Jd,Jh],[JM,Jc,Jb,Ja,JC,Jd,Jf],[JM,Jc,Jb,Ja,JC,Jd,Jf,Jh],[JM,Jc,Jb,Ja,Jd,Ko,Jf],[JM,Jc,Jb,Ja,Jd,Jf,Jp],[JM,Jc,Qh,Ja,Jd,Jf,Jh],[JM,Jc,0xfbf3fbf3f0f0f0f0,Ja,Jd,Jf],[Xm,Jc,Jb,Jt,Jd,Jf,Jh],[Xm,Jc,Jb,Ja,Jd,Jf,Jh],[Qb,Jc,Jb,Jm,Ja,Jd,Jf],[Qb,Jc,Jb,Ja,Jd,Jf,Jp],[Qb,Jc,Jb,Ja,Jd,Jf,Jh],[0x4fcf44cc4fcf44cc,Jc,Jb,Ja,Jd,Jf],[Xn,JF,Jg,Je,Jb,Ja,Jf],[JX,JF,Jg,Je,Jb,Ja,Jf],[JX,JY,Jg,Je,Jb,Ja,Jl,Jf],[JX,JT,Jc,Je,Ja,Jd,Jh],[JX,Jg,Je,Jb,Ja,Jl,Jf,Jp],[JX,Jg,Je,Ja,Jl,Jf,Jh],[JX,Jc,Je,Qg,Ja,Jd,Jf],[JX,Jc,Je,KJ,Ja,Jd,Jf],[Vr,Jg,Je,Ja,Jl,Jf],[Jy,Js,Jg,Je,Jb,Ja,Jd,Jf],[Jy,Jg,Je,Jb,Kr,Ja,Jd,Jf],[Jy,Jg,Je,Jb,Ja,JC,Jf],[Jy,Jg,Je,Jb,Ja,JC,Jf,Jh],[Jy,Jg,Je,Jb,Ja,Jd,Jf,K1],[Jy,Jg,Je,Jb,Ja,Jd,Jf,Kt],[Jy,Jg,Je,Jm,Ja,Jd,Jf,Jh],[Jy,Jc,Je,Jb,Jd,VT,Jf],[0x550055005f0f5500,Jc,Je,Jb,Ja,Jd,Jf],[QY,Jg,Je,Jb,Ja,Jd,Jf],[QZ,Jc,Je,Jb,Ja,Jd,Jh],[Xq,Js,Jc,Je,Jb,Ja,Jd,Jf],[JH,Js,Jc,Je,Jb,Ja,Jd,Jf],[JH,Jg,Jc,Je,Jb,Jd,JJ],[JH,Jc,Je,Jb,Kr,Ja,Jd,Jf],[JH,Jc,Je,Jb,Ja,Jd,Jf,K1],[JH,Jc,Je,Jb,Ja,Jd,Jf,Kt],[JH,Jc,Je,Jb,Jd,Jf,Vk],[JH,Jc,Je,Jb,Jd,Jf,JJ],[JH,Jc,Je,Jb,Jd,JJ],[JH,Jc,Je,Jm,Ja,Jd,Jf,Jh],[Vt,Jg,Jc,Je,Jb,Jd,Jh],[Xs,Jc,JK,Je,Jb,Ja,Jd,Jf],[KF,JY,Jc,Je,Jb,Ja,Jd,Jf],[KF,JT,Jc,Je,Jb,Ja,Jd,Jf],[KF,Jg,Jc,Je,Ja,Jd,Jf,Jh],[KF,Jc,Je,Jb,Ja,Jd,Jf,Jp],[KF,Jc,Je,Ja,Jd,Jf,Jh],[Jw,Kc,Je,Jb,Ja,Jd,Jh],[Jw,JB,JE,Jb,Ja,Jd,Jf],[Jw,JB,Je,Jb,Jt,Jd,Jf],[KN,Jc,JE,Jb,Ja,Jd,Jf],[KN,Jc,Je,Jb,JS,Ja,Jd,Jh],[KN,Jc,Je,Jb,Jt,Jd,Jf],[0x55550000ff5f0000,Jc,Je,Jb,Ja,Jd,JJ],[JR,Jg,Jc,Je,Jb,Ja,Jk,Jf],[JR,Jg,Jc,Je,Jb,Ja,Jh],[JR,JB,Jc,Je,Jb,Ja,Jd,Jh],[JR,Jc,JE,Jb,Ja,Jd,Jh],[JR,Jc,Je,Jb,Jt,Jd,Jh],[JR,Jc,Je,Jb,Ja,JC,Jh],[JR,Jc,Je,Jb,Ja,Jd,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 1027 [0xb42d6b434350f15f,0xba4f45b35b346b46,0x14214126b143143e,0xc9b8b58b6b0123ab,0x38b10408d51df8b8,0x1df8b13138b16b8b,0x046b87f18b18b0c7,0x04f90df4039f8b8c,0x014103d0f90df7bf,0x0340abf3db4fcd21,0xd4e3f3d04101305b,0x6f3db4fab423d413,0xfcab0b20303eb031,0x1df6c131dfab06f2,0xb580df4065feb453,0xbabf580df04eb03e,0xf4580df3da8f16fe,0x2020203d41eb631d,0x5b1431015b241410,0x430154af0df731df,0x4040404301543015,0xc031410154b4f6b0,0x5040318b8c15dc6c,0x15b240401cd04041,0xb24b7fbbf5b14310,0x06b06b36b4041435,0xcbc3203dcdab03d1,0xf35b6b60636b8b6d,0x414143424634dc36,0x3021dc6dcbc15342,0x415150bbfcde0f01,0x3039b040f1040141,0x49b40abf41404310,0x141931df43014145,0x326f04015b1415b0,0xb103d03cde3f0630,0xe2fcd54cd030dc35,0x46740dc6140a0304,0x1061cd4cd150cc03,0xf40bc051064040cd,0x0463010dc3012a1d,0x3506401646b41cd4,0x404340cd40cd5301,0xb540413541a135b5,0x343404022fcd5b05,0x1a1df14014ac1414,0xa106135032d35354,0x455b541c2fcd0cd1,0xa98f434105cd0cd3,0x5410131cd1010504,0xc3012b3015b2b301,0x05b035b35153010b,0x5b0131df5b15b651,0x8f5b3035b15b2b9b,0x3536b65b016b5b0d,0x62bdc3012b01215b,0xb2b023d8f8b36303,0x2b5b025206062305,0x12bdc3012b02b201,0x4606f41640141530,0xf418d8b0bc30bc9b,0xf8b18b1451df014c,0xcf015cf418d18dcb,0x40404041416b8c12,0x5040415bbd024bd5,0xf431414101eb16f1,0xabd5435b0fc4fce8,0x21f3051a35b1f2bd,0x0c7feb34f51f36b0,0x75f2ba9fdc8b08b3,0xf2b30eb170df0f2f,0x1b01b2b9feb06b32,0x8b7cdc2022b5028b,0xdaf22b2241dfcaf0,0xd7ffc42b0b1ffc1c,0xf1b06b0b1f4fc1c2,0x2b4fbf1b412b41ea,0x20b230fafab2ab21,0x44f2b30fc0bab203,0x1bb2b5b0b01a1b63,0xb101b0a1df0b21b4,0x414142b0b412b411,0x1c0404a2f01991df,0x02f8f131c16b4021,0x010202061ff8f12b,0x464042b1b2b11c01,0xeb8b428b05b2eb40,0xb48bed025b402eb4,0xbbbedbb2128b48be,0x9f5b693f4651bb45,0x0b15b3d54f93f400,0x0b045b10ab0b045b,0x4ed01485f0b05b02,64]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[JR,Jc,Je,Jb,Ja,Jd,K7],[JR,Jc,Je,Jb,J9,Jd,Jf],[JR,Jc,Je,Ja,Jk,Jd,Jh],[J6,Jg,Je,Jb,Ja,JC,Jf],[J6,Jg,Je,Jb,Ja,Jd,Ka],[J6,Q2,Je,Jb,Ja,Jd,Jf],[Xt,JF,Jg,Je,Jb,Ja,Jf],[JF,JY,Jg,Je,Jb,Ja,Jf],[JF,Xy,Jg,Je,Jb,Ja,Jf],[JF,Jg,VA,Je,Jb,Ja,Jf],[JF,Jg,Je,KQ,Jb,Ja,Jf],[JF,Jg,Je,Jb,0xf5f5fafaf5f5fafa,Ja,Jf],[JF,Jg,Je,Jb,Jm,Ja,Jf],[JF,Jg,Je,Jb,Ja,0xff55ffaaff55ffaa,Jf],[JF,Jg,Je,Jb,Ja,Kg,Jf],[JF,Jg,Je,Jb,Ja,Jk,Jf],[JF,Jg,Je,Jb,Ja,Jf,Yj],[JF,Jg,Je,Jb,Ja,Jf,Jp],[JF,Jg,Je,Jb,Ja,Jf,Jh],[JF,Jg,Je,Jb,Ja,Jf,KD],[Xu,Jg,Je,Jb,Ja,Jf],[JY,Jg,Je,Jb,Jm,Ja,Jl,Jf],[JY,Jc,JK,Je,Jb,Ja,Jd,Jf],[JY,Jc,Je,Jb,Ja,Jd,Ka],[Js,JT,Jc,Je,Jb,Ja,Jd],[Js,Jg,Jc,Je,Ja,Jk,Jd,Jf],[Js,Jg,Je,Jb,Ja,Jl,Jf],[Js,Jn,Jc,Je,Jb,Ja,Jd],[Js,Jc,JE,Jb,Ja,Jd,Jf],[Js,Jc,Je,Jb,JS,Ja,Jd,Jh],[Js,Jc,Je,Jb,Jt,Ja,Jd,Jf],[Js,Jc,Je,Jb,Jt,Jd,Jf],[Js,Jc,Je,Jb,Ja,Jo,Jd],[Js,Jc,Je,Jb,Ja,Jd,Jf],[Js,Jc,Je,Jb,Ja,Jd,Ka],[Js,Jc,Je,Ja,Jk,Jd,Jf],[KG,Jc,Je,Jb,Ja,Jd],[KG,Jc,Je,Jb,Ja,Jd,Jp],[0x55aaff0055aaff00,Jc,Je,Jb,Jd,Jf],[Qc,Jg,Je,Jb,Ja,Jd,Jf],[Qc,Jc,Je,Jb,Jt,Jd,Jf],[Qc,Jc,Je,Jb,Ja,Jo,Jd,Jh],[Qc,Jc,Je,Jb,Ja,JC,Jd,Jf],[0x55ffffff50f0f0f0,Jc,Je,Jb,Ja,Jd,Jf],[Qp,Jc,Je,Jm,Ja,Jd,Jf],[Qp,Jc,Je,Ja,Jd,Jf],[0x5f5faaaa5f5faaaa,Jg,Je,Jb,Ja,Jf],[Qd,Jc,Je,Qz,Jm,Ja,Jd,Jf],[Vw,Jc,Kj,Je,Jb,Jd,Jf],[Jz,Jg,Je,Jb,Ja,JC,Jf],[JT,Jg,Jc,Je,Ja,Jk,Jd,Jh],[JT,Jg,Je,Jb,Ja,Jl,Jh],[JT,Jc,JK,Je,Jb,Ja,Jd,Jf],[JT,Jc,Je,Qv,Jb,Ja,Jd,Jp],[JT,Jc,Je,Jb,Ja,Jk,Jd,Jp],[JT,Jc,Je,Jb,Ja,Jd,Ka],[XB,Jc,Je,Jb,Ja,Jd,Jh],[K5,Jc,JE,Jb,Ja,Jd,Jf],[K5,Jc,Je,Jb,JS,Ja,Jd,Jh],[K5,Jc,Je,Jb,Jt,Jd,Jf],[Jg,Q5,Je,Jb,Ja,Jl,Jf],[Jg,Jn,Jc,Je,Ja,Jk,Jd,Jh],[Jg,VC,Je,Jb,Ja,Jd,Ka],[Jg,Kc,Je,Jb,Ja,Jd,Jh],[Jg,JB,JE,Jb,Ja,Jd,Jf],[Jg,JB,Je,Jb,JD,Ja,Jf],[Jg,JB,Je,Jb,JS,Ja,Jd,Jh],[Jg,JB,Je,Jb,Jt,Jd,Jf],[Jg,JB,Je,Jb,Ja,JC,Jf],[Jg,Jc,XD,Je,Jb,Ja,Jf,Jp],[Jg,Jc,Va,Je,Jb,Ja,Jd,Jf],[Jg,Jc,JK,Je,Ja,Jd,Jf,Jh],[Jg,Jc,VF,Je,Jb,Ja,Jd,Jf],[Jg,Jc,Qs,Je,Jb,Ja,Jd,Jf],[Jg,Jc,VG,Ja,Ks,Jd,Jf],[Jg,Jc,Kk,Jb,Ja,Jd,Jf,Jp],[Jg,Jc,Kk,Ja,Jd,Jf,Jh],[Jg,Jc,0xcccccccc4040c0c0,Jb,Ja,Jd,Ka],[Jg,Jc,JE,Jb,Jt,Jd,Jf],[Jg,Jc,JE,Jb,Ja,JC,Jf],[Jg,Jc,Je,Jb,0xfafaf0f000fa00f0,Ja,Jd,Jf],[Jg,Jc,Je,Jb,JS,Ja,JC,Jh],[Jg,Jc,Je,Jb,JS,Jd,JJ],[Jg,Jc,Je,Jb,Jt,JC,Jf],[Jg,Jc,Je,Jb,Ja,QF,Jd,Jf],[Jg,Jc,Je,Jb,Ja,VR,Ka],[Jg,Jc,Je,Jb,Ja,Kd,Jh],[Jg,Jc,Je,Jb,Ja,Jd,VT,Jf],[Jg,Jc,Je,Jb,Ja,Km,Jf],[Jg,Jc,Je,Jb,Ja,Km,Jf,Jh],[Jg,Jc,Je,VK,Jm,Ja,Jd,Jf],[Jg,Jc,Je,Jm,JS,Ja,Jd,Jh],[Jg,Jc,Je,Jm,Ja,Jd,JJ],[Jg,Jc,Je,Ja,0xfff0fff0faf0f0f0,Jd,Jf,Jp],[Jg,Jc,Je,Ja,Jk,Jo,Jd,Jh],[Jg,Jc,0xeeeecccceaeac0c0,Jb,Ja,Jd,Jf],[Jg,JK,Je,Jb,Ja,Jl,Jf],[Jg,KW,Je,Jb,Ja,Jl,Jf],[Jg,Kj,Je,Jb,Ja,Jd,Jf],[Jg,Kj,Je,Jb,Ja,Jd,Jf,Jh],[Jg,Qt,Je,Jb,Ja,Jl],[Jg,Qf,Je,Jb,Ja,Jl,Jf],[Jg,JE,Jb,Ja,Jl,Jf,Jh],[Jg,Je,Qv,Jb,Ja,Jl,Jf,Jp],[Jg,Je,Jb,Kr,Ja,Jl,Jf],[Jg,Je,Jb,0xf5f5aaaaf5f5aaaa,Ja,Jf],[Jg,Je,Jb,Qg,Ja,Jl,Jf],[Jg,Je,Jb,Qz,Jm,Ja,Jl,Jf],[Jg,Je,Jb,Qi,Ja,Jl,Jf],[Jg,Je,Jb,KJ,Ja,Jl,Jf],[Jg,Je,Jb,Jm,JN,Ja,Jf],[Jg,Je,Jb,Jm,Ja,Jl,Jf,Jp],[Jg,Je,Jb,JN,Ja,Jf,Jp],[Jg,Je,Jb,JN,Ja,Jf,Jh],[Jg,Je,Jb,JN,Kg,Jf],[Jg,Je,Jb,JN,Jk,Jf],[Jg,Je,Jb,X0,Ja,Jf],[Jg,Je,Jb,Jt,Jl,Jf,Jh],[Jg,Je,Jb,Ja,Vf,Jf],[Jg,Je,Jb,Ja,KR,Jl],[Jg,Je,Jb,Ja,0xff55aaaaff55aaaa,Jf],[Jg,Je,Jb,Ja,X7,Jd,Jf,Jp],[Jg,Je,Jb,Ja,X8,Jf],[Jg,Je,Jb,Ja,Kg,Jl,Jf,Jp],[Jg,Je,Jb,Ja,Vh,Jf],[Jg,Je,Jb,Ja,Jk,Jl,Jf,Jp],[Jg,Je,Jb,Ja,K6,Jf],[Jg,Je,Jb,Ja,Kn,Jf],[Jg,Je,Jb,Ja,Kn,Jf,Jh],[Jg,Je,Jb,Ja,Yf,Jf],[Jg,Je,Jb,Ja,Jl,Jf,Vk],[Jg,Je,Jb,Ja,Jl,Jf,JJ],[Jg,Je,Jb,Ja,Jl,Jf,K1],[Jg,Je,Jb,Ja,Jl,Jf,Ka],[Jg,Je,Jb,Ja,Jl,Jf,VW],[Jg,Je,Jb,Ja,Jl,Jf,Kt],[Jg,Je,Jb,Ja,Jl,JJ],[Jg,Je,Jb,Ja,Jl,Ka],[Jg,Je,Jb,VO,Jl,Jf],[Jg,Je,Jb,VP,Jl,Jf],[Jg,Je,KJ,Ja,Jl,Jf],[Jg,Je,Jm,Ja,Jk,Jl,Jf],[Jg,Je,Jm,Ja,Jl,Jf,Jh],[Jg,Je,Ja,Jk,Jl,Jf,Jh],[0xaaaa0000aaaaaa0a,Jc,Je,Jb,Ja,Jd,JJ],[Q3,Jc,Je,Jb,Ja,Jd,JJ],[Q6,Jc,Je,Jb,Jm,Ja,Jd,Jf],[0xaaaa0000ffaf0000,Jc,Je,Jb,Ja,Jd,JJ],[Q7,Jc,Je,Jb,Ja,Jd,JJ],[0xaaaa00aaa0a000a0,Jc,Je,Jb,Ja,Jd,Km,Jf],[Kq,Je,0xfafafaf0f0f0f0f0,Ja,Jd,Jf],[Jn,Jc,JK,Je,Jb,Ja,Jd,Jf],[Jn,Jc,Kk,Ja,Jd,Jh],[Jn,Jc,Je,Jb,Ja,Jd,Km,Jh],[Jn,Jc,Je,Jb,Ja,Jd,KY],[Kc,Jc,Je,Jb,J3,Jd,Jf],[Kc,Jc,Je,Ja,Jk,Jd,Jh],[JB,Jc,Je,Jb,Ja,Jd,Km,Jf],[JB,Je,Jb,Ja,Jd,0xffffaaaaf5f5a0a0,Jf],[KP,Jc,XF,Je,Jb,Ja,Jd,Jf],[Jc,0xaaaaf0f0a0a0f0f0,Je,Jb,Ja,Jd,Jf],[Jc,Q9,Je,Jb,Ja,Jd,Jh],[Jc,0xaaaaffaaa0a0ffa0,Je,Jb,Ja,Jd,Jf],[Jc,0xaaaaffff0000f0f0,Je,Jb,Ja,Jd,Jh],[Jc,0xaaaaffffa0a00000,Je,Jb,Ja,Jd,Jf],[Jc,KV,JE,Jb,Ja,Jd,Jf],[Jc,KV,Je,Jb,Jt,Jd,Jf],[Jc,KV,Je,Jb,Ja,Jo,Jd],[Jc,VE,JK,Je,Jb,Ja,Jd,Jf],[Jc,JK,Je,Jb,Ja,Jo,Jd,Jf],[Jc,JK,Je,Jb,Ja,Jd,Jf,Jp],[Jc,JK,Je,Jb,Ja,Jd,Jf,Yk],[Jc,JK,Je,Ja,Jd,Jf,Jh],[Jc,0xaafaaafa00f0aafa,Je,Jb,Ja,Jd,Jf],[Jc,XF,Je,Jb,Ja,Jd,Jf],[Jc,0xaaff0000a0f00000,Kj,Je,Jb,Ja,Jd,Jf],[Jc,Qs,Je,Jb,Ja,Jd,Jf],[Jc,Qs,Je,Jb,Ja,Jd,Jf,Jh],[Jc,0xaaffa0f0a0f0a0f0,Je,Jb,Ja,Jd,Jf],[Jc,Kj,JE,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 1371 [0x0bed5408c8bab15f,0x0b00b093f1bb20b5,0x31415b1425b05b4d,0x00d0425b05b14241,0x48b419f8b03651df,0x19f18c43104048c0,0x8c08b0cbf8c0418c,0x6b8b8c1cf03851df,0x8b18c01014751df0,0x8d8b8c104038b8c1,0x4030464f46f56b51,0x8b38b834038b08b0,0x519b1346f12b3104,0x417bf4048b0456f1,0x140d8b8c043409bf,0x48b1cf404340a8f4,0x56f549bdcf48c29f,0x0d5f43484104174f,0xeb04c4f050803403,0x991dffc2405a0df1,0x5b0414fc5b4fc5b0,0xf1284fd4f09f457f,0x66fd1fd4fbbf380d,0x429f21f431015404,0xf66f52f421f4eb41,0x45b05b2421f69f95,0xc06af5be7f79f09f,0x2704a5f1c5b14201,0x4ffc1c12022b0fc0,0xc5b14201c02405b9,0xf57f45b4140494f1,0xfc42415b6af0bf6c,0x380df731df4fc5b4,0x3f6cfe1f79fd4ffc,0x3f0df406bfdbf5b3,0x5b8b0f7f761df8b5,0x1b578f40531df7cf,0x5b06b05b01b5048b,0xb015b6b2b6b0206b,0xbfc02b35b402dc2a,0x51cbcf41b5425b62,0x151a1b5acf9cf41b,0xb8bd8f5b0fb0bcf2,0xb0bb93f112f208b6,0xc4f014340d4ff8f0,0x0b4105f36b240404,0x0b465761df7cf89f,0x414bd241b1f25b04,0x425bbb142bbd5bbd,0xb28bbd02402141c0,0x1416b8b48b341c08,0x93f79f2120201414,0x25f5b35b142435b0,0xb04242405b04045b,0xf02a7f13eb41eb05,0xc8b408b48b241c25,0xb41463c8b45c4243,0x99f4050af6bd0b0b,0x71df71f89f26fcc6,0x41a06206b20bb245,0x4305140a1df12b23,0x202012b012371df3,0x1c601c0262f6f3f0,0x143242b1c01cf3f0,0x4142425b10125b14,0x2f124121bc5b1410,0x12b42b241b2412bf,0x8f28b418b418b25b,0xf2ccf021541dfabb,0x2f41412b41424396,0x124032024646464f,0x6c16becf1bc35102,0xf2f08fbc76f1f2f1,0x68f1212a6fc8fcc0,0xbf1b41b36f425b1b,0x2020241b6f411b4f,0x2121012f6cf202b3,0x051df16b65b9b5b1,0xf6b040841df741df,0xdfebf3151df0571d,0x9fdc2b30fcf30441,0x5f2bdceb025f06bb,0xf02cf16b0a9f25fb,0xb103d039feb0e90d,0x4f4301541403d03e,0x0463feb5eb54eb0e,0xb41eb586feb40eb3,0xeb4341eb48b08b1e,0x15b71df043405414,0x010751df16beb4eb,0x8baaf13138b16b05,0xdf0ebc81dfd81df3,0xf04040eb3123fd71,0x08be71dff4f01a0d,0xdfd71df1f71dfbaf,0x1df36b8b388f0631,0xfd71df8b72f030c8,0xb0130a3f6b97f069,0x36b030e71df8b136,0x182ff71df01d81df,0x41df36b0fda3f19b,0xbc9feb302b041404,0xf8b841df1e81df32,0x49f016b19b10281d,0x9b30f4f8b136b035,0x48b0df4f3e71df03,0x10d9f8b1f81df36b,0x410d9ff71df1eb40,0x408b8c1bfe9f8b53,0x408b08b8bf0981df,0xfeb1931df680df8c,0x29fa81df8be8f3f9,0x03030403c1680df4,0xc5feb680dfe4f404,0x6ba4feb3c9f41eb0,0xf430141435340383,0xc71dfeb40eb5170d,0x414170df340170df,0xb414141781df46b0,0x0d71df73feb5404e,0x0dfa81dfeb343404,0x1459f1b6f36bebf6,0x5881df2b145cf16b,0xb46f1416b0505343,0x1dfd81df1a1feb0e,0xeb054eb34eb414f8,0xf9fe5feb341c81df,0x66feb92f056f136b,0xb32beb013a3f2b10,0x6b2dbc4bb2b34bb2,0x55b1bb5b16bbb5b1,0x0b0c6f6213d6f230,0x4d5b1218fbc0bbb6,0x245b76f12010b202,0x1ed028fbc14146a6,0x464141414141418b,0x591df0691df1305f,0x0201e6f3f91df042,0xc6f3102691df3102,0x591df0cf491df91f,0xe6f2aff3f1af03f0,0xd20219afe91df43f,0x0bd02bbd1eb40234,0x0dc2010ebbd38f2b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jc,Kj,Je,Jb,Jt,Jd,Jf],[Jc,Kj,Je,Jb,Ja,Jo,Jd,Jh],[Jc,Kj,Je,Jb,Ja,JC,Jd,Jf],[Jc,XJ,Jb,Ja,Jd,Jf],[Jc,XJ,Jb,Ja,Jd,Jf,Jh],[Jc,0xbbb03330bbb03330,Jb,Ja,Jd,Jf],[Jc,Qu,Jb,Ja,Jd,Jf],[Jc,Qu,Jb,Ja,Jd,Jf,Jh],[Jc,0xc000cc00ff00ff00,J1,Jb,Jd,Jf],[Jc,0xc400c400ff00ff00,J2,Jb,Jd,Jf],[Jc,Kk,Ja,Jo,Jd,Jh],[Jc,JE,Jb,Ja,Jd,Km,Jf],[Jc,JE,Jb,Ja,Jd,KY,Jf],[Jc,JE,Jb,Ja,Jd,Kn,Jf],[Jc,Je,Jb,0xfafa00faf0f000f0,Ja,Jd,Jf],[Jc,Je,Jb,0xfafa5050f0f05050,Ja,Jd,Jf],[Jc,Je,Jb,0xfafaaaaaf0f0aaaa,Ja,Jd,Jf],[Jc,Je,Jb,VM,Jd,Km,Jf],[Jc,Je,Jb,Jt,Jd,Km,Jf],[Jc,Je,Jb,Jt,Jd,KY,Jf],[Jc,Je,Jb,Jt,Jd,Kn,Jf],[Jc,Je,Jb,Ja,KS,Jd,Yc,Jf],[Jc,Je,Jb,Ja,JC,0xffffaaaaf0f0aaaa,Jf],[Jc,Je,Jb,Ja,Jd,0xffff00f055f500f0,Jf],[Jc,Je,Jb,Ja,Jd,Yc,Jf],[Jc,Je,Jb,Ja,Jd,Vj,Jh],[Jc,Je,Jb,Ja,Jd,0xffff5500f5f05500,Jf],[Jc,Je,Jb,Ja,Jd,0xffff555550505050,Jh],[Jc,Je,Jb,Ja,Jd,0xffff5555a0a00000,Jf],[Jc,Je,Jb,Ja,Jd,0xffffa0a0f5f5a0a0,Jf],[Jc,Je,Jb,Ja,Jd,0xffffaaaaa0a0aaaa,Jf],[Jc,Je,Jb,Ja,Jd,0xffffaaaaf5f50000,Jf],[Jc,Je,Jb,J9,Kd,Jd,Jf],[Jc,Je,Jm,Ja,Jd,JJ],[Jc,Je,JN,Jk,Jd,Jf,Jh],[Jc,Je,Ja,Kv,0xfffaf0f0f0f0f0f0,Jf],[Jc,Je,Ja,Jk,Kd,Jd,Jh],[Jc,0xeac0eecceac0eecc,Jb,Ja,Jd,Jf],[Jc,Jb,Ja,X6,Jd,Jf],[Jc,Jb,Ja,X6,Jd,Jf,Jh],[Jc,Jb,Ja,0xffc4c4c4ffc4c4c4,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 223) (nx := stop_x_6) (decHints stop_P 143 [0x2b202bfb62beb15f,0xbc2b62b402a9f83f,0x5b0435012bfb2b20,0x32a1df410448fcd0,0x10b20bbb6141f5f4,0xd016c1e4f4105b34,0x2b3021022c60ab04,0xc5beb02bc9f8b05b,0xdd058f2b62b22d28,0xbeb353635b2b8b2b,0x31213428b0b138ba,0x61013010f1eb6a3f,0xc2b0bc0bc026262a,439298]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 659 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[QK,Jv,Jc,Je,Jb,Ja,Jd,Jf],[QK,Jc,Je,Jb,JD,Ja,Jd,Jf],[QL,Jy,Jc,Je,Jb,Ja,Jd,Jf],[QL,Jz,Jc,Je,Jb,Ja,Jd,Jf],[VX,JI,Jc,Je,Jb,Ja,Jd],[Ju,Jv,Jg,Jc,Je,Jb,Ja,Jf],[Ju,Ji,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ju,JI,Jg,Jc,Je,Jb,Ja,Jd],[Ju,JI,Jc,Je,Jb,Ja,Jd],[Ju,Jj,Jc,Jb,Ja,Jd,Jf],[Ju,Jy,Jg,Je,Jb,Ja,Jd,Jf],[Ju,JH,Jc,Je,Jb,Ja,Jd,Jf],[Ju,JY,Jc,Je,Jb,Ja,Jd],[Ju,Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Ju,Jg,Jc,Je,Jb,Ja,Jd,Jh],[Ju,Jg,Je,Jb,Ja,Jl,Jf],[2863311360,Kq,Je,Jb,Ja,Jd,Jf],[Jq,Jx,Ji,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jx,JI,Jc,Je,Jb,Ja,Jd],[Jq,Jx,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jq,Jx,Jc,Je,Jb,Ja,Jd,Jh],[Jq,Jv,Ji,Jc,Je,Jb,Jd,Jf],[Jq,Jv,Jc,Je,Jb,Ja,Jd,Jh],[Jq,JL,Jc,Jb,Ja,Jd,Jf],[Jq,Ji,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Ji,Jc,Je,Ja,Jd,Jh],[Jq,JI,Jg,Jc,Je,Jb,Ja,Jd],[Jq,0x0f0f0f0faaaaaaaa,Jc,Je,Jb,Ja,Jd],[Jq,Jj,Jc,Jb,Ja,Jd,Jf],[Jq,JM,Jc,Jb,Ja,Jd,Jf],[Jq,Q0,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Qq,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jz,Jc,Je,Jb,Ja,Jd,Jh],[Jq,Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jq,Jg,Jc,Je,Jb,Ja,Jd,Jh],[Jq,Kq,Je,Jb,Ja,Jd,Jf],[Jq,Jc,J1,Jb,Ja,Jd,Jf],[Jq,Jc,J2,Jb,Ja,Jd,Jf],[Jq,Jc,Kk,Jb,Ja,Jd,Jf],[Jq,Jc,Je,J7,Jb,Jd,Jf],[Jq,Jc,Je,Jb,J8,Jd,Jf],[Jq,Jc,Je,Jb,KC,Ja,Jd,Jf],[Jq,Jc,Je,Jb,JD,Ja,Jd,Jh],[Jq,Jc,Je,Jb,0xff000000ffaa0000,Ja,Jd,Jf],[Jq,Jc,Je,Jb,Ja,KX,Jd,Jf],[Jq,Jc,Je,Jb,Ja,QH,Jd,Jf],[Jq,Jc,Je,Jb,J9,Jd,Jf],[Jq,Jc,Je,Jb,J3,Jd,Jf],[Jq,Jc,Je,Ja,Jk,Jd,Jh],[Ku,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[Ku,Jj,Jc,Jb,Ja,Jd,Jf],[Ku,Jg,Jc,Je,Jm,Ja,Jd,Jf],[Ku,Jg,Je,Jb,Ja,Jl,Jf],[Ku,Jc,Je,Jm,Ja,Jd,Jf],[JZ,Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf],[JZ,Jg,Jc,Je,Jb,Ja,Jd,Jf],[VY,JI,Jc,Je,Jb,Ja,Jd],[Ke,JI,Jg,Jc,Je,Jb,Ja,Jd],[Ke,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[Ke,Jj,Jc,Jb,Ja,Jd,Jf],[Ke,Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf],[Ke,Jg,Jc,Je,Jb,Ja,Jd,Jh],[Ke,Jg,Jc,Je,Jb,Kg,Jd,Jf],[Ke,Jc,J1,Jb,Ja,Jd,Jf],[Ke,Jc,J2,Jb,Ja,Jd,Jf],[4289331200,Jc,Je,Jb,Ja,Kv,Jf],[Vn,Jg,Jc,Je,Jb,Ja,Jd,Jf],[VZ,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Qn,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JL,Jc,Jb,Ja,Jd,Jf],[Jr,Ji,Jy,Jc,Je,Jb,Jd,Jf],[Jr,Ji,Jw,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Ji,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Ji,Jc,Je,Ja,Jd,Jh],[Jr,Qa,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JI,Jw,Jc,Je,Jb,Ja,Jd],[Jr,JI,Jg,Jc,Je,Jb,Ja,Jd],[Jr,0x0f0f0f0fffff0000,Jc,Je,Jb,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 1093 [0x178b02531df12b0f,0x232178b1218b136c,0xb01220f1518b134a,0x7ebdc78b09852df8,0x078b026b28b028b0,0x105b60f2b28b075b,0x40f8b0731df8b2b0,0x8c7c8b0d8b3abfa6,0x12a1df411f90f68b,0xd13f261e71df36b0,0xfc1fabd0f2db48c4,0x3d90f51f61f41fe0,0x4dbab3dab633d0db,0x0620ab2d1f3d2e3f,0x3d0db26202652f06,0x565351302df55d52,0x2f40ad0f62f05c3f,0x502b952df8bd1f07,0x7c08b6d5631152df,0xb8bbb8b82f41f08b,0xb268b501e52df502,0x2dfdb592fc1f050a,0xe0f81f05db2465e9,0xb62f261311c16b0a,0xff1f4d581f71f24a,0x9b2df5bdb8ca2f91,0x72f425b1b0d2df41,0xe1f5b2492f24ab42,0x43d51fa2f02f482f,0x2e2df59b540f511f,0x0d58f2df7c505351,0x07c61ff1f05057c5,0x7207c03f52f002f4,0x356326256b9c24c2,0x65b8b0621204f061,0xf6abe3f603620f0f,0xb260e3f5b66b20e3,0xb5b1b2f562120632,0xbe7f80f5b15b25b4,0x5f5b280f12125b35,0xb6f0fb2f5b9b5b44,0x421d60df128bbf65,0x6202931df1c2f262,0xc2f26b21280fab21,0xf640160a20f61624,0x57f1613062146123,0x0f6216b212648c64,0xfe6f2bb15f26a1fa,0xbe3fc2f2f0fa1fc0,0xe3f46abe3f6db10d,0x65656b96066b2162,0x05656133f640160a,0x6b60343f68b01656,0xb1c0dfa5356b66b0,0x16b5b1ab5ab1d8ba,0x480f1ab243f62162,0x126310625b15b6b2,0x424153f565621212,0x425b9b0d2df414db,0x2f5b24121ab4233f,0xb9c46a1f53f5b5cd,0xb26020bab57b9c2b,0xb12fab6020b26020,0x1204126020b26020,0x23fbc91214120254,0x62632032bb424ab2,0x8b26428b4a232bb2,0x2320b28b412320b9,0x8b2a2320b25e43df,0x53f253df20b26b0b,0x19f1df4112f2b2f1,0x31013414f35b241a,0xa4d2df1b51b0117f,0x7f411b41b14f425b,0x16b3c156b2df1036,0x42a252101424f67f,0x2ab477f20451b213,0xb121b0b241cbaf0b,0x9af425b403055b00,0xf5b0b42487f24ab2,0x1c8afaaf97f43f0d,0x1bb3d022b6fe0df4,0x0af1df41011b02b0,0xcdc6465f64dc241a,0xc01b1c5c03df101a,0x5b2411b212ac2df1,0x1b2412b1b2b2b2df,0x8b358410f3f4142b,0x61b18401b65f425b,0x29b2727c0101262b,0xb5b08bb5232a7c26,0x8b28b1ba7f428b41,0xb411b6af0df8b3bb,0x12b41b2412b41a10,0x106a05b03038b063,0x1df82b7f0a6230a0,0xe2f2025b2b201276,0xb6daf2b30201402b,0x12040122f0202048,0x020405b4dfaf2b30,0x6a1df2fd34f02032,0x22f034fe2f2bbb6f,0xb2cab8b5a1ab10f2,0x6306260ecab4abaa,0xdb3d6db63263c0ab,0xd2b40ab3d03d0db2,0x0003260622b23023]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jr,Jj,Jc,Jb,Ja,Jd,Jf],[Jr,JM,Jc,Jb,Ja,Jd,Jf],[Jr,Jy,Jc,Je,Jb,Ja,Jd,Jh],[Jr,Jw,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jr,Jw,Jc,Je,Jb,Ja,Jd,Jh],[Jr,Kw,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jz,Jc,Je,Jb,Ja,Jd,Jh],[Jr,0xaa00aa00aaaaaa00,Jc,Je,Jb,Ja,Jd,Jf],[Jr,KH,Jc,Je,Jb,Ja,Jd,Jf],[Jr,KO,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jr,Jg,Jc,Je,Jb,Ja,Jd,Jh],[Jr,Jc,J1,Jb,Ja,Jd,Jf],[Jr,Jc,J2,Jb,Ja,Jd,Jf],[Jr,Jc,Kk,Jb,Ja,Jd,Jf],[Jr,Jc,Je,J7,Jb,Jd,Jf],[Jr,Jc,Je,Jb,J8,Jd,Jf],[Jr,Jc,Je,Jb,JD,Ja,Jd,Jh],[Jr,Jc,Je,Jb,Ja,Kv,Jf],[Jr,Jc,Je,Jb,J9,Jd,Jf],[Jr,Jc,Je,Jb,J3,Jd,Jf],[Jr,Jc,Je,Ja,Jk,Jd,Jh],[V0,JI,Jc,Je,Jb,Ja,Jd],[Jx,JL,Jc,Jb,Ja,Jf],[Jx,Ji,Jc,Je,Ja,Jd,Jf,Jh],[Jx,JG,Jc,Je,Jb,Jd,Jf],[Jx,JG,Jc,Je,Jb,Jd,Jf,Jh],[Jx,JR,Jc,Je,Jb,Ja,Jf],[Jx,Qq,Jc,Je,Jb,Ja,Jf],[Jx,Jn,Jc,Je,Jb,Ja,Jd,Jh],[Jx,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jx,Jc,Je,Jb,Qw,Ja,Jd,Jf],[Jx,Jc,Je,Jb,KC,Ja,Jf],[Jx,Jc,Je,Jb,Kl,Ja,Jd,Jf],[Jx,Jc,Je,Jb,JD,Ja,Jf,Jh],[Jx,Jc,Je,Jb,VN,Ja,Jf],[Jx,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jx,Jc,Je,Jb,Ja,KX,Jf],[Jx,Jc,Je,Jb,Ja,KR,Jd],[Jx,Jc,Je,Jb,Ja,QH,Jf],[Jx,Jc,Je,Jb,Ja,Kd,Jf],[Jx,Jc,Je,Jb,Ja,JC,Jf],[Jx,Jc,Je,Jb,Ja,JC,Jf,Jh],[Jx,Jc,Je,Jb,Ja,VS,Jf],[Jx,Jc,Je,Jb,Ja,Jd,Jf,JJ],[Jx,Jc,Je,Jb,Ja,Jd,Jf,K2],[Jx,Jc,Je,Jb,Ja,Jd,Jf,K7],[Jx,Jc,Je,Jb,Ja,Jd,JJ],[Jx,Jc,Je,Jb,J9,Jd,Jf],[Jx,Jc,Je,Ja,Jk,Jd,Jf,Jh],[0x0000aaaa00aaaaaa,Jc,Je,Jb,Ja,Jd,Jf],[KL,Jc,Je,Jb,Ja,JC,Jd,Jf],[KL,Jc,Je,Jb,Ja,Jd,Jf],[KL,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0x0000aaaaa0a0aaaa,Jc,Je,Jb,Ja,Jd,Jf],[JQ,Ji,Jc,Je,Jb,Ja,Jd,Jf],[JQ,J0,Jc,Je,Jb,Ja,Jd,Jf],[JQ,JP,Jc,Je,Jb,Ja,Jd,Jf],[JQ,Jw,Je,Jb,Ja,Jd,Jf],[JQ,Jg,Je,Jb,Ja,Jd,Jf],[JQ,Jc,Je,JV,Jb,Ja,Jd,Jf],[JQ,Jc,Je,Jb,Ja,Jk,Jd,Jf],[JQ,Jc,Je,Jb,Ja,Jd,Jh],[0x0000aaaaf0f0fafa,Jc,Je,Jb,Ja,Jd,Jf],[Kz,Jc,Je,Jb,Ja,KS,Jf],[Kz,Jc,Je,Kl,Ja,Jd,Jf],[0x0000f0f05050f0f0,Jc,Je,Jb,Ja,KS,Jd,Jf],[0x0000f0f0a0a0f0f0,Jc,Je,Jb,Ja,Kd,Jd,Jf],[0x0000f0f0aaaafafa,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 947 [0x035b630a0106ab0f,0xf032360f01065c7f,0x0ab22b202a52df75,0x2010e2f22bf70df2,0x2f402b022b22b310,0xc62dff70df4244b3,0xaf424022b243c414,0x3d22f32f4f70df0e,0x5ba20b38b3203284,0xb275f022b25b12a3,0x06b266b2322b5b0a,0x628b521232020262,0x6b2328b28b24c8b2,0x8b2b5b8b262b8b12,0x022b22b202b31012,0xf5b4b4240d7f402b,0x42c7f4243c419b2d,0xf43c0caf424020ab,0x6206243c43d34fd7,0x62324c26206502a2,0x62062344f24c2620,0x022b282620650282,0xb7f2b904304142c2,0xa7c26727c4324ab2,0xb2328b20b2521232,0xdf232a20b513df26,0x4f232f0d7f20b613,0x19b89b826ab624b4,0xb3205f3201b3654f,0x0f010303e91df20b,0x3231b85f3010f2bf,0x30b323435b36b30b,0x5b35b032c1df5b32,0xc010a6364f6c50f3,0x09035b313a174f07,0x413df5b906b25b4b,0x3235b05b05b74f03,0x55b3a33df5b0200b,0xb5256c5384f5b303,0x2566c65c66c6256a,0xdf6c02010251ec15,0x54f101054b520d33,0xb22b43630a30302b,0x5b4143df5b0200b2,0x013a2b95f6c302b0,0x101031b39b34d8b1,0xf3c23ae7f6512ba0,0xb18b36c5b3c2443d,0x05b03c3990df5b18,0x3c23c26c405b0303,0x085f6c990df84f5b,0xb64f6c395f5b2b6c,0xbbb020bb323468a2,0xb5255b14302b5b35,0x3237d32346c1a140,0xb3231b35ca43df5b,0x0b3231b32b5b313b,0x016c0b3231b3a0f3,0x63a16c02b32b3b2f,0xb3c5ba18b6ca35b3,0x5b8b6c4da6c54d28,0x9505052515255b8c,0xc5bdd6cdd5a50515,0x5b8c5bfb0df5b8b6,0x14d054b6c16c026c,0xf0bf5b55b43c4d25,0xf6cfb0dfa5f6c5f7,0xf6cddb5f5b8b5b08,0x6bb35b30323add94,0xda0bb60216dd65bb,0x6c5fbbdd63f4bf6d,0x16add00b4d0dd602,0xc60b58b0b8b0ba35,0xb00b40bdd668f8b8,0xc05db18f6a656060,0xdba63f38f054ba69,0xdd58b68ba69c683f,0xc5bf9dadd4d8b9da,0x8f60260b15dd6dd9,0xb0b0a78fbbdd50b3,0x80f25b1616dd0b15,0xb60b943df5b35b96,0x48f5b18f680f83f5,0x78fdd58f2b0df28f,0xf6dd80f60b80fc5f,0x0f0b3bf73fdd0b2b,0x912135b30b30b138,0x103b04b03b050ab1,0x26ab41a1db191412,0x6760ab6aba8c698c,171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[0x0000fafafafafafa,Jc,Je,Jb,Ja,Jd,Jf],[0x0000ff000000f000,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jv,Ji,Jg,Jc,Je,Jb,Jf],[Jv,Ji,Jn,Jc,Je,Jb,Jd,Jf],[Jv,Ji,Jc,Je,Jd,Jf,Jh],[Jv,KE,Jg,Jc,Je,Jb,Ja,Jf],[Jv,Jj,Jg,Jc,Jb,Ja,Jf],[Jv,Jg,Jc,Je,Jb,Jm,Ja,Jf],[Jv,Jg,Jc,Je,Jb,Ja,Jf,Jp],[Jv,Jg,Jc,Je,Jb,Ja,Jf,Jh],[Jv,Jn,Jc,Je,Jb,Ja,Jd,Jh],[Jv,JB,Jc,Je,Jb,Ja,Jd,Jf],[Jv,JB,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jv,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jv,Jc,Je,Jb,Kl,Ja,Jd,Jf],[Jv,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Vo,Jc,Je,Jb,Ja,JC,Jd,Jf],[Vo,Jc,Je,Jb,Ja,Jd,Jf,Jh],[QO,Jc,Je,Jb,Ja,Jd,Jf],[QP,Ji,Jc,Je,Jb,Jd,Jf],[QP,Jc,Je,Jb,Ja,Jd,Jh],[0x0000ffaaffaaffaa,Jc,Je,Jb,Ja,Jd,Jf],[0x0000fff0fff0fff0,Jc,Je,Jb,Ja,Jd,Jf],[Kh,KH,Jc,Je,Jb,Ja,Jd,Jf],[Kh,Jc,Je,Jb,Qy,Ja,Jf],[Kh,Jc,Je,Jb,Ja,Kv,Jf],[Kh,Jc,Je,Jb,Ja,Jd,JJ],[Kh,Jc,Je,Jb,Ja,Jd,Qm],[Kh,Jc,Je,Jb,J9,Jd,Jf],[0x0000ffff000000f0,Jc,Je,Jb,Ja,Jd,JJ],[0x0000ffff00005050,Jc,Je,Jb,Ja,Jd,Qm],[J4,Ji,Jc,Je,Ja,Jd,Jf,Jh],[J4,JG,Jc,Je,Jb,Jd,Jf],[J4,J6,Jc,Je,Jb,Ja,Jd,Jf],[J4,Jg,Jc,Je,Jb,Ja,Jf,Jh],[J4,Jn,Jc,Je,Jb,Ja,Jd,Jh],[J4,JB,Jc,Je,Jb,Ja,Jd,Jf],[0x0000fffff0f0f0f0,Jc,Je,Jb,Ja,Jd,Jh],[0x000aaaaa000aaaaa,Jc,Je,Jb,Ja,Jd,Jf],[Vp,Jc,Jb,Ja,Kv,Jd,Jf],[Vp,Jc,Jb,Ja,Kv,Jf],[Vp,Jc,Jb,Ja,Jd,Jf],[0x0055ffff00000000,Jc,Je,Jb,Ja,Kv,Jf],[0x00a0aaaa00a0aaaa,Jc,Je,Jb,Ja,Jd,Jf],[QR,Jj,Jc,Jb,Ja,Jd,Jf],[QR,JH,Jc,Je,Jb,Jd,Jf],[QR,Jg,Je,Jb,Ja,Jl,Jf],[0x00aa0000aaaa0000,Jc,Je,Jb,Ja,Jd,Jf],[Kb,Jj,Jc,Jb,Ja,Jd,Jf],[Kb,JR,Jc,Je,Jb,Ja,Jd,Jf],[V1,Jc,Je,Jb,Ja,Jd,Jh],[0x00aaaaaa0000aaaa,Jc,Je,Jb,Ja,Jd,Jf],[Qn,Jg,Je,Jb,Ja,Jd,Jf],[Qn,Jc,Je,Jb,Ja,Jd,Jf,Jh],[V2,Jc,Jb,Ja,KX,Jd,Jf],[V2,Jc,Jb,Ja,Jd,Jf],[J5,Jc,Jb,Ja,Jd,Jf],[JL,Xc,Jc,Jb,Ja,Jd,Jf],[JL,JO,Jc,Jb,Ja,Jd,Jf],[JL,JP,Jc,Jb,Ja,Jd,Jf],[JL,JI,Jc,Jb,Ja,Jd,Jf],[JL,Jg,Jc,Jb,Ja,Jd,Jf],[JL,Jg,Jc,Jb,Ja,Jf],[JL,Jn,Jc,Jb,Ja,Jd,Jf],[JL,Jc,Jb,0xf0fcfcfcf0fcfcfc,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 794 [0x0b6f60df960b6b0f,0x43df6c0b126cab26,0x16b16c30110f2b10,0xf88f698f1ac81a0f,0xbb1491dfbbd5f190,0xf01606bf16103a8f,0x0f710fc0f1710fa4,0x10f670a1df10fad1,0xbc2e5fc2fa4f6d5f,0x2b11d16b310ff5f7,0x8b0131dfa11ba1bc,0x1614cac19b12d1a2,0xf1a1a1bc3100f16b,0xfe0df06f61b16f98,0xa63a0df066dfb2df,0x16ba67bf06f388f6,0xbc02d2df3d2df15c,0x18bf06fa11f616f1,0xf01b6d5fbc9bfb4f,0x3df20fb0b64bb13d,0x1fb0a4ffb101fb31,0x21515c151c13dfeb,0x8bfb29bf8b68b126,0x210bab25beb5beb0,0xe5fbc12b4f1713df,0xf6c200b126c726fb,0x0fb2630f5f71933d,0x6bf06c10c33df6c2,0xc200b126cab260fb,0x8b2b3072b1043df6,0xbabbb60a2b8b032b,0xc0631df2b12c02c2,0x69cbbf69c62162b2,0xb14b2b6bb31931df,0xb26f2b12c2b126fb,0x2c62c22c62b2c2b4,0x35313531bb10b016,0x6c620b62b362b3bb,0x32cb03df31bb3636,0x630b3531363632b9,0x2b932ca03df31bb3,0x2c81df6b02363623,0x2c8f02020bb3210f,0x1df36b30b0230b8f,0xb70f93936f3937fb,0x2df5b421f70ff6f5,0x03b970f91213b9f7,0xb21f9ebf45b70f02,0xb8f3b921fe8f45b0,0xc2425ba415c4970f,0x44ce8fdbf5b041c8,0x34842b04c8f1c40f,0x5b104bd13df036f4,0x21f5b9cbf03900b9,0x421f5c408c200b09,0x98c912128c545c45,0xc29d8f8c08c0203b,0x934b30b328c2dbf8,0x3935b30323a32b93,0x79b7676a36a3079b,0x3a236364c79b3a36,0xdf30c70df35b3032,0x50a2df7b532d0712,0x340fa1b58162df51,0x050cf2df2f2df39b,0x36282129b2753435,0xb0ed6ed50ed60a36,0xb37b06b03a213124,0x15b1213123434159,0x372d403a3a3936bc,0x541df89b079b0a30,0x1df10637b0fbf39b,0x0f1013a17b714cac,0x3a3a3a8731a76262,0xf9b01060762b4d20,0x451dfa831cfa4c27,0xa867b040a819b810,0xa7b1f8fa89b27fa8,0x051df693f17b609f,0x001a07810cf09b03]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[JL,Jc,Jb,JD,Ja,Jd,Jf,Jh],[JL,Jc,Jb,Ja,0xff33333300000000,Jd,Jf],[JL,Jc,Jb,Ja,Qj,Jd,Jf],[JL,Jc,Jb,Ja,Jo,Jd,Jf],[JL,Jc,Jb,Ja,Jd,Jf,0xffffffff00cccccc],[JL,Jc,Jb,Ja,Jd,Jf,Jh],[JL,Jc,Jb,Ja,Jd,Jf,QJ],[Ji,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[Ji,Jj,Jc,Jb,Ja,Jd,Jf],[Ji,Jy,Jg,Je,Jb,Jd,Jf],[Ji,Jy,Jc,Je,Jb,Jo,Jd,Jf],[Ji,Jy,Jc,Je,Jd,Jf,Jh],[Ji,QX,Jc,Je,Jb,Jd,Jf],[Ji,JH,Jg,Jc,Je,Jb,Jd,Jf],[Ji,JH,Jc,Je,Jb,Jd,Jf],[Ji,Jw,Jc,Je,Ja,Jd,Jf,Jh],[Ji,JR,Jc,Je,Jb,Ja,Jd,Jf],[Ji,J6,Jc,Je,Ja,Jd,Jf,Jh],[Ji,JY,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Q1,Jc,Je,Jb,Jd,Jf],[Ji,JT,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jg,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Jb,JS,Jd,Jf],[Ji,Jg,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Ji,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[Ji,Jg,Jc,Je,Jm,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Ja,Jd,Jf,Jh],[Ji,Jg,Je,Jb,Ja,Jl,Jf],[Ji,Q3,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Q7,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jn,Jc,Je,Ja,Jd,Jh],[Ji,Kc,Jc,Je,Jb,Ja,Jd,Jf],[Ji,JB,Jc,Je,Ja,Jd,Jf,Jh],[Ji,KP,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jc,JE,Ja,Jd,Jf,Jh],[Ji,Jc,Je,Jb,QC,Jd,Jf],[Ji,Jc,Je,Jb,QD,Jd,Jf],[Ji,Jc,Je,Jb,QE,Jd,Jf],[Ji,Jc,Je,Jb,X3,Jd,Jf],[Ji,Jc,Je,Jb,X4,Jd,Jf],[Ji,Jc,Je,Jb,Ja,Kd,Jd,Jf],[Ji,Jc,Je,Jb,Ja,KS,Jd,Jf],[Ji,Jc,Je,XT,Ja,Jd,Jf],[Ji,Jc,Je,XW,Ja,Jd,Jf],[Ji,Jc,Je,Jm,Ja,Jd,Jf],[Ji,Jc,Je,Kl,Ja,Jd,Jf],[Ji,Jc,Je,Jt,Jd,Jf],[Ji,Jc,Je,Jt,Jd,Jf,Jh],[Ji,Jc,Je,Ja,Jo,Jd,Jh],[Ji,Jc,Je,Ja,JC,Jd,Jf,Jh],[Ji,Jc,Je,Ja,Jd,Jl,Jf,Jh],[Ji,Jc,Je,Ja,Jd,Ko,Jf],[Ji,Jc,Je,Ks,Jd,Jf],[V5,Jc,Je,Jb,Ja,Jd,Jf],[QS,Jg,Jc,Je,Ja,Jd,Jf],[V6,Jc,Je,Jb,Ja,Jd,Jf],[V7,Jc,Je,Jb,Ja,Jd,Jf],[0x00f0ffff00f000f0,Jc,Je,Jb,Ja,Jd,Jf],[J0,Jj,Jc,Jb,Ja,Jd,Jf],[Xa,Jc,Je,Jb,Ja,Jd,Jh],[KA,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[KA,Jj,Jc,Jb,Ja,Jd,Jf],[KA,Jg,Je,Jb,Ja,Jl,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 987 [0x121073cfbc020b0f,0x51df2b9b2b703030,0x133cf2b108072b76,0xabc0872cf0139f63,0x41df9b42b12b3046,0x453df553dfbc02b7,0xf23f0cf654f093f4,0x1df767620f219f29,0xba20ab7f2cf47815,0x3acf1df9e1df1362,0x0f1df41a14c1539b,0x5cf49f36bfe1df01,0x59f1dc3d0f4cf6dc,0x022df812df32d1ac,0x3d51dfdc2d112df0,0x56fdc2bfd2b50f2b,0xb8bc4f2b41f46f01,0x68991df02c752dfb,0xc0f769f02b79f02b,0xfc0fadc0f10f0707,0xf69f0d4f7c4f691d,0xb814b2b52b266fe2,0x41a151ba17cfbb10,0x2b35f1b2b31d52df,0x18c1f9cf0acf8cf1,0x62df262df18961df,0xfcf12610bcf10b83,0xf0591df21bb1211b,0x22f66b66b89f10c0,0x0ed00b0565abb0a1,0xf0bb10ed012972df,0x312c0f6176f0eddc,0x99f13b1bb12d81df,0xfbb040b8f2626212,0xf71df2040564092d,0x2d6e0f0fc0b0bb31,0x0c2dffcf2b2d16b8,0xf2048c4dea2dfbb0,0xbbdcf1081df36b63,0xdf16a9fb9f0bd0b0,0xb8b8c612c2df5113,0x81df0206b20bb205,0xc2df4186f0dcf832,0x12d71df12c9f12bc,0xf335f881df10135f,0x4011d2df8b4d323d,0xf363f10202032020,0x6d4423df261f4fe9,0xcf2ec2df41db40d5,0x1df46f0b9f9cfab4,0x1ba1b88f1781df98,0x1b6d2df41ba1b8b5,0xf8cf1b5cf49fcc2b,0xbf80dfdc0b20b1ac,0xc0cc1a81df3156f1,0xc50df8af781df1b1,0x3df1c2df1bc9f98f,0xdf59ff3f0dbf3f62,0xba9f1bcf961dfd51,0xf2781dfe4f051f2b,0xf0471df571df371d,0xf86f1a6f01c4f0c0,0x1dff3f99fb71dfa1,0x6f1b35f1d5f10fc7,0x8fd9f34ff4ff3f89,0xf2df19b15ad2df1c,0xf2df0203dfdf2df0,0xdf0ecf1a81df36b1,0x3631fda6f161f981,0xbb83b03dfad35365,0x01a101a10bb36bb8,0x0bb1bb1016be03df,0xfc0fbb176f7cfbb2,0x81dfbbc0f2fb1086,0x0202f9ff81dfa4fe,0x02092025652723df,0xeb27dfb0b6f20201,0xfc0ffbccfe4f6cf0,0xfe5f212fb89fb71d,0x5823df913dfc6fa3,0x282832db393526d2,0x10c71dfd4f247f23,0xb1af0aff5fe81df2,0x32192b0b805f1837,0x322d92b9b2321912,0x3df6263bb21937b2,0x316e6f269240a254,0x43df343df12d60df,0x2a0fdb191a10d1a6,0x824b3ab1a60df1ab,0x25212814b13827b2,0x131bf80dff43df2a,0xf24bfb0252c50df2,0x3b16bf210281dfc0,0x096fc0f231f207b7,0x0af27ba3ff81df21,0xbb2b2afd6f210f27,0x60f4fc5f69fbb31f,0x10f26f1afbb62c6f,0x29d2c322c32d6f2c,0x85fd9fa5f1e4f66f,0xf26c3631df6c2f9f,0xb1a6f06322c02c2a,0x91df0b21bb3010f2,0x0e9f79f24b2a263f,0x881df3b781210f26,0x60626ad2b73bad18,0x4a1dfcc81b15f267,0xcc7b8ccdb7b5a1df,0x6a1df20270252128,0x304f4d0363235373,0x132bad3ad7373531,0x1df022b72b2010dc,0x4c3509b0adf1dfae,0x0ac636310136b1a6,0xbee2df09b35bd2df,0xba1df02d0aa1df36]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[KA,Jc,Je,Jb,JN,Jd,Jf],[KT,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[JG,Jw,Jc,Je,Jb,Jd,Jf],[JG,Jw,Jc,Je,Jb,Jd,Jf,Jh],[JG,J6,Jc,Je,Jb,Jd,Jf],[JG,Jg,Jc,Je,Jb,Jd,Jf],[JG,Jg,Jc,Je,Jb,Jd,Jf,Jh],[JG,Jn,Jc,Je,Jb,Jd,Jh],[JG,JB,Jc,Je,Jb,Jd,Jf],[JG,Jc,JE,Jb,Jd,Jf],[JG,Jc,Je,Jb,Jo,Jd,Jh],[JG,Jc,Je,Jb,JC,Jd,Jf],[JG,Jc,Je,Jb,Jd,Jl,Jf],[JG,Jc,Je,Jb,Jd,Jl,Jf,Jh],[0x00ffaaff0000aaaa,Jc,Je,Jb,Ja,Jd,Jf],[K9,Jc,Je,Jb,Ja,Jd,Jf],[K9,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0x0505ffff00000000,Jc,Je,Jb,Qy,Ja,Jd,Jf],[KE,Jj,Jc,Jb,Ja,Jd,Jf],[KE,JX,Jc,Je,Ja,Jd,Jf],[KE,Jy,Jg,Je,Jb,Ja,Jd,Jf],[KE,JH,Jc,Je,Jb,Ja,Jd,Jf],[KE,Jg,Je,Jb,Ja,Jl,Jf],[0x0a0a0000aaaa0000,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jj,Jc,Jb,Ja,Jd,Jf],[JO,JM,Jc,Jb,Ja,Jd,Jf],[JO,JR,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jc,Je,Jb,Ja,Vi,Jd,Jf],[JO,Jc,Je,Jb,Ja,Kd,Jd,Jf],[0x0a0a0a0aff0aff0a,Jc,Je,Jb,Ja,Jd,Jf],[0x0a0a0a0affff0a0a,Jc,Je,Jb,Ja,Jd,Jf],[0x0a0aaaaa0000aaaa,Jc,Je,Jb,Ja,Jd,Jf],[Qa,Jw,Je,Jb,Ja,Jd,Jf],[Qa,Jg,Je,Jb,Ja,Jd,Jf],[Qa,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Xd,Jc,Je,Jb,Ja,Jd,Jf],[0x0a0affff00000000,Jc,Je,Jb,KC,Ja,Jd,Jf],[0x0a0affff0a0a0a0a,Jc,Je,Jb,Ja,Jd,Jf],[0x0aaa00000aaa0000,Jc,Je,Jb,Ja,Jd,Jf],[0x0aff0aff00000000,Jc,Je,Jb,J8,Jd,Jf],[Kp,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[Kp,Jj,Jc,Jb,Ja,Jd,Jf],[Kp,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[JP,Jj,Jc,Jb,Ja,Jd,Jf],[JP,JM,Jc,Jb,Ja,Jd,Jf],[JP,Kc,Jc,Je,Jb,Ja,Jd,Jf],[JP,Q8,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0f0000afafaaaa,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0f0000ff0fff00,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0f0a0affffaaaa,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jj,Jg,Jc,Jb,Ja,Jd,Jf],[JI,Jj,Jc,Jb,Ja,Jd,Jf],[JI,JM,Jc,Jb,Ja,Jd,Jf],[JI,Jg,Je,Jb,Ja,Jl,Jf],[JI,Kc,Jc,Je,Jb,Ja,Jd],[JI,Q8,Jc,Je,Jb,Ja,Jd],[JI,Jc,Je,Jb,QD,Ja,Jd],[JI,Jc,Je,Jb,QE,Ja,Jd],[JI,Jc,Je,Jb,Ja,Vi,Jd],[JI,Jc,Je,Jb,Ja,Kd,Jd],[JI,Jc,Je,Jb,Ja,Jd,VU],[JI,Jc,Je,Jb,Ja,Jd,Yg],[JI,Jc,Je,Jb,Ja,Jd,Yi]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 735 [0x07ba1df06cb6bb0f,0xca1df26db0db0db2,0xfa1df0ea1dfda1df,0x36b0b6b26b1b6b5b,0x6b0b6b246b16b46b,0xdfeb35b1c1df46b2,0xb36b466b2d42d3b1,0x1df6b0b6b70c1df6,0x1dfac50f1b93b96b,0x3bcb1df1b1b1df0b,0xac35f242435f6b1b,0x1bac5b6bdb1df36b,0xb1df425bd80df1b4,0xc8b1df4240b41b22,0x5beb1df37b1df5b1,0xcab1df6b1df9b1df,0xfb36fbb1df41c1ba,0x5b6b5b6b5b1df0b9,0x5b3b9fb0bfb2d96b,0x1dfeb35b3eb8b1df,0x5b6b9b1df5b3b94b,0xdf79793b93b1df6b,0x3f0b92c9392d3ab1,0xdf42c30b20b94347,0x46b494f6c6b6c8b1,0x6b92c9464f3bb1df,0xb03230b32ddb1df3,0x0b6c6b3ebeb1df45,0x35013233c1dfeb23,0x373739b3539b3638,0x1df41364c1df32b7,0x25c1df341240ab74,0x1df43050f316c1df,0x60b69b62620b637c,0x2dfac5b3f5cc6c6a,0x0912df5602df1532,0xa2df1ba348bcd435,0x50f41b51baaba757,0x452df512b1b5dc2b,0x12b1b1352b1d8b30,0xb28b10f52df511b5,0x2d58d59b540f5410,0x53e2df1d585403df,0xeb4151d5350ef2df,0xb2751d3419c1df1d,0x22df19b712a211b9,0x5b6151013a502df4,0x1515101357b7578c,0xb7c00ba8ba505326,0x8b0b50b8b0b72df8,0x22bbb1dc2b0b7c0b,0xf65698b27b22b12b,0x712628b6218be43d,0x0252101bb6bbb2b2,0x5ec05ec151010501,0xa58b18ba2cec1ba3,0xcfb0df2c8b3fb0df,0x1ec6b126ec7b71ae,0x5410bec1a0b16c12,0x680b62827b1b9b27,0x1010106b013030bb,0x4ccc020234040ab0,0xa30102df522df31a,0x1529b642df34d403,0x102302060f301873,0x2ab513df0a058b02,0x21bb21bc2b120ab0,0x123bb87312636128,0x46aff1dfce1df010,0x6d1f03d63cd10cc0,0x010760106017f601,0xdf03c05fd2df0106,0x2fbc1df03eb10ca0,0x60ab2ab010209015,0x090122b691bbfb09,0xb26203d16962bbb1,0x2029b026ab4b202a,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[JI,Jc,Je,Jb,Ja,Jd,VV],[JW,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JW,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[0x0f0fafaf0000aaaa,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0fff0f0000ff00,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0fffff0a0aaaaa,Jc,Je,Jb,Ja,Jd,Jf],[0x0fff00ff00000000,Jc,Je,J7,Jb,Jd,Jf],[0x3b003b003b003b00,Jc,J2,Jb,Ja,Jd,Jf],[0x3b3b3b3b00000000,Jc,J2,Jb,Ja,Jd,Jf],[0x3f0033003f003300,Jc,J1,Jb,Ja,Jd,Jf],[0x3f3f333300000000,Jc,J1,Jb,Ja,Jd,Jf],[Xj,Jc,XH,Jb,Ja,Jd,Jf],[Xj,Jc,Jb,Ja,Jd,Jf],[Vq,Kq,Jc,Jb,Ja,Jd,Jf],[Vq,Kq,Jb,Ja,Jd,Jf],[Vq,Jc,Jb,Ja,Jd,Jf],[Xk,Vz,Jc,Jb,Ja,Jd,Jf],[Xk,Jc,Jb,Ja,Jd,Jf],[Jj,JX,Jg,Jc,Jb,Ja,Jd,Jf],[Jj,JX,Jc,Jb,Ja,Jd,Jf],[Jj,Jy,Jg,Jb,Ja,Jd,Jf],[Jj,JH,Jg,Jc,Jb,Ja,Jd,Jf],[Jj,JH,Jc,Jb,Ja,Jd,Jf],[Jj,JY,Jg,Jc,Jb,Ja,Jd,Jf],[Jj,JY,Jc,Jb,Ja,Jd,Jf],[Jj,Qd,Jc,Jb,Ja,Jd,Jf],[Jj,JU,Jc,Jb,Ja,Jd,Jf],[Jj,KU,Jc,Jb,Ja,Jd,Jf],[Jj,Jz,Jg,Jb,Ja,Jd,Jf],[Jj,Jz,Jc,Jb,Ja,Jd,Jf],[Jj,JT,Jc,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,JA,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,KQ,Jb,Ja,Jd,Jf],[Jj,Jg,Jc,Jb,Jm,Ja,Jd,Jf],[Jj,Jg,Jc,Jb,JD,Ja,Jf],[Jj,Jg,Jc,Jb,JS,Ja,Jd,Jf],[Jj,Jg,Jc,Jb,Ja,Kg,Jd,Jf],[Jj,Jg,Jc,Jb,Ja,Jk,Jd,Jf],[Jj,Jg,Jc,Jb,Ja,Jd,Jf,Jp],[Jj,Jg,Jc,Jb,Ja,Jd,Jf,Jh],[Jj,Jg,Jc,Jb,Ja,Jd,Jf,KD],[Jj,Jg,Jb,Ja,Jl,Jf],[Jj,Jn,Jc,Jb,Ja,Jd,Jf],[Jj,Jc,0xb0b03030b0b03030,Jb,Ja,Jd,Jf],[Jj,Jc,0xbb003300bb003300,Jb,Ja,Jd,Jf],[Jj,Jc,XK,Jb,Ja,Jd,Jf],[Jj,Jc,JA,Jb,Ja,Jd,Jf],[Jj,Jc,JV,Jb,Ja,Jd,Jf],[Jj,Jc,KQ,Jb,Ja,Jd,Jf],[Jj,Jc,Jb,0xf4f4fcfcf4f4fcfc,Ja,Jd,Jf],[Jj,Jc,Jb,Jm,Ja,Jd,Jf],[Jj,Jc,Jb,JD,Ja,Jd,Jf],[Jj,Jc,Jb,JS,Ja,Jd,Jf],[Jj,Jc,Jb,Ja,0xff44ffccff44ffcc,Jd,Jf],[Jj,Jc,Jb,Ja,Kg,Jd,Jf],[Jj,Jc,Jb,Ja,Jk,Jd,Jf],[Jj,Jc,Jb,Ja,Jo,Jd,Jf],[Jj,Jc,Jb,Ja,Jd,Jf,Yh],[Jj,Jc,Jb,Ja,Jd,Jf,Jp],[Jj,Jc,Jb,Ja,Jd,Jf,Jh],[Jj,Jc,Jb,Ja,Jd,Jf,KD],[0x4444cccccccccccc,Jg,Jc,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 771 [0xcdb1c9626a2abb0f,0x108b31c750df5151,0xfcc1df750df6c040,0x1dfabfc1df1cdc1d,0x3d20b3deb1d1df2d,0x1df3d1df750df0b2,0xe3feb6d1df6ceb0d,0x3d7bf5d1df4750df,0x1dfabec1df214db2,0xab603d47d1df0b4d,0x01a1010ab6ab0ab0,0xb610727b827b41ab,0x10125733df075703,0x326633df07a703b6,0x6b2c079b3a3039b9,0x6b56b04c6b56b04c,0x14c72d56b04c7070,0x015104c12c079b4c,0xf435b3f175079b01,0xf5153be1df011f1d,0xdf31413fd1df0e1d,0xc1ef1df0222dfa12,0x1dc4c030ac1e1dfd,0x56510131035acdc0,0xc3f00a0df0101410,0xfd1df6e1df403046,0x10601702df6a60a6,0x5410b12df35280df,0x22df17dc10c12df3,0x04c54c0bc03e1df8,0xf5905019b705354c,0x02e1df1922dfb02d,0xe1df054e1df622df,0xd0635802df8b06b8,0x02dfde1df06b6302,0x15cc010106cc504a,0x1dc6e1dfc02df513,0x0449f2f1df5f1dfa,0xa9ba019ba1040a03,0x5212df8bdcac19b6,0x6b04a1df3f1df106,0x1305050312df5153,0xdc519b1ac46a41a3,0xdf6dc3a22df2f1df,0xf1df1dc3dc62f412,0xc02df5c3f04dc104,0xf05056312df0e1df,0x346cc1df5b157f1d,0xb22dfcd5b549b424,0xf8e1df4031e1df14,0x7e1df45f12df4572,0xf9b5b55b8f1df010,0xe1df4104159f4f1d,0x63244c4a0b1df43e,0x9b40f65b64030103,0x5e1df9b0315f1df5,0xdf08f1df107f1df5,0xf0503d02df69b6f1,0x30d12df3532bbf1d,0xf3c22dfe02df6501,0xfad1df722df09d1d,0x6e12df316301002d,0x7a1df402df101013,0x153b3f15cd510153,0x5151513515151515,0xfcd1a3a5cfa22df1,0x13a131cd14f1b22d,0x77ff12dfcd0902df,0x4c73a3a313dc09af,0x2105a1dfd22df101,0x039b65f32d4c2d01,0xfdc333df2d9ba7f3,0xf01612df6313e22d,0x04605122df05512d,0x46565c3f05c3f504,0xcf412df065054540,0xdf41202df0404044,0x40dc1dfec1df1f12,0x560a0a0a3ca1df03,0xb002df122df41046,0x533df54054cd1df9,0xbf1df5b1041433df,0xdfe22df36541533f,0xf012df0131010d51,0xb1df2b1df303f02d,0xdca40ac7f512df41,0xdb13150b59b75036,7209179573]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Xl,KH,Jc,Jb,Ja,Jd,Jf],[Xl,Jc,Jb,Ja,Jd,Jf],[JM,Jw,Jb,Ja,Jd,Jf],[JM,Xx,Jc,Jb,Ja,Jd,Jf],[JM,Jz,Jc,Jb,Ja,Jd,Jf,Jh],[JM,Jg,Jc,Jb,Ja,Jd,Jf],[JM,Jg,Jb,Ja,Jd,Jf],[JM,Jn,Jc,Jb,Ja,Jd,Jf],[JM,Jc,0xbb33bb3300000000,Jb,Ja,Jd,Jf],[JM,Jc,Jb,0xf4fcf4fcf4fcf4fc,Ja,Jd,Jf],[JM,Jc,Jb,Qh,Ja,Jd,Jf],[JM,Jc,Jb,Ja,Jo,Jd,Jf],[JM,Jc,Jb,Ja,Jd,Jf,0xffffffff44cc44cc],[JM,Jc,Jb,Ja,Jd,Jf,QI],[JM,Jc,Jb,Ja,Jd,Jf,Jh],[Qb,Jg,Jc,Jb,Ja,Jd,Jf],[Qb,Jc,Jb,Ja,Jd,Jf],[0x4c4ccccc4c4ccccc,Jg,Jc,Jb,Ja,Jd,Jf],[Kf,KP,Je,Jb,Ja,Jd,Jf],[Kf,Jc,Je,Ja,Jd,Ko,Jf],[0x505050505050f0f0,KP,Jc,Je,Jb,Ja,Jd,Jf],[0x50505050f0f05050,Kc,Jc,Je,Jb,Ja,Jd,Jf],[0x50505050ffff5050,Jc,Je,Jb,Ja,Jd,Jf],[JX,JY,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JX,JY,Jc,Je,Jb,Ja,Jd,Jf],[JX,JT,Jc,Je,Jb,Ja,Jd,Jf],[JX,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[JX,Jg,Jc,Je,Ja,Jd,Jf,Jh],[JX,Jg,Je,Jb,Ja,Jl,Jf],[Vr,Jg,Jc,Je,Ja,Jd,Jf],[0x5050ffff50505050,Jc,Je,Jb,Ja,Jd,Jf],[Xo,Jg,Jc,Je,Ja,Jd,Jf],[0x5500550050005000,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jy,Jg,Je,Jb,Jm,Ja,Jd,Jf],[Jy,Jg,Je,Jb,Ja,Jd,Jf,Jp],[Jy,Jg,Je,Jb,Ja,Jd,Jf,Jh],[Jy,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jy,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jy,Jc,Je,Jb,Ja,Jo,Jd,Jh],[Jy,Jc,Je,Jb,Ja,JC,Jd,Jf],[Jy,Jc,Je,Jb,Ja,JC,Jd,Jf,Jh],[Jy,Jc,Je,Jb,Ja,Jd,Ko,Jf],[Vs,JB,Jc,Je,Jb,Ja,Jd,Jf],[Vs,Jc,Je,Jb,Ja,Jd,Jf,Jh],[QX,Jc,Je,Jb,Ja,Jd,Jh],[QZ,Jc,Je,Jb,Ja,Jd,Jf],[JH,Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf],[JH,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[JH,Jg,Jc,Je,Jb,Ja,Jd,Jf,Jh],[JH,Jg,Jc,Je,Jb,Jd,Jf,KD],[JH,Jc,Je,Jb,Jm,Ja,Jd,Jf],[JH,Jc,Je,Jb,Ja,Jd,Jf,Jp],[JH,Jc,Je,Jb,Ja,Jd,Jf,Jh],[JH,Jc,Je,Jb,Jd,Jf,KD],[Vt,Jg,Jc,Je,Jb,Jd,Jf],[0x55505550fff0fff0,Jc,Je,Jb,Ja,Jd,Jf],[KF,Jg,Jc,Je,Jb,Ja,Jd,Jf],[KF,Jc,Je,Jb,Ja,Jd,Jf],[Jw,Kw,Je,Jb,Ja,Jd,Jf],[Jw,Jz,Je,Jb,Ja,Jd,Jf,Jh],[Jw,Vx,Je,Jb,Ja,Jd,Jf],[Jw,KH,Je,Jb,Ja,Jd,Jf],[Jw,KO,Je,Jb,Ja,Jd,Jf],[Jw,Kc,Je,Jb,Ja,Jd,Jf],[Jw,JB,Je,Jb,Ja,Jd,Jf],[Jw,JB,Je,Jb,Ja,Jd,Jf,Jh],[Jw,VD,Je,Jb,Ja,Jd,Jf],[Jw,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jw,Jc,Je,Jb,Qx,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 931 [0x1510135172d2cb0f,0xb079b4c9b8c5b615,0x8106b0232df39b89,0x22b7f32dfbc0286b,0x9b2b7015b6b06b01,0xf57b3732df59b40f,0xb09b07b59b30e32d,0x54c40f5805b39b59,0x0432df59b83332df,0x53832df580532df3,0x6fb632df09b507b7,0xb4c85757042df2b0,0xf2b2d81015378152,0x1d32df06016bf32d,0x86b862b52ba32df0,0x32df9b5b2b12b307,0x133df233dfbc02b0,0x5b232df10532df5b,0x7676521543f632df,0x75fa32df078932df,0xf360f2b32dfc32df,0xdf57b3342df5c70d,0xdf39b804357b0442,0x505aba1b4ccc0542,0xb6a6ab393201b59b,0xb39383263b64b2c3,0xdab4d2ab35ab353d,0x0ab7cab05b0ab094,0xdf4ab040b040ab7c,0xfc942df5fd1df6a0,0xfc6a0df560fcf6f4,0xdf51192dfb1ffc40,0x131d42dffcb1f6a0,0xfbdabd525bda4fc5,0xbd51b1f751b2dfb1,0xbd4bd5fca15e42df,0xbdb4db42a42dfb1f,0xdfb42dffc50e1dfa,0x475b1bdb1b01cfc1,0x4aba42df41b1e1df,0x55bc42df311b4545,0x2df18d14a41b415b,0x16bed2df0303dfff,0x2dfb42df5842df15,0x1df5751bc42df194,0xf42df011badb132e,0xdf5751b3673601b5,0x2857b05ab57b73e1,0xbe23dfeb0b122bab,0xb50f2b6b2c0f2b12,0xf2b52b6b5dc2b8d2,0xf552df61b652df56,0x0df6d3f2df013f0d,0x552df146f050606b,0xf2b3c050f500d1df,0x652dfdccd2dfdd2d,0x052df552df582f01,0x352df2b1b0c4f2b0,0xb200b12dc72252df,0x070d4f71dcd23dfe,0x3dfeb200b122bab2,0x0b62b7eb72b12be2,0x23df204b743df02c,0x0f22c2b069f2b06f,0x03c0a0843df6c2b5,0xb22b22b252df8b0a,0x33df200b43c46c0a,0x202c66f2b0352df0,0xeb606c23dfeb202c,0x1268bfb2ab2c79f0,0xb2babbb128b68bfb,0xfb06cf2b12b1fb0f,0xb4b7cf2b1fb2b92b,0xdf07c02107c2bfb2,0xc1b1c1b3a52df761,0x460211b8cf15351b,0x1b60504a0df1b4db,0x3c2df40db411b1c0,0xdf592f04462df12b,0x1dfbc150c52df062,0x61b0ac01b2ba1b96,0xb1b211b611b0101b,0x462dfacf2b510b22,0x611b187f062df61b,0xcf6db020db020ab2,0x1df01d1df062df19,0x4b122b1b26501bda,0xf2ba23dfb23df120,0x55d581b62b1b10bc,0x857b0db150b4e1df,0x2b3010b01562dfdb,0xdf12b0401b1ac9b1,0x762df71fa62df862,0x0122bac9b962df13,0x5c5b3a3a2bb62df1,0x2b6b06b06b232df0,0x61019b15106b0656,0xc0a2b7b52b50f8b3,0xc2813df5cc62df07,0x8b1ebc90df5c2455,0x8c146beb8b0508b0,0x25c246c468beb414,0x0dfd62dfeb6eb05c,0xe62df416489febc9,0x0b1241063b1df46b,0xdfeb01f13dfeb121,0xaeb042d4616b1d62,0x00aeb0eb02a0aba2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[Jw,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jw,Jc,Je,Jb,Ja,KR,Jd],[Jw,Jc,Je,Jb,Ja,Jo,Jd,Jh],[Jw,Jc,Je,Jb,Ja,Jd,Ko,Jf],[Jw,Jc,Je,Jb,Ja,Jd,Jf,JJ],[Jw,Jc,Je,Jb,Ja,Jd,Jf,K3],[Jw,Jc,Je,Jb,Ja,Jd,Jf,K8],[Jw,Jc,Je,Jb,Ja,Jd,JJ],[Jw,Jc,Je,Jb,J3,Jd,Jf],[Jw,Jc,Je,Ja,Jk,Jd,Jf,Jh],[0x5555000055ff0000,Jc,Je,Jb,Ja,Jd,Jf],[KN,JB,Jc,Je,Jb,Ja,Jd,Jf],[KN,Jc,Je,Jb,Ja,Jd,Jf],[KN,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0x55550000f5f50000,Jc,Je,Jb,Ja,Jd,Jf],[0x55550000f5f5f0f0,Jc,Je,Jb,Ja,Jd,Jf],[JR,JU,Jc,Je,Jb,Ja,Jd,Jf],[JR,Jg,Jc,Je,Jb,Ja,Jf],[JR,Jc,Je,Jb,Ja,Jk,Jd,Jf],[JR,Jc,Je,Jb,Ja,Jd,Jh],[0x55555050fffff0f0,Jc,Je,Jb,Ja,Jd,Jf],[0x55555500ffffff00,Jc,Je,Jb,Ja,Jd,Jf],[Ki,Qe,Je,Jb,Ja,Jd,Jf],[Ki,Kq,Je,Jb,Ja,Jd,Jf],[Ki,Jc,Je,Jb,Ja,KX,Jd,Jf],[Ki,Jc,Je,Jb,Ja,Jd,Ql],[Ki,Jc,Je,Jb,Ja,Jd,JJ],[Ki,Jc,Je,Jb,J3,Jd,Jf],[0x5555555500005050,Jc,Je,Jb,Ja,Jd,Ql],[0x5555555500500050,Jc,Je,Jb,Ja,Jd,JJ],[J6,Jg,Je,Jb,Ja,Jd,Jf,Jh],[J6,Jc,Je,Jb,Ja,Jo,Jd,Jh],[J6,Jc,Je,Jb,Ja,JC,Jd,Jf],[0x55555555f0f0f0f0,Jc,Je,Jb,Ja,Jd,Jh],[0x555555ff00000000,Kq,Je,Jb,Ja,Jd,Jf],[0x55555f5f00000000,Qe,Jc,Je,Jb,Ja,Jd,Jf],[JF,Jg,Je,Jb,Ja,Jf],[0x5555f5f50000f0f0,Jc,Je,Jb,Ja,Jd,Jf],[JY,Qd,Jc,Je,Jb,Ja,Jd,Jf],[JY,Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf],[JY,Jg,Jc,Je,Jb,Ja,Kg,Jd,Jf],[JY,Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[JY,Jg,Je,Jb,Ja,Jl,Jf],[Js,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Js,Jc,Je,Jb,Ja,Jd,Jf],[Js,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Xv,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Xv,Jc,Je,Jb,Ja,Jd,Jf],[0x555f0000555f0000,Jc,Je,Jb,Ja,Jd,Jf],[0x55f5000055f50000,Jc,Je,Jb,Ja,Jd,Jf],[Xw,Jc,Je,Jb,Ja,Jd,Jf],[0x55f555f500f000f0,Jc,Je,Jb,Ja,Jd,Jf],[0x55ff000055550000,Jc,Je,Jb,Ja,Jd,Jf],[Q0,Jg,Jc,Je,Jb,Ja,Jf],[Q0,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0x55ff00ff55550000,Jc,Je,Jb,Ja,Jd,Jf],[Qc,Jc,Je,Jb,Ja,Jd,Jf],[Qc,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0x5f0f55005f0f5500,Jc,Je,Jb,Ja,Jd,Jf],[0x5f0f5f0f55005500,Jc,Je,Jb,Ja,Jd,Jf],[0x5f5f000055550000,Jc,Je,Jb,Ja,Jd,Jf],[Qq,Jg,Jc,Je,Jb,Ja,Jf],[Qq,Jn,Jc,Je,Jb,Ja,Jd,Jf],[0x5f5f0f0f55550000,Jc,Je,Jb,Ja,Jd,Jf],[0x5f5f555500000000,Kw,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 946 [0xdfeb1210b1241b0f,0x6bc1e62dfeb01023,0x9632636011b6146b,0x418f6123df4944b4,0xfeb62a632eb64616,0x3c63c6064ba2a13d,0x1bb121bb1211b12b,0xdf00ba2a4346b610,0x12a18b3170df0170,0x3c101e13df41219d,0x6b46b131bb1211b1,0x211b146b36b0ba2a,0x16b1eb6eb01eb0b1,0xc4508b02d06b32f6,0xeb58beb8c28beb55,0x2a1a0a5a0a45eb45,0x48b5a8beba0a2a0a,0xed48beb4edaedaeb,0x1a4beb3402eb4eba,0x62df4eb5c8c2a08c,0xdfeb1c0dfccfebaf,0xf4ed172df48b4072,0xa1012a1d8f4a4b1d,0xed5a8b08b1410b31,0x7ca72df7d8b7c57d,0x054b541a8adb6ed5,0x2dfdbdcf372df8b5,0x60b500b100b01247,0x2dfbbeda0b0372df,0x0b1490f70df240c7,0xd13df4144b1010ed,0x40ed0ed0bed2a0df,0xf572df474f0472df,0xed672df2a0dff70d,0x772df04076fc72df,0xbf872df45b1dfed4,0xb500b00b00b0102c,0x0b03b02bbfb06b0f,0x0a131a03106b06b0,0x310101bb06b2dbb1,0xa0b36b96be03dfbb,0x0101010b6b0b6b0b,0x6c96b21d03dfbb31,0xb41c4d2424545c40,0xb411c699f1c27f49,0xfd72df6b1df46b47,0x4044b943df60b9e8,0xb910b696428f60b6,0xc5b14d0203b970f0,0xd9a5b3c5ba5b70f3,0xd72df0bf4d14d0b4,0x96b10b196b1213b9,0xb00b50206b06b96b,0x42dfda0df0502500,0x282df8c1df582df7,0x082df441df782df8,0x0df382df01fa82df,0x2df682df55e1dfda,0xdfb82df58882df84,0xcf982df8da0df182,0xdf24fc82df482dfe,0x701aa1dfd82dfbc1,0xc0fcbb54fc524010,0xf7a0df41c0428b4f,0x240f82df5fc46e1d,0x11c2465040bb4304,0x62df0b4fc0b0bb13,0x4e2df00d046581f7,0xdff82df400a0df01,0x70f1c05182df0942,0x5b311c16af9b49b4,0x1df46af5b1b485b1,0x1fc52dffc4fc1c7e,0x052dfe1f292df5b2,0xf392df5b492df70f,0x5421f70f8bf4371d,0xc1cfc6af9bbd1df4,0x0f21f04fc0b52dff,0xffc7c92df4b1fa47,0xc5bfc1c5b292dfb1,0x592df5b470f421ff,0x1dfd92dffc6afd2f,0x470f41c4fc470f47,0xbcafa92df4fc4b1f,0x424201c742cd1df5,0x1c6af692df5b544b,0x4792df1cb1f571df,0x1df4fc992df892df,0x1b0ac066b1bac37b,0x0a2a6b06b01b605b,0x21510141012a146b,0x71a13171daf36101,0xb7b06b656bbb6bad,0xb0206b2b206b4156,0xb7b5676b06b06b06,0xb06b76b76b9b6b06,0xb01a2df6b2b76ba5,0x240425b0ab032df5,0x2a2df26b2d26b5b1,0xd2b4a2df23a2df6b,0x0ab631d32b208731,0x8a1b6a65616262b6,0xb38b51b51ba3541a,0xd8bfb41c0dffb5a8,0x6ab8cab0aab6fb51,0x00000532323eb2ab]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[0x5f5f55550f0f0000,Jc,Je,Jb,Ja,Jd,Jf],[0x5f5f5f5f5f5f0000,Jc,Je,Jb,Ja,Jd,Jf],[Qd,Jg,Je,Jb,Ja,Jl,Jf],[Qd,Jc,Je,Jm,Ja,Jd,Jf],[0xa0a00000aaaa0000,Jc,Je,Jb,Ja,Jd,Jf],[JU,KP,Je,Jb,Ja,Jd,Jf],[JU,Jc,Je,Jb,Ja,Kd,Jd,Jf],[JU,Jc,Je,Qw,Ja,Jd,Jf],[JU,Jc,Je,XS,Ja,Jd,Jf],[JU,Jc,Je,Jm,Ja,Jd,Jf],[JU,Jc,Je,Kl,Ja,Jd,Jf],[0xa0a0a0a0a0a0aaaa,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0a0a0aaa0aaa0,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0a0a0aaaaa0a0,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0a0a0ffffa0a0,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0aaa0a0a0aaa0,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0aaaa0000aaaa,Jc,Je,Jb,Ja,Jd,Jf],[0xa0a0aaaaa0a0a0a0,Jc,Je,Jb,Ja,Jd,Jf],[Kw,Jg,Je,Jb,Ja,Jd,Jf],[Kw,Jc,J1,Jb,Ja,Jd,Jf],[Kw,Jc,Je,J7,Jb,Jd,Jf],[Kw,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Kw,Jc,Je,Jb,Ja,Jd,Jf,0xffffffffa0a0aaaa],[Kw,Jc,Je,Jb,J3,Jd,Jf],[0xa0a0ffffa0a0a0a0,Jc,Je,Jb,Ja,Jd,Jf],[KU,Jc,Je,Jb,Jm,Ja,Jd,Jf],[KU,Jc,Je,Jb,Ja,Jd,Jf,Jp],[KU,Jc,Je,Jb,Ja,Jd,Jf,Jh],[KU,Jc,Je,Jb,Kg,Jd,Jf],[0xaa000000aaaa0000,Jc,Je,Jb,Ja,Jd,Jf],[Vw,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Vw,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jz,Jg,Je,Jb,Jm,Ja,Jd,Jf],[Jz,Jg,Je,Jb,Ja,Jd,Jf,Jp],[Jz,Jg,Je,Jb,Ja,Jd,Jf,Jh],[Jz,Jg,Je,Jb,Kg,Jd,Jf],[Jz,Jn,Jc,Je,Jb,Ja,Jd,Jh],[Jz,Jc,J1,Jb,Ja,Jd,Jf],[Jz,Jc,J2,Jb,Ja,Jd,Jf],[Jz,Jc,JE,Jb,Ja,Jd,Jf],[Jz,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jz,Jc,Je,Jb,Jm,Ja,Jd,Jf],[Jz,Jc,Je,Jb,Kl,Ja,Jd,Jf],[Jz,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jz,Jc,Je,Jb,Ja,Jo,Jd,Jh],[Jz,Jc,Je,Jb,Ja,JC,Jd,Jf],[Jz,Jc,Je,Jb,Ja,JC,Jd,Jf,Jh],[Jz,Jc,Je,Jb,Ja,Jd,Ko,Jf],[Jz,Jc,Je,Jb,Ja,Jd,Jf,Jp],[Jz,Jc,Je,Qh,Ja,Jd,Jf,Jh],[Vx,Jg,Je,Jb,Ja,Jd,Jf],[0xaa00aa00af00af00,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0xaa00aa00ffffaa00,Jc,Je,Jb,Ja,Jd,Jf],[Q1,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0xaa0a0000aa0a0000,Jc,Je,Jb,Ja,Jd,Jf],[KH,Jg,Je,Jb,Ja,Jd,Jf],[KH,Jc,Je,Jb,Ja,Jo,Jd,Jf],[KH,Jc,Je,Jb,Ja,Jd,Jf,Ky],[0xaaa00000aaa00000,Jc,Je,Jb,Ja,Jd,Jf],[0xaaa0a0a0aaa0a0a0,Jc,Je,Jb,Ja,Jd,Jf],[XA,Jc,Je,Jb,Ja,Jd,Jf],[XA,Jc,Je,Ja,Ks,Jd,Jf],[KO,Jg,Je,Jb,Ja,Jd,Jf],[KO,Jc,Je,Jb,Ja,Jo,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 705 [0xb313531d0b31db0f,0x2df19b140f535b3a,0xf53415150003df8a,0x41b52a27a2df6a2d,0xb9b57541b1c9a2df,0xb6ab35938abaab6a,0x2ab5698b61b43df8,0x21a1b3b531d326ab,0x50fb3b5320b1b3b5,0xb235ab327d8b3b50,0xbab653ab22b7bab2,0x0b2320eb0ab21ab8,0x37d3235b303235b3,0x30b2323a2583835b,0xb20b30b23230b20b,0xb0ba5c43df8b3230,0x23234d0b30b8c238,0x37d30b130b20b30b,0xb1b2342df5212b7d,0x2df0264014150b22,0x1df415bb46ab0244,0xb1b2542df025b02d,0x2b05a2df5b020122,0x280a2df1b57541b0,0xb6b1b9b5ac01b505,0xbab2142df0241b5d,0xb02b12b2a2df5b22,0xb72bab2242df020f,0xf2b1b2bfb02b15b6,0x56b2b1b52b8d332d,0xdf025105b02b5b2b,0x1df5b15b6050d432,0xb03c532df025b03d,0x1b02b05b101a2df5,0x7b51b52bba2df5b0,0xb632df0fb1fb81b5,0xb05b016b06b90fb0,0x062b9b353df0fb05,0x26b206dc9b910507,0x22d5b202dc7032df,0xb2732df52070715b,0x5b8b22b52b522b31,0x50abfb2832df021b,0x2022bab2932df020,0xc0702b12b2a2df5b,0x0102b2c0ba32df02,0x2b62c02b063a2df2,0x0a06b8bb32df2b2c,0x2df22b22bba2df8b,0x4a2df22b46c0abc3,0x2d32df0202c2b05b,0xf0206066b200b02c,0x252056b5b202e32d,0x2b2022b7f32df020,0xb1b585051b02015b,0xb132df02db1b5db6,0x06b15b6b2022babb,0x22b702606b86b06b,0x6b0fcf6b06b26b01,0x0525151b59b5cc2b,0x75811b54c51b41b5,0xbb8c5b8b1b5151b5,0xb368b658b18b6bb6,0x5b255b2b326322c8,0x2363721215b58c21,0x85410122b859b171,0x7b7d2b852b10b22b,0x82b7d2b622b27d15,0x6b8b62b5b11b582b,0x0006322b60b8b02b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[0xaaa0aaa0fff0fff0,Jc,Je,Jb,Ja,Jd,Jf],[0xaaa0fff0aaa0fff0,Jc,Je,Jb,Ja,Jd,Jf],[JT,Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[JT,Jg,Jc,Je,Jb,Ja,Jd,Jh],[JT,Jg,Je,Jb,Ja,Jl,Jf],[JT,Jc,Je,Jb,Ja,Jd,Jp],[XB,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaa00000a0a0000,Jc,Je,Jb,Ja,Jd,Jf],[K5,Jc,Je,Jb,Ja,Jd,Jf],[K5,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0xaaaa0000aa000000,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Q5,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Q6,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Jn,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jg,Jn,Jc,Je,Jb,Ja,Jd,Jh],[Jg,Kc,Je,Jb,Ja,Jd,Jf],[Jg,JB,Je,Jb,Ja,Jd,Jf],[Jg,JB,Je,Jb,Ja,Jd,Jf,Jh],[Jg,VD,Je,Jb,Ja,Jd,Jf],[Jg,Jc,XD,Je,Jb,Ja,Jf],[Jg,Jc,JK,Je,Jb,Ja,Jd,Jf],[Jg,Jc,KW,Je,Jb,Ja,Jd,Jf],[Jg,Jc,Qt,Je,Jb,Ja,Jd],[Jg,Jc,Qf,Je,Jb,Ja,Jd,Jf],[Jg,Jc,J1,Jb,Ja,Jd,Jf],[Jg,Jc,J2,Jb,Ja,Jd,Jf],[Jg,Jc,XL,Jb,Ja,Jd,Jf],[Jg,Jc,0xcc44cccccc44cccc,Jb,Ja,Jd,Jf],[Jg,Jc,Kk,Jb,Ja,Jd,Jf],[Jg,Jc,XO,Jb,Ja,Jd,Jf],[Jg,Jc,JE,Jb,Ja,Jd,Jf],[Jg,Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jg,Jc,Je,JA,Jb,Ja,Jd,Jf,Jp],[Jg,Jc,Je,J7,Jb,Jd,Jf],[Jg,Jc,Je,Qv,Jb,Ja,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Kr,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Qw,Ja,Jd,Jf],[Jg,Jc,Je,Jb,VI,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Qx,Ja,Jd,Jf],[Jg,Jc,Je,Jb,J8,Jd,Jf],[Jg,Jc,Je,Jb,VJ,Jd,Jf],[Jg,Jc,Je,Jb,0xf5f0fff0f5f0fff0,Ja,Jd,Jf],[Jg,Jc,Je,Jb,KC,Ja,Jf],[Jg,Jc,Je,Jb,Qg,Ja,Jd,Jf],[Jg,Jc,Je,Jb,0xfa00f000fa00f000,Jm,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Vd,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Ve,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Qh,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Qz,Jm,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Qi,Ja,Jd,Jf],[Jg,Jc,Je,Jb,KJ,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Jm,JD,Ja,Jf],[Jg,Jc,Je,Jb,Jm,JS,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Kl,Ja,Jd,Jf],[Jg,Jc,Je,Jb,JD,Ja,Jf,Jp],[Jg,Jc,Je,Jb,JD,Ja,Jf,Jh],[Jg,Jc,Je,Jb,JD,Kg,Jf],[Jg,Jc,Je,Jb,VN,Ja,Jf],[Jg,Jc,Je,Jb,JS,Ja,Jd,Jh],[Jg,Jc,Je,Jb,0xff00ff00aa000000,Ja,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Jt,Ja,Jd,Jf,Jh],[Jg,Jc,Je,Jb,Jt,Jd,Jf],[Jg,Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jg,Jc,Je,Jb,Ja,KX,Jf],[Jg,Jc,Je,Jb,Ja,KR,Jd],[Jg,Jc,Je,Jb,Ja,Vg,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Kg,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Ja,QH,Jf],[Jg,Jc,Je,Jb,Ja,Qj,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 1346 [0x26b2b7b010b01b0f,0x3131c16b38f22b2d,0x0b4bd0b0bb372df1,0x2df4650b2df862df,0xdf141b83f5b240ca,0xdf45d5b472df4562,0xbb0a42dfbd40b8e1,0x2df460292df40b40,0x40f546a9fca2dfda,0xf1603df7e2df09b0,0x82df08503df0f42d,0x92dfa5da2df0505e,0x9f0b2df8b5e92dff,0x4d1df40bfa2df40b,0x259b575ea1df400b,0x2dfbb857bbb7b535,0x0b1851b59b0b752b,0x25154b59b57541b5,0xb1c4bdabd5052a05,0x42f22df425babd48,0xdff6f5b144b40207,0x1c0c0dfe4f1c53b2,0xbd5b2df48b44b2df,0x1b3b09b0758b1df4,0x1b9f1df4cc2b06b0,0xb6b2df411b41b5b1,0x03dfaf1df4bb8b11,0xb2684831c5b7bfcc,0xdf2b311c0212120b,0x24db17b2df565372,0xfb5b0bbf1df5b95b,0x5b1592df5b95b120,0x5b5c5b5c5b472df4,0xc5b686f7b2df5b9b,0xc525859b2df080a7,0x5f48c25f58505245,0xf49bfbb2df8b1c42,0xc5b041c524242425,0xdf1c5ab2df49b5b3,0xdfb4f41ceb0dfb71,0xf425fdb2df48bcb2,0x251bdbfeb2df9b1d,0xb2dfa6b2d6b80805,0xf9e1dfac2b6bcb6f,0x23dfea2df11bcf1d,0xf31dc1b092df13f4,0xcc04011bac6bad2d,0xae1dfac50f11c2df,0xdf060db6b1bdf1df,0x341b6461bac6bbd2,0x1bef1dfbe1dfccdb,0xdb6bed2df011bcc6,0xfce1dfaa0df01bcc,0xdb6ab0ab1cabff1d,0xf6fd2df060dbab3d,0x108b311c1aa0dfe3,0x27fa40f3d6463ddb,0x09b0ba246311c19b,0xf504c6404c19b09b,0x50b5251311c19b40,0x9bcc04c65b359bdc,0x359b50b5246311c1,0xbb52a1b9bac04c64,0xdf61b9bac01b59b5,0x9b4c1b4c691f25c2,0x15259b7506c2df1b,0x04c64359b5652463,0x46311c19b99d2df4,0xc6439b09b09b6242,0x020742cd1df42404,0xdf41c3b2df4240b4,0x2df5b0e2df010692,0x104c71df1c549bab,0x2dfab1df438c2df4,0xdf4020ab20214c9c,0x8102dfa7a50f68d1,0x7ba7b07b0a2a31c1,0xb202202dfab04081,0x41c1e2dffcfa2dfa,0xab11c51c302df525,0x52df50b2ae52df25,0x04e71df1c2e2dfa1,0x51c625abfa040a03,0x11c12b604656ab36,0xa2b1b8410162011c,0x1050eb0ab10a1c02,0x7b11c502df5750a0,0x81c5b2b57b50b525,0xb11c602df5cb0df5,0x2b81c42b57b05257,0x9b107b2b6261b1c1,0xec1564081511c151,0xc42702df425b1ec5,0xdb62f6f41cd42dff,0xe2df0609b5b35b24,0x4f71df1c4549b5b4,0x12465b85b15b1b48,0x28b11b1c1b52b1b2,0x6b8028b802dfcc8b,0x6261b1c12b648bcc,0xc2d2b042b1c42b51,0x1c02d81b562011b1,0x59a2df902df2642b,0x1c455e2df0b2bd12,0x02dfde1dfcc2b1c4,0x6e2df010ccdb11ba,0xdf5251db11b4cc6b,0x11c5e42df1c52b02,0x7e2dfa505db620bd,0xba030dba081df1c0,0x8f100f1a1babca6d,0xc12121bc0401414f,0xdf1c05d2dfc9f1b1,0x5ab4c02df21b09a1,0x1b4db1c1b9e2df0b,0xc5fb52d02df52564,0x1c51c5db12031c31,0x08b30281df1c55c5,0xf66d6a246d4015c4,0x45c40a65d1df4109,0x93f1bb2df415c142,0xa1a81b14c1df46bc,0x81b41ba1ba7b1b7b,0xa9b061badb1b6b7a,0x2df12bdb1bacdb1b,0x2df24b2df124125d,0x401b2bcb2df10179,0x202022bbc2df1b13,0x2431a1df7d2df020,0x892df28b20202120,0x196f1c1b1c2b18b0,0x1dfd80df88b1b413,0x407b1b1c1f02dfee,0x08d80df7b07b0242,0x742012df425b81c4,0x1c5b2df4240b4020,0x5bfe2df010992df4,0x0df8c2df47bdb2df,0x2df41b10496f1cd8,0x11ba7a1bacc2b8dc,0xdacc9ba4d48ba9b3,0x2dffe1dfac2b41bf,0x2df061bac1db1b11,0x8b28bdb1bdbac61f,0x180db7bab2212df1,0x8b11c1d71df88b04,0x50504312df2db1db,0x0f48b643845f2df0,0x1b1c12b19b1a1ba5,0x000401b1c1016201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[Jg,Jc,Je,Jb,Ja,Ks,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jk,Jo,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Ja,Jo,Jd,Jh],[Jg,Jc,Je,Jb,Ja,Kd,Jf],[Jg,Jc,Je,Jb,Ja,JC,Jf],[Jg,Jc,Je,Jb,Ja,JC,Jf,Jh],[Jg,Jc,Je,Jb,Ja,VS,Jf],[Jg,Jc,Je,Jb,Ja,Jd,Ko,Jf],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Vk],[Jg,Jc,Je,Jb,Ja,Jd,Jf,JJ],[Jg,Jc,Je,Jb,Ja,Jd,Jf,K1],[Jg,Jc,Je,Jb,Ja,Jd,Jf,K2],[Jg,Jc,Je,Jb,Ja,Jd,Jf,K3],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Ka],[Jg,Jc,Je,Jb,Ja,Jd,Jf,0xffffffff5500ff00],[Jg,Jc,Je,Jb,Ja,Jd,Jf,VW],[Jg,Jc,Je,Jb,Ja,Jd,Jf,K7],[Jg,Jc,Je,Jb,Ja,Jd,Jf,0xffffffffaa000000],[Jg,Jc,Je,Jb,Ja,Jd,Jf,QI],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Vl],[Jg,Jc,Je,Jb,Ja,Jd,Jf,K8],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Kt],[Jg,Jc,Je,Jb,Ja,Jd,Jf,QJ],[Jg,Jc,Je,Jb,Ja,Jd,JJ],[Jg,Jc,Je,Jb,Ja,Jd,Ka],[Jg,Jc,Je,Jb,VO,Jd,Jf],[Jg,Jc,Je,Jb,J9,Jd,Jf],[Jg,Jc,Je,Jb,J3,Jd,Jf],[Jg,Jc,Je,Jb,VP,Jd,Jf],[Jg,Jc,Je,Ve,Ja,Jd,Jf],[Jg,Jc,Je,KJ,Ja,Jd,Jf],[Jg,Jc,Je,Jm,Ja,Jk,Jd,Jf],[Jg,Jc,Je,Jm,Ja,Jd,Jf,Jh],[Jg,Jc,Je,Ja,Ks,Jd,Jf],[Jg,Jc,Je,Ja,Jk,Jd,Jf,Jh],[Jg,Je,KQ,Jb,Ja,Jl,Jf],[Jg,Je,Jb,Jm,Ja,Jl,Jf],[Jg,Je,Jb,JN,Ja,Jf],[Jg,Je,Jb,Ja,X7,Jd,Jf],[Jg,Je,Jb,Ja,Kg,Jl,Jf],[Jg,Je,Jb,Ja,Jk,Jl,Jf],[Jg,Je,Jb,Ja,Jl,Jf,Jp],[Jg,Je,Jb,Ja,Jl,Jf,Jh],[Jg,Je,Jb,Ja,Jl,Jf,KD],[Q2,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Q3,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Q4,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Q5,Jc,Je,Jb,Ja,Jd,Jf],[Q6,Jc,Je,Jb,Ja,Jd,Jf],[Q7,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Vy,Jc,Je,Jb,Ja,Jd,Jf,Jh],[0xaaaaa0a0a0a0a0a0,Jc,Je,Jb,Ja,Jd,Jf],[Qe,Jn,Je,Jb,Ja,Jd,Jf],[Qe,Jc,Je,Jb,Ja,Jd,Jf,0xffffffffaaaaa0a0],[0xaaaaa0a0fffff0f0,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaa0000000000,Kq,Je,Jb,Ja,Jd,Jf],[Kq,Jn,Je,Jb,Ja,Jd,Jf],[Kq,Je,Jb,Ja,Jd,Jf,0xffffffffaaaaaa00],[Kq,Je,Jb,Ja,Jd,Jf,Kx]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 1278 [0x51db11c11c12bb0f,0x1df2bc80df9b107b,0xb22b2021b818db88,0x1c4038f12b020202,0x412df204138d2df1,0x500b2dfa62df24ab,0x11c45c2df7f2df6d,0x512df49450f410d4,0x49425bdb0202c40b,0x43c83f45b40a92df,0xc4610f2ff4f8d2df,0x2a3c0d2df68657a9,0xdf8bf2f1c5ba2a9a,0xa5ba9ba1252dfba2,0xf48b1a1c4f2faf2f,0x5b1ca245c425baf2,0xfeb2df5b5c4352df,0xfd9f1ca9c2dfd72d,0x48b4bc2df11cd90d,0x48bb1df4f2fdc2df,0xdfa2a2b69b61b6a8,0x1c11ca0202ca2612,0x1ca11c563c060db1,0xc50f3ca31c63ce9f,0x162df641b712df4a,0xb5cf2df050250245,0x041b2812df425ba1,0x4bb42424bb4262df,0xdf2df010bb425245,0x1b35f3cc2df41b5b,0xf24ab42912df4254,0xf50b5250b24af52d,0xc401c5ef2df4452d,0x2416b4340131df41,0x32432b4141041a41,0x2df425b35b364354,0xdf42421b2df41ba1,0x11bf6f42521c0192,0x9b49b5b05bff2df3,0xab21025b84641bcc,0x4047b01025230240,0x24a1b2b12df42586,0x1dc0c0df5250c0df,0x2df425a1b5003df3,0x504525624511b2c1,0xab2102541b455b5c,0xb06b046052545624,0x61b0cc86b0566b66,0xcc0407b02524028b,0x2df425b860d80df0,0xc064a2a024a1b2e1,0xf12df425ba41b5b3,0x5b240b4062df241c,0xb103df6c552dff6f,0x1df1c549b49b5b55,0xa41b43484006f478,0xb36a37b036325b84,0xf1b022df0f1dfac2,0xdfd52dff43df6d2d,0xacbb42424bb41362,0x1bac5b1203df311b,0xf1f1dfcc2b4cc2df,0x2421b2df411b222d,0x03df311bccc92df4,0xcce72df8b2df5b13,0x1dffc2df41b7c2df,0x2a1b3b322df57524,0x1b5403df351ba0b5,0x2511b3b422df5754,0x0f5b8b1b5a0f50b5,0xa2a1b3b522dfaac5,0x1ba4d48bafd1ba0b,0xadb6b1b622df5754,0x0df01b5503df051b,0x5257b1b2822df59b,0xdf55d581c42b57b0,0x5db652e42df52922,0xa1df1c05603df050,0xdffa0df2b06adba8,0x11b5141ba22df2f1,0xf311b51b5dc0b20b,0x1c851b1c11b1703d,0x22df425b1ba1baaf,0x4240b4462df241bb,0x03df6c652df5b1c5,0x6f4db541c1b455b8,0x4acb1df41b5d2df1,0xd22df3f1dfc80df8,0xb2b8c80dfdb11c18,0x7b4c2dfc80df7b07,0xdff3f2bdb81881df,0x2df962dfe22df4f1,0xc0a2f20bca2df1b6,0xf01dcd92df392df1,0xf1c53f7b2df1903d,0x1b01c1b1c6c2dff3,0xf06bd7f8d2df1cdb,0x0df10482df156e2d,0x155f1dfa80df01ca,0xe2df5682df8d1315,0x3df15a80dff82df9,0x03dfeb18da81df70,0xe2df8d131eb67f18,0x097fbaf103dfeb05,0x0df8d31318e2df8d,0x1df8e2df36f1dfba,0xdf0ce2df4f2df89c,0x41df8ba0df03fae2,0x2df1de2df8ba0df5,0x59b350fba1df80be,0x858350fcb303f2df,0x2df305f2df5882df,0x0df6b084f2df38ce,0x0982df13703df1af,0x140f19b1f1f7f2df,0x86f2dfde2df903df,0xf47f1df880df3130,0xd05f2dfb42df9e2d,0x0880df0505b82df0,0xf0400d981df7f2df,0xd1df1103df411e2d,0x340ae2df0d6d1df7,0xf870df50d3fa1df0,0x2df1803dfeb18f1d,0xa2df4c82df3c03c4,0x2df45103df4502fd,0xdf9b0e2df870df49,0xf010a6f903df1870,0x8fe2df01313cbe2d,0xf3cdb1dfeb1df303,0x2df036b9f2dfaf2d,0x25b8bf2df02d03d8,0x44b4020746ed1df4,0xf5b55b06af41c542,0x4c81df1c544cf72d,0x32bfb1df434842b0,0x630b6536362b0b2b,0x4020740dd1df425b,0x49bf6f5b1c54244b,0x47b411c6d81df1ca,0xb1bebf4a0c1df46b,0xbcc5b13410b1bcc2,0xbbb8fc2bb1bb80b1,0x0a19b100b1bb8bb7,0x155b214b11b6010b,0xb513c1b6bc155b12,0xb3b5257da5056264,0x0d200b03b05857d8,0x20d20b0d05eb20b5,0x04c07500b00b000f,0x0fbbb5085013dffb,0x06bbbfb085fb05fb,0x00020d6b06b50d6b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[0xaaaaaa00ffffff00,Jc,Je,Jb,Ja,Jd,Jf],[Jn,JB,Jc,Je,Jb,Ja,Jd,Jh],[Jn,Jc,J1,Jb,Ja,Jd,Jf],[Jn,Jc,J2,Jb,Ja,Jd,Jf],[Jn,Jc,Kk,Jb,Ja,Jd,Jf],[Jn,Jc,JE,Jb,Ja,Jd,Jh],[Jn,Jc,Je,J7,Jb,Jd,Jf],[Jn,Jc,Je,Jb,J8,Jd,Jf],[Jn,Jc,Je,Jb,KC,Ja,Jd,Jf],[Jn,Jc,Je,Jb,JD,Ja,Jd,Jh],[Jn,Jc,Je,Jb,Jt,Ja,Jd,Jh],[Jn,Jc,Je,Jb,Jt,Jd,Jh],[Jn,Jc,Je,Jb,Ja,KX,Jd,Jf],[Jn,Jc,Je,Jb,Ja,QH,Jd,Jf],[Jn,Jc,Je,Jb,Ja,JC,Jd,Jh],[Jn,Jc,Je,Jb,Ja,Jd,VU],[Jn,Jc,Je,Jb,Ja,Jd,Ql],[Jn,Jc,Je,Jb,Ja,Jd,JJ],[Jn,Jc,Je,Jb,Ja,Jd,K2],[Jn,Jc,Je,Jb,Ja,Jd,K7],[Jn,Jc,Je,Jb,Ja,Jd,QI],[Jn,Jc,Je,Jb,Ja,Jd,Jp],[Jn,Jc,Je,Jb,Ja,Jd,Vl],[Jn,Jc,Je,Jb,Ja,Jd,K8],[Jn,Jc,Je,Jb,J9,Jd,Jf],[Jn,Jc,Je,Jb,J3,Jd,Jf],[Jn,Jc,Je,Ja,Jk,Jd,Jh],[0xaaaaaaaa000000aa,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaaaa00000a0a,Jc,Je,Jb,Ja,Jd,Jf],[VC,Jc,Je,Jb,Ja,Jd,Jf],[VC,Jc,Je,Jb,Ja,Jd,Ql],[0xaaaaaaaa0000aa00,Jc,Je,Jb,Ja,Jd,Jf],[Kc,Jc,Je,JV,Jb,Ja,Jd,Jf],[Kc,Jc,Je,Jb,0xfafafafaf0f0fafa,Ja,Jd,Jf],[Kc,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Kc,Jc,Je,Jb,Ja,Jd,Jh],[0xaaaaaaaa000a000a,Jc,Je,Jb,Ja,Jd,Jf],[XC,Jc,Je,Jb,Ja,Jd,Jf],[XC,Jc,Je,Jb,Ja,Jd,JJ],[0xaaaaaaaa00aa0000,Jc,Je,Jb,Ja,Jd,Jf],[Q8,Jc,Je,Jb,Ja,Jd,Jh],[0xaaaaaaaa0a0a0000,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaaaaa000a000,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaaaaa0a00000,Jc,Je,Jb,Ja,Jd,Jf],[JB,Jc,JE,Jb,Ja,Jd,Jf],[JB,Jc,Je,Jb,JD,Ja,Jd,Jf],[JB,Jc,Je,Jb,JD,Ja,Jd,Jf,Jh],[JB,Jc,Je,Jb,JS,Ja,Jd,Jh],[JB,Jc,Je,Jb,Jt,Ja,Jd,Jf],[JB,Jc,Je,Jb,Jt,Jd,Jf],[JB,Jc,Je,Jb,Ja,Jo,Jd,Jh],[JB,Jc,Je,Jb,Ja,JC,Jd,Jf],[JB,Jc,Je,Jb,Ja,Jd,0xffffaaaaffffa0a0,Jf],[0xaaaaaaaaa0a0aaaa,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaaaaaa000000,Jc,Je,Jb,Ja,Jd,Jf],[KP,Jc,Je,Jb,0xfafafafafafaf0f0,Ja,Jd,Jf],[KP,Jc,Je,Jb,Ja,0xffaaffaaffaaff00,Jd,Jf],[KP,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jc,0xaaaafafa0000f0f0,Je,Jb,Ja,Jd,Jf],[Jc,Q9,Je,Jb,Ja,Jd,Jf],[Jc,KV,Je,Jb,Ja,Jd,Jf],[Jc,KV,Je,Jb,Ja,Jd,Jf,Jh],[Jc,0xaaaaffffaa00ff00,Je,Jb,Ja,Jd,Jf],[Jc,JK,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 810 [0xdf7d120106b70b0f,0x5b5ceb05bfb21572,0x60b600b9b0bfb9eb,0xb60fb3b60b60703b,0xdf47f10b2213df0f,0xdf0b99b9105b1672,0x00b50b600b690e81,0xba5d43df10b500b6,0xcf091410100b1218,0xb05c1df90fb0bbc0,0x0bbb0bbc0121fb9f,0xf10b2fb902f81df0,0x97b9105b1772df31,0x30fb29fb0f81df0b,0x30108bfb0bb8b0a0,0xb140b2b20128b010,0xb15b15b0b872df40,0x2092020f9f0b94d5,0xc10fb200b07c0250,0x2dfad3bbfb9fb698,0x10b9fb9b9105b197,0x09fb5c9a72df5fb2,0x98b0ab5ab595a56b,0x9dfb9fb7b0fb900b,0x35fb3b59fb698b1a,0xb20bfb0b5b72df0b,0xb0b6b8b6ba0b30bf,0x7b2df1c72dfbb20f,0x0bbb0b213dfbbeb0,0x900b00b9fb950fb2,0xfb9fb6b90170fb20,0x010ab219fb6b9010,0x8b0ab5e33df8ba69,0x24d2050ab0ab09a0,0x13df252062501030,0x04b01010ab2ab906,0x2df5b020ab25b94b,0xab9c62dff70df09b,0x2ba19020b6f613df,0xbfba505fb91250b1,0xdfbb3bbfb9fbbb5b,0xb9fbbb15b15b1272,0xb2df10fb986bfb8f,0x52b20b92b9fb1fb2,0x0fb930b98b0b9150,0xb9fb959a505fb201,0x5b0eb3b2df5b1213,0xdf5b13b9f62dfeb0,0x13b9d62df15b1ab2,0x18b1353eb129fb12,0x8b6219f156bb2df4,0x21ab2fb129f24130,0x2df1fb0bfb16c1df,0x1cb2df21072df04b,0x1fb0bfb216fb26b2,0xca3f17d28b218b12,0xb2df8b1213b98b28,0xb3b9172dfeb05b05,0xb9e62dfdb2df8b25,0x5b0b0200b98ba3f3,0x9448f0b5b0b64043,0xb3b98c0b91c6f0b6,0xeb3ceba1053ceb58,0xb2df8b58b5c8b29a,0xa8b58beb598b3b9e,0xb5eb5c8b98b5eb30,0xa50505353b9128be,0x1032198b3b9a53b9,0x8d22b8d2528d2350,0x2b22b286d2852852,0xfb232524c22b22b2,0x0fb6b70fb018c1ab,0xcb13df491df03026,0x045416b65c890df5,0x64148c146b5ca404,0x4ebeaf4123df648c,0xdff13df415c420eb,0xdf4164591dfeb890,0x1b06b1c1df46b023,0x7f113df6b31bac2b,0x23df0223df11bac5,0xf1bac0662df55f25,0x000faf3323df623d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[Jc,VF,Je,Jb,Ja,Jd,Jf],[Jc,XG,Je,Jb,Ja,Jd,Jf,Jh],[Jc,KW,Je,Jb,Ja,Jd,Jf],[Jc,Kj,Je,Jb,Ja,Jd,Jf],[Jc,Kj,Je,Jb,Ja,Jd,Jf,Jh],[Jc,0xaf0faa00af0faa00,Je,Jb,Ja,Jd,Jf],[Jc,0xaf0faf0faa00aa00,Je,Jb,Ja,Jd,Jf],[Jc,Qf,Je,Jb,Ja,Jd,Jf],[Jc,0xafafaaaa0f0f0000,Je,Jb,Ja,Jd,Jf],[Jc,XI,Je,Jb,J3,Jd,Jf],[Jc,0xafafafafafaf0000,Je,Jb,Ja,Jd,Jf],[Jc,0xc0c0c4c4c0c0c4c4,Jb,Ja,Jd,Jf],[Jc,0xc0c0ccc0c0c0ccc0,Jb,Ja,Jd,Jf],[Jc,0xc0c0ccccc0c0c0c0,Jb,Ja,Jd,Jf],[Jc,J1,J7,Jb,Ja,Jd,Jf],[Jc,J1,J7,Jb,Jd,Jf],[Jc,J1,Jb,Vb,Ja,Jd,Jf],[Jc,J1,Jb,JD,Ja,Jd,Jf],[Jc,J1,Jb,JS,Ja,Jd,Jf],[Jc,J1,Jb,Ja,Jo,Jd,Jf],[Jc,J1,Jb,Ja,Jd,Jf,K3],[Jc,J1,Jb,Ja,Jd,Jf,0xffffffffc0c0cccc],[Jc,J1,Jb,J3,Jd,Jf],[Jc,0xc0ccccccc0cccccc,Jb,Ja,Jd,Jf],[Jc,0xc4c0c4c0c4c0c4c0,Jb,Ja,Jd,Jf],[Jc,0xc4c4c4c4c0c0c0c0,Jb,Ja,Jd,Jf],[Jc,J2,Jb,J8,Ja,Jd,Jf],[Jc,J2,Jb,J8,Jd,Jf],[Jc,J2,Jb,KC,Ja,Jd,Jf],[Jc,J2,Jb,Vc,Ja,Jd,Jf],[Jc,J2,Jb,JD,Ja,Jd,Jf],[Jc,J2,Jb,JS,Ja,Jd,Jf],[Jc,J2,Jb,Ja,Jo,Jd,Jf],[Jc,J2,Jb,Ja,Jd,Jf,K2],[Jc,J2,Jb,Ja,Jd,Jf,0xffffffffc4c4c4c4],[Jc,J2,Jb,J9,Jd,Jf],[Jc,XL,Jb,Ja,Jd,Jf],[Jc,0xc4ccc4ccc4ccc4cc,Jb,Ja,Jd,Jf],[Jc,VG,Jb,Ja,Jd,Jf],[Jc,VG,Ja,Ks,Jd,Jf],[Jc,Kk,Jb,Ja,Jo,Jd,Jf],[Jc,Kk,Ja,Jd,Jf,Jh],[Jc,0xcccccccc00cccccc,Jb,Ja,Jd,Jf],[Jc,XO,Jb,Ja,Jd,Jf],[Jc,0xcccccccc44cc44cc,Jb,Ja,Jd,Jf],[Jc,JE,Jb,JD,Ja,Jd,Jf],[Jc,JE,Jb,JD,Ja,Jd,Jf,Jh],[Jc,JE,Jb,JS,Ja,Jd,Jh],[Jc,JE,Jb,Jt,Ja,Jd,Jf],[Jc,JE,Jb,Jt,Jd,Jf],[Jc,JE,Jb,Ja,Jo,Jd,Jh],[Jc,JE,Jb,Ja,JC,Jd,Jf],[Jc,JE,Jb,Ja,Jd,Jl,Jf,Jh],[Jc,0xccccccccc0c0cccc,Jb,Ja,Jd,Jf],[Jc,0xccccccccc0ccc0cc,Jb,Ja,Jd,Jf],[Jc,0xccccccccc4c4c4c4,Jb,Ja,Jd,Jf],[Jc,Je,0xf000f000faaafaaa,Jb,Ja,Jd,Jf],[Jc,Je,0xf000f000fffff000,Jb,Ja,Jd,Jf],[Jc,Je,0xf000f500f000f500,Jb,Jd,Jf],[Jc,Je,0xf000ff00f000f000,Jb,Jd,Jf],[Jc,Je,J7,Jb,Vb,Jd,Jf],[Jc,Je,J7,Jb,Jo,Jd,Jf],[Jc,Je,J7,Jb,Jd,Jf,K3],[Jc,Je,J7,Jb,Jd,Jf,0xfffffffff000ff00],[Jc,Je,JV,Jb,Ja,KS,Jf],[Jc,Je,JV,Qx,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 463 [0x1602c2dffb2fbb0f,0xfbadfbabb3bbfbad,0xa422b4b2b5cbba8f,0x50f1b0a41b02b020,0xbacdb6b1bac601b6,0xa2dffbcd2df5cdb1,0xb5cfbaeb0a923dfa,0x42eb0abdd2dfeb0f,0xdffbd23dfeb0fb40,0xf23dffbe23df2691,0x9b376b36b0033df2,0xab0db0706b320873,0xbab7abdbabdb60db,0x6b30b30b3130babd,0xb3ab736d320b32da,0x103b9b073b9b03b9,0x3b603b02360a1230,0x3b0b62b73b101710,0x9b0b3120b300b70b,0x7270b20ba3a72da2,0xb073b9b83b9b0b2a,0x03b03b60510103b9,0xdf101320b10b20b1,0x0b6dc73b1074c653,0xb251351025010b10,0x9b03b9b0b20b7230,0x4c2df14c73b9b83b,0xb0b647f2b03b0760,0x06c2df7833df02c3,0x747f03b12f213df6,0x9b73b44f833df03b,0xc918289b0239b828,0xcab2a741df491074,0xb7215d721303202d,0x8c2df100af747f10,0xf0b60b600af3b910,0x0b9311af0b940458,0x6c3b2df40203b94c,0xf09c2df414f7f6c1,0x2df41930203b9484,0xdfeb210b3016b10e,0x83b9b03b9b320b33,0x8ab0520ab7b03b9b,0x1f8027b828027b02,0xa3120b300b603b63,0x00abaabaab91027b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[Jc,Je,JV,XV,Ja,Jd,Jf],[Jc,Je,JV,Jm,Ja,Jd,Jf],[Jc,Je,JV,Ja,Jd,Ko,Jf],[Jc,Je,0xf0f00000f5f50000,Jb,Ja,Jd,Jf],[Jc,Je,0xf0f00000fafa0000,Jb,Ja,Jd,Jf],[Jc,Je,0xf0f00000fafaaaaa,Jb,Ja,Jd,Jf],[Jc,Je,0xf0f00000fff00000,Jb,Ja,Jd,Jf],[Jc,Je,0xf0f0a0a0ffffaaaa,Jb,Ja,Jd,Jf],[Jc,Je,Jb,0xf0f0fafa0000aaaa,Ja,Jd,Jf],[Jc,Je,Jb,Vb,J3,Jd,Jf],[Jc,Je,Jb,0xf0f0ffffa0a0aaaa,Ja,Jd,Jf],[Jc,Je,Jb,0xf500f500f000f000,Jd,Jf],[Jc,Je,Jb,J8,KC,Jd,Jf],[Jc,Je,Jb,J8,Vc,Jd,Jf],[Jc,Je,Jb,J8,Jo,Jd,Jf],[Jc,Je,Jb,J8,Jd,Jf,K2],[Jc,Je,Jb,J8,Jd,Jf,0xfffffffff500f500],[Jc,Je,Jb,VJ,Jd,Jf],[Jc,Je,Jb,0xf5f00000f5f00000,Ja,Jd,Jf],[Jc,Je,Jb,0xf5f5000055550000,Ja,Jd,Jf],[Jc,Je,Jb,0xf5f50000f0f00000,Ja,Jd,Jf],[Jc,Je,Jb,KC,Ja,Jd,Jf,0xfffffffff5f50000],[Jc,Je,Jb,KC,J9,Jd,Jf],[Jc,Je,Jb,0xf5f55555f0f00000,Ja,Jd,Jf],[Jc,Je,Jb,0xf5f5f0f055550000,Ja,Jd,Jf],[Jc,Je,Jb,Vc,J9,Jd,Jf],[Jc,Je,Jb,0xf5f5f5f5f5f50000,Ja,Jd,Jf],[Jc,Je,Jb,Vd,Ja,Jd,Jf],[Jc,Je,Jb,0xfaaafaaaf000f000,Ja,Jd,Jf],[Jc,Je,Jb,0xfaf00000faf00000,Ja,Jd,Jf],[Jc,Je,Jb,0xfafa0000f0f00000,Ja,Jd,Jf],[Jc,Je,Jb,Qy,Ja,Jo,Jf],[Jc,Je,Jb,Qy,Ja,Jd,Jf,0xfffffffffafa0000],[Jc,Je,Jb,0xfafa0000fafafafa,Ja,Jd,Jf],[Jc,Je,Jb,0xfafaaaaaf0f00000,Ja,Jd,Jf],[Jc,Je,Jb,Qi,Ja,Jd,Jf],[Jc,Je,Jb,Jm,JD,Ja,Jd,Jf],[Jc,Je,Jb,0xfafafafa0000fafa,Ja,Jd,Jf],[Jc,Je,Jb,Kl,JD,Ja,Jd,Jf],[Jc,Je,Jb,0xfafafafafafa0000,Ja,Jd,Jf],[Jc,Je,Jb,VM,Jt,Jd,Jf,Jh],[Jc,Je,Jb,VM,Ja,Jd,Jf,Jh],[Jc,Je,Jb,JD,Jt,Jd,Jf,Jh],[Jc,Je,Jb,JD,Ja,Jo,Jd,Jh],[Jc,Je,Jb,JD,Ja,Jd,Ko,Jf],[Jc,Je,Jb,JD,Ja,Jd,Jf,Jp],[Jc,Je,Jb,0xff000000ff000f00,Ja,Jd,Jf,Jh],[Jc,Je,Jb,0xff000000ffaaaaaa,Ja,Jd,Jf],[Jc,Je,Jb,QC,Ja,Jd,Jf,Jh],[Jc,Je,Jb,JN,Ja,Jd,Jf,Jh],[Jc,Je,Jb,JN,Jk,Jd,Jf],[Jc,Je,Jb,X0,Ja,Jd,Jf],[Jc,Je,Jb,JS,Jt,Jd,Jh],[Jc,Je,Jb,JS,Ja,JC,Jd,Jh],[Jc,Je,Jb,JS,Jd,JJ],[Jc,Je,Jb,QD,Ja,Jd,Jh],[Jc,Je,Jb,QE,Ja,Jd,Jh],[Jc,Je,Jb,Jt,Ja,Jo,Jd,Jh],[Jc,Je,Jb,Jt,Ja,JC,Jd,Jf],[Jc,Je,Jb,Jt,Jo,Jd,Jh],[Jc,Je,Jb,Jt,JC,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 515 [0x28b31b5a13ba1b0f,0xa1b21b20b1b3ba0b,0xc9d3ba2c9d3ba2c6,0x2abaab0a1ab212a2,0xab6ab21ab20ab6ab,0xd2bb30b323023230,0xb20b102803b7b231,0x0b10b100b6010b20,0xb183bcb0df7b827b,0x10ba1020b1621020,0xb31320b10b20b16c,0x7b23123212010ab0,0x22b7b10fb7b21bcc,0x3ba9d8ba5a1a3ba0,0xa0b6020b020203ba,0x266d2a20ba26d6a9,0xb9d8babfb68d60b6,0x1b2cc0ab0b9dfb0f,0x1b21cf1cc121b210,0x15d1027c12a211b4,0x26d20320fb2051df,0xb0b2b751df07128d,0x7102c07c1df422ba,0x372bab4b2b851df0,0x0b2b151df09102c0,0x4307c1df42022bab,0x2b2c42c0b32cf496,0xc0b39f35d642b390,0x202451df09603202,0xb2b841df0712a034,0x3637b3032022bab0,0x30121005f17122b1,0xbf021be2df313032,0x1210053df17126bf,0x1de2df313016b230,0xf3602bfd053df19b,0x072b272bc86bee2d,0x2df08f14b2df20b7,0x22c22c0b92c22bbc,0x7ad912bcc2df1020,0xbc92b72b272bc9ad,0x6fbb0bbb0b621272,0x322c402b0b02b0bd,0x3c033c2af2b9d28b,0x2bf0b60b98b20202,0x0b22c01d6f0b9404,0x5f8b15b2df8b3b98,0xf3b995fdc2df8b1b,0x0000926c2420202a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[Jc,Je,Jb,Jt,Jd,Jl,Jf,Jh],[Jc,Je,Jb,0xff00ff00f000ff00,Jd,Jf],[Jc,Je,Jb,0xff00ff00f500f500,Jd,Jf],[Jc,Je,Jb,Ja,X5,Jd,Jf],[Jc,Je,Jb,Ja,0xff0aff0a0a0a0a0a,Jd,Jf],[Jc,Je,Jb,Ja,KX,Jd,Jf,Kx],[Jc,Je,Jb,Ja,0xff0f0f0fff000000,Jd,Jf],[Jc,Je,Jb,Ja,Vf,Jd,Jf],[Jc,Je,Jb,Ja,0xff0fff000f0f0000,Jd,Jf],[Jc,Je,Jb,Ja,KR,Jd,Jl],[Jc,Je,Jb,Ja,0xff0fff0faa0aaa0a,Jd,Jf],[Jc,Je,Jb,Ja,0xff0fff0fff0f0000,Jd,Jf],[Jc,Je,Jb,Ja,0xffaa000000000000,Kv,Jf],[Jc,Je,Jb,Ja,Kv,Jo,Jf],[Jc,Je,Jb,Ja,Kv,Jf,0xffffffffffaa0000],[Jc,Je,Jb,Ja,Kv,Jf,Ky],[Jc,Je,Jb,Ja,0xffaa0000ffaaffaa,Jd,Jf],[Jc,Je,Jb,Ja,0xffaaaaaaff000000,Jd,Jf],[Jc,Je,Jb,Ja,Vg,Jd,Jf],[Jc,Je,Jb,Ja,0xffaaffaa0000ffaa,Jd,Jf],[Jc,Je,Jb,Ja,0xffaaffaaffaa0000,Jd,Jf],[Jc,Je,Jb,Ja,X9,Jd,Jf],[Jc,Je,Jb,Ja,0xfff00000fff0fff0,Jd,Jf],[Jc,Je,Jb,Ja,0xfff05550fff05550,Jd,Jf],[Jc,Je,Jb,Ja,Vh,Jd,Jf],[Jc,Je,Jb,Ja,0xfff0fff00000fff0,Jd,Jf],[Jc,Je,Jb,Ja,0xfff0fff055505550,Jd,Jf],[Jc,Je,Jb,Ja,0xfff0fff0aaa0aaa0,Jd,Jf],[Jc,Je,Jb,Ja,0xfff0fff0fff00000,Jd,Jf],[Jc,Je,Jb,Ja,Jk,Kd,Jd,Jf],[Jc,Je,Jb,Ja,Jk,KS,Jd,Jf],[Jc,Je,Jb,Ja,Jo,JC,Jd,Jh],[Jc,Je,Jb,Ja,Jo,Jd,JJ],[Jc,Je,Jb,Ja,Jo,Jd,K3],[Jc,Je,Jb,Ja,Jo,Jd,Qm],[Jc,Je,Jb,Ja,Jo,Jd,VV],[Jc,Je,Jb,Ja,Jo,Jd,K7],[Jc,Je,Jb,Ja,Jo,Jd,Jp],[Jc,Je,Jb,Ja,Jo,Jd,Vl],[Jc,Je,Jb,Ja,Jo,Jd,K8],[Jc,Je,Jb,Ja,Jo,Jd,QJ],[Jc,Je,Jb,Ja,0xffff0000000f0000,Jd,Jf],[Jc,Je,Jb,Ja,0xffff000000550000,Jd,Jf],[Jc,Je,Jb,Ja,0xffff000000aa0000,Jd,Jf],[Jc,Je,Jb,Ja,Yb,Jd,Jf],[Jc,Je,Jb,Ja,Yb,Jd,JJ],[Jc,Je,Jb,Ja,Vi,Jd,Jh],[Jc,Je,Jb,Ja,0xffff000005050000,Jd,Jf],[Jc,Je,Jb,Ja,0xffff00000a0a0000,Jd,Jf],[Jc,Je,Jb,Ja,VR,Jd,Jf],[Jc,Je,Jb,Ja,VR,Jd,Qm],[Jc,Je,Jb,Ja,0xffff000055000000,Jd,Jf],[Jc,Je,Jb,Ja,Kd,Jd,0xfffff0f0f5f5f0f0,Jf],[Jc,Je,Jb,Ja,Kd,Jd,Jh],[Jc,Je,Jb,Ja,0xffff0000a0a00000,Jd,Jf],[Jc,Je,Jb,Ja,0xffff0000aa000000,Jd,Jf],[Jc,Je,Jb,Ja,KS,Jd,0xfffff0f0fafaf0f0,Jf],[Jc,Je,Jb,Ja,KS,Jd,0xffffff00ffaaff00,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 468 [0xb302b1fe2df41b0f,0x8120243dfeb210b2,0x19b17103b97b83b9,0x0122ba2717132037,0x431812a60df22d6b,0x1073ab6234a4341a,0x038719b1710f2df3,0x0128372823125321,0x7101a27b0161f2df,0xa9b6768273231252,0x3237b62c153df62c,0x36d2bba2c7b62ca6,0x036873626236d262,0x26d827027cdb827b,0x310b019d2b4b1287,0xb7b6f2df310232b1,0x27b62b260150f232,0x253df2926282122b,0xab2919b120421626,0xc46c3bf42101a12a,0xbb2c484392c02c43,0x9ad92c94044bfbb1,0x9a260622c69a30b3,0xd22c98b57d2c09a6,0x0da29a5a628b6397,0xbfa2c02c69a2a0b9,0xba2b52b0369a2c95,0x2c92c7b92c60b2b0,0xbb2ca9a92c9a5a1a,0xb2392c94341bfbb1,0x0b692c92b92b2df2,0x69a120b9a3a1a196,0x9aab26322c63692c,0xb62ab6a2ab28c260,0xe7f80f0d2df44b64,0x4ab2e6f253dfab94,0x2c9480f41616480f,0x0f06b2692c9a5a1a,0xd8b2100f212a1a20,0x00027b212a7b27b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[Jc,Je,Jb,Ja,0xffff0000f0000000,Jd,Jf],[Jc,Je,Jb,Ja,JC,Jd,0xffffaaaafafaaaaa,Jf],[Jc,Je,Jb,Ja,0xffff0000f5f50000,Jd,Jf],[Jc,Je,Jb,Ja,Jd,VT,Jf],[Jc,Je,Jb,Ja,Jd,Km,Jf],[Jc,Je,Jb,Ja,Jd,Km,Jf,Jh],[Jc,Je,Jb,Ja,Jd,0xffff0a0a0a0a0a0a,Jf],[Jc,Je,Jb,Ja,Jd,0xffff0f0faaaa0a0a,Jf],[Jc,Je,Jb,Ja,Jd,0xffff505050505050,Jf],[Jc,Je,Jb,Ja,Jd,Vj,Jf],[Jc,Je,Jb,Ja,Jd,KY,Jf],[Jc,Je,Jb,Ja,Jd,KY,Jf,Jh],[Jc,Je,Jb,Ja,Jd,0xffff5555ff005500,Jf],[Jc,Je,Jb,Ja,Jd,0xffffa0a0a0a0a0a0,Jf],[Jc,Je,Jb,Ja,Jd,0xffffaa00aa00aa00,Jf],[Jc,Je,Jb,Ja,Jd,0xffffaaaa0f0f0a0a,Jf],[Jc,Je,Jb,Ja,Jd,Kn,Jf],[Jc,Je,Jb,Ja,Jd,Kn,Jf,Jh],[Jc,Je,Jb,Ja,Jd,Yf,Jf],[Jc,Je,Jb,Ja,Jd,Jl,Jf,JJ],[Jc,Je,Jb,Ja,Jd,Jl,JJ],[Jc,Je,Jb,Ja,Jd,0xfffff000f000f000,Jf],[Jc,Je,Jb,Ja,Jd,0xfffff0f055555050,Jf],[Jc,Je,Jb,Ja,Jd,0xfffff0f0aaaaa0a0,Jf],[Jc,Je,Jb,Ja,Jd,0xffffff0055555500,Jf],[Jc,Je,Jb,Ja,Jd,0xffffff00aaaaaa00,Jf],[Jc,Je,Jb,J9,Jo,Jd,Jf],[Jc,Je,Jb,J9,Jd,Yd,Jf],[Jc,Je,Jb,J9,Jd,Jf,K2],[Jc,Je,Jb,J9,Jd,Jf,Ky],[Jc,Je,Jb,J3,Jo,Jd,Jf],[Jc,Je,Jb,J3,Jd,Jf,K3],[Jc,Je,Jb,J3,Jd,Jf,Kx],[Jc,Je,Ve,Ja,Jd,Jf],[Jc,Je,JD,Ja,Qj,Jd,Jf,Jh],[Jc,Je,Jt,Ks,Jd,Jf],[Jc,Je,Ja,0xff0fff0ff000f000,Jd,Jf,Jh],[Jc,Je,Ja,X9,Ks,Jd,Jf],[Jc,Je,Ja,Jk,Jo,Jd,Jh],[Jc,Je,Ja,Jk,Jd,Jl,Jf,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 659) (nx := stop_x_7) (decHints stop_P 388 [0xb6c4da6ca02c6b0f,0x28b6c3c8b96c1658,0xa3b945a50a8b3b4d,0xd2df752df2c9a0a2,0x20bb2c65bb1bb601,0xf2d2df3c1bb7bb36,0x2c3c2c656c15f03d,0xb3d2df3c23cf33df,0x1713df2313df16c5,0x2420a1df2c933df2,0xd10b1913c2c043df,0x6867630bab2c6ab0,0xb743df02b20991df,0xb15b55b3c032b6c5,0xf45f413df5b15b55,0xc030305b03c3a90d,0xa90dfa33df5b3c33,0xb2b25b05be91df6c,0x3c2c1df5b3143df5,0x7d0b7d8b2c636363,0xc0b3186b867dab2c,0x1b90df5c9f2df3c5,0x5b13c0303013c03c,0xfebb90dfebaf2df4,0xf91dfebb90dfb33d,0xb3243dfeb12eb010,0xbf2df86b3c3c1dfe,0x1bb301df2df4106b,0xb31203df3120bb12,0x200f69c26826121b,0xb0d210d29c27620d,0x2c68b0b5610b2c27,0x30b10b120b310b32,0xfa6ba2c20b231252,0x0b32322c3b0bbb68,0xb232a20b26ba36b2,0x73cf42183b9b0df7,0xf8703b7b20202021,0x2b9d212670707631,0xbb0b608d2df78fbb,0x010b20bbb0b833df,0x02053df6b16903df,131836456979]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 1017 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[QK,Jc,Je,Jb,Ja,Jd,Jf],[251662080,Jc,Je,Jb,Ja,Jd,Jf],[QL,Jc,Je,Jb,Ja,Jd,Jf],[VX,Jc,Je,Jb,Ja,Jd,Jf],[Ju,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ju,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jx,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Kz,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jv,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Kb,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Ji,Jc,Je,Jb,Ja,Jd,Jf],[Jq,J0,Jc,Je,Jb,Ja,Jd,Jf],[Jq,JO,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Kp,Jc,Je,Jb,Ja,Jd,Jf],[Jq,JP,Jc,Je,Jb,Ja,Jd,Jf],[Jq,JI,Jc,Je,Jb,Ja,Jd],[Jq,JU,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jz,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jq,Jc,Je,JA,Jb,Ja,Jd,Jf],[Jq,Jc,Je,JV,Jb,Ja,Jd,Jf],[Jq,Jc,Je,0xf0f0f0f050505050,Jb,Ja,Jd,Jf],[Jq,Jc,Je,Jb,Qw,Ja,Jd,Jf],[Jq,Jc,Je,Jb,JD,Ja,Jd,Jf],[Jq,Jc,Je,Jb,QE,Ja,Jd,Jf],[Jq,Jc,Je,Jb,Ja,0xff00ff00ffaaffaa,Jd,Jf],[Jq,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jq,Jc,Je,Jb,Ja,Kd,Jd,Jf],[Jq,Jc,Je,Jb,Ja,Jd,0xffff0000ffffaaaa,Jf],[Jq,Jc,Je,Jb,Ja,Jd,KZ,Jf],[Jq,Jc,Je,Jb,Ja,Jd,K0,Jf],[Jq,Jc,Je,Jb,Ja,Jd,Jh],[Ku,Jx,Jc,Je,Jb,Ja,Jd,Jf],[Ku,Jw,Jc,Je,Jb,Ja,Jd,Jf],[Ku,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ku,Jc,Je,Jb,Ja,Jd,Jl,Jf],[4210752250,Jc,Je,Jb,Ja,Jd,Jf],[VY,Jc,Je,Jb,Ja,Jd,Jf],[Ke,JO,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1005 [0x314df973b5af907f,0x4df989d54df8973b,0xb95c55c55c253b79,0xf930f7b920f260f3,0x977b1b837f3b214d,0x114df971d3df3b9b,0xb94af9c54df8973b,0xa3b9a3ca01f290f3,0x83b804df977b9a3c,0xf5db011f9897b987,0x3df733df530f923d,0xf463dfa851b51bd3,0xfa25ab5251f595c3,0xf9c61f552fdb59d1,0xf4dba41f62f8b582,0xdb48bd0fac1fdb72,0xb704df979460df94,0x259360df98979793,0xa9cab9a9c57c25ab,0x954b59c9a9cae0f9,0x59c05353131df59c,0xb525ab5259b26f9c,0x1f050c09c54b5957,0x81f691f5b09c71fe,0x09c9651dfab9c69c,0xc99cab5ab6ab9cab,0x68ab9cab109c14b9,0x9c20f6169c9961df,0x03f69ca2f626ab26,0x27b72bb74b7b769c,0x7257b97b69c62636,0xdf272bb769dc1df2,0x9c25160c1df23db1,0xf02fa0f24b298af2,0x2867a2f13f21bb71,0x7b25062a232bb768,0x7ab76929c26b08b2,0xf1df2ec2753b54b2,0x59c14f9af12f2953,0x272825ab54b5924f,0x6ab9cab26020b7b7,0x320b3b29602df292,0xf0df57f2925262a2,0x9c21d0b8b2ab55f3,0xdf11f272724bb2f2,0x9b212df626e0f012,0x81ff0f62ab64b94b,0x5726262ab2ab6262,0xab71e2dfab7d954b,0x4f59cab20e2dfab3,0x274b7bab50c4b590,0xf596057b765657b7,0x4b59a1f59c6ab223,0xb59533f68b01650c,0x1b51be33df5db9c4,0x959b463dfa5cb585,0x5957b525ab52c2f5,0x2f43f8b50c50c54b,0x68bf0f6d2f4648c0,0x27b9414df2765b64,0xb7b929c2ab6027b7,0x9324dfab7ab9d624,0xab516aba49cab7ab,0x24bab9ab2ab19d8b,0xab63629693b6ab9c,0x27296924b20c29c2,0x4b29b29c2ab92626,0x7b9d44df6860f616,0x4012ab2f1f6960a2,0x6097b7269c6267f6,0x63627b92bb29c262,0x276920b69cfe0df2,0x25874df23574df27,0x945f210be1f43f7b,0x86969629c77f87f2,0x26948c42ab2699c9,0xb9c6360df6969636,0x29c929c20b96926a,0xc200f06258cba4df,0xf29c929c2bb2ab29,0x00c2653f258bda4d,0xdf9794b27b29c26b,0xfab2ab97094df654,0xab99b991fd2f5c33,0x267f4b2ab213f87f,0x3837151df373903f,0x34b3231b33c3539b,0x78a2df19b3035b31,0x1211b15c1a1819b1,0xf523df1b4161314b,0x1b9b1b123df5093d,0x2b17f1ba1b81bcc5,0x1ba7f97fbafaafcc,0xf311bccdb2424db1,0x3141bdb1bcc5b165,0xf313c4a4df171817,0x23b90c1214b36165,0x90ca84df98989797,0xb926263b93bab2ab,0x7b98783b604df977,0x4f1df6b7b0e2f989,0xf172f1df1ec13b7b,0x00027b212b27b7d7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[Ke,JP,Jc,Je,Jb,Ja,Jd,Jf],[Ke,JI,Jc,Je,Jb,Ja,Jd],[Ke,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ke,Jc,Je,Jb,VI,Ja,Jd,Jf],[Ke,Jc,Je,Jb,Ja,Jd,Jh],[4289396650,Jc,Je,Jb,Ja,Jd,Jf],[VZ,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Kb,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Ji,Jc,Je,Jb,Ja,Jd,Jf],[Jr,J0,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JO,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Kp,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JP,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JI,Jc,Je,Jb,Ja,Jd],[Jr,Kf,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jy,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jw,Jc,Je,Jb,Ja,Jd,Jf],[Jr,JU,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jz,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Kc,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jc,0xaaaaaaaaffffaaaa,Je,Jb,Ja,Jd,Jf],[Jr,Jc,Je,JA,Jb,Ja,Jd,Jf],[Jr,Jc,Je,JV,Jb,Ja,Jd,Jf],[Jr,Jc,Je,0xf0f0f0f00000f0f0,Jb,Ja,Jd,Jf],[Jr,Jc,Je,Jb,Qx,Ja,Jd,Jf],[Jr,Jc,Je,Jb,QA,Ja,Jd,Jf],[Jr,Jc,Je,Jb,JD,Ja,Jd,Jf],[Jr,Jc,Je,Jb,QD,Ja,Jd,Jf],[Jr,Jc,Je,Jb,Ja,0xff00ff00ffffff00,Jd,Jf],[Jr,Jc,Je,Jb,Ja,QG,Jd,Jf],[Jr,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jr,Jc,Je,Jb,Ja,Jd,Jh],[V0,Jc,Je,Jb,Ja,Jd,Jf],[4294963440,Jc,Je,Jb,Ja,Jd,Jf],[4294967040,Jc,Je,Jb,Ja,Jd,Jf],[Jx,Kb,Jc,Je,Jb,Ja,Jd,Jf],[Jx,Ji,Jc,Je,Jb,Ja,Jd,Jf],[Jx,KA,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 969 [0x1d23b8702df3807f,0xdaf292b12502df2b,0x2df11f1728282187,0xb112dfe2f2b4b7e0,0x23df876022f74b74,0xdf7b023df5193df6,0xf81b81bf33df8b80,0x4275f1c7f34fb80d,0x0242407b7caf8b12,0x32f42bb80df7b07b,0x1b81b814db822fdb,0x4b1b4c3df9172b91,0x97912b32f7984df9,0x584df98970c91b97,0x98970c3df99b970c,0x297912b44f7484df,0x2862506270927b07,0xf272328b07c2a2cb,0x77b1df212709fc1d,0xb28f27c2bbcb1df2,0x384f64f24b292a2c,0x4b87232fd95f274f,0x87c02bb87206b027,0xf1df2920282898a2,0xabec0b252123b295,0x2a205bf88f2bf292,0x8707092ec28bab7c,0x32828ab7cab02062,0xdfa1d24b27ab7092,0x5f27c20b27a3b402,0xba9a4bf98f58f29c,0x0f20bf4bcb282a24,0x2f27272d02df020e,0x0204b8094bf02dfe,0x02a5f94f020ab2ab,0xc9a62dfab7c020ab,0xc97caab0ab236ab7,0x9bab3ab4dab7c4b7,0x201f0107c9182df0,0x7cb5f64f07c0ab20,0xa392df7c07c9a4ba,0xba2a86a6ba1892df,0x7c07c04ba9a0a2aa,0x3f40a74f1bf0a7c8,0x8e2dfab726aa5f06,0x32cab55b7cab7ab9,0x5b4bab9abaab0ab2,0xdf07bab3ab8bab7c,0x8290f01065089e03,0xf07c25b0ab208f09,0x5a0cadb7c4ba9a73,0x1ba1b043dfa923df,0xaaba2f7fa9a8db8a,0xc5b7c5ba4ba9a0a2,0xf83f0a5bacb08b07,0xcba94fdb48f40a84,0xb909097c97ccbdb0,0xf09090ab25b0ab2a,0x902ab07c0909460d,0x87289514df070620,0xa1a024b89828ab20,0xfab9d9a4ba7cb3df,0x7fab7cacbab7d14d,0x2cbab024ba9aabae,0xb090ab209093b010,0xb070902020904b0c,0xc04b0809aab07c0a,0x7c8d6344df27c927,0x106a68d28da27cab,0x23087a87274b81a0,0x285f090a54f07c03,0x7206204b8968f0ab,0x9206b02028202698,0x27c028b7c18f2bb8,0x7c07c86e64df27c9,0x3df21232cb278fa2,0x20b474df272709eb,0x3bf21bf383f7c38f,0xb3df90b320ad5f29,0x2ab9794b554df97f,0x63f3c48fb5f73fab,0x8f4b23c95fd5fab9,0x79793b90c98923c6,0xb0a4f9cb290ccb89,0x79703b8b3df99b9c,0x9cb020ab2ab9cb89,0x3df99b9cb03b9cb2,0x787b8979cb7cb77b,0x07b838bb3237b735,0x0d1df3730c37b37b,0xb32bb1df3731b378,0xf731df3cb3517b3b,0x7b03183bbf0dbfd8,0x1df0738fdf5f371f,0xcb3509b031b0785e,207824821744]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[Jx,JO,Jc,Je,Jb,Ja,Jd,Jf],[Jx,JI,Jc,Je,Jb,Ja,Jd,Jf],[Jx,JU,Jc,Je,Jb,Ja,Jd,Jf],[Jx,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Jx,Jc,Je,KQ,Jb,Ja,Jd,Jf],[Jx,Jc,Je,Jb,JD,Ja,Jf],[Jx,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jx,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jx,Jc,Je,Jb,Ja,Jd,Jf,KD],[JQ,Jc,Je,Jb,Ja,Jd,Jf],[Kz,Ki,Jc,Je,Jb,Ja,Jd,Jf],[Kz,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Kz,Jc,Je,Jb,Ja,Jd,Jf,Kx],[Jv,Ji,Jc,Je,Jb,Jd,Jf],[Jv,JO,Jc,Je,Jb,Ja,Jd,Jf],[Jv,JI,Jc,Je,Jb,Ja,Jd,Jf],[Jv,Jg,Jc,Je,Jb,Ja,Jf],[Jv,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Jv,Jc,Je,JA,Jb,Jd,Jf],[Jv,Jc,Je,Jb,Ja,Jd,Jf,Jh],[QP,Jc,Je,Jb,Ja,Jd,Jf],[0x0000ffaa0000ffaa,Jc,Je,Jb,Ja,Jf],[Kh,Kb,Jc,Je,Jb,Ja,Jd,Jf],[Kh,Ji,Jc,Je,Jb,Ja,Jd,Jf],[Kh,JO,Jc,Je,Jb,Ja,Jd,Jf],[Kh,Kf,Jc,Je,Jb,Ja,Jd,Jf],[Kh,JU,Jc,Je,Jb,Ja,Jd,Jf],[Kh,Jc,Je,Jb,QA,Ja,Jd,Jf],[Kh,Jc,Je,Jb,Ja,QG,Jd,Jf],[Kh,Jc,Je,Jb,Ja,Jk,Jd,Jf],[J4,Jc,Je,Jb,Ja,Jd,Jf,Jh],[QR,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Kb,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Kb,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Kb,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Kb,Jc,Je,Jb,Ja,Jd,Jf,Ky],[V1,Jc,Je,Jb,Ja,Jd,Jf],[Qn,Jc,Je,Jb,Ja,Jd,Jf],[JL,Jc,Jb,JD,Ja,Jd,Jf],[JL,Jc,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1002 [0x1753b53bec7ec07f,0xb4c540f50b52516b,0xfec1ec85241df359,0x5b35ec5350cbf506,0xdf080ec35b1ec16c,0xf07020db04b08912,0x303c0509b04b312d,0xaf3730381f06036c,0xab372e2df3573837,0x350e8f9bf38357d3,0x4b080460df08030c,0xf54bba3df0fb00b5,0xb4f00c58bf080316,0xb03708624df0701b,0x7b87b80303013509,0x0a8f104ce5f89b81,0xb32274df387831b8,0xc3e1f7b0312b32b0,0x08931dfebf340f34,0x3ca70df17f3c02b3,0xc9e44df3c23c73c2,0x4df0a4df3c93c4b3,0x3c5c3c032b6c5bf9,0x5c55b5c591fb4f5b,0x3a70df4cabfa70df,0x2b3ca8f030f5febf,0x7bf3038631df02b3,0x031b3b8fc8f3c6bf,0x039b3061a4df3878,0x759b55d9b54b836f,0x86757685763b53b6,0x65654b360df69c95,0x56564b0cf69c19f5,0x9c29ff8f1cf659c6,0x09f9c6051df4b93f,0x014b07eb2df0704b,0x0701ab1014b2b2df,0x0fb50604bfb6d3df,0x039ffb0ab4bca3df,0x190d10fb00b018c1,0xd10c94df10d90d4b,0x17fdab0d2cf10d10,0xfd7fd7adfd7fda0f,0xd4cf7a2f7b59f49f,0xc13b7baf1df6b7bf,0x6ec7b764c170b12e,0x8a12df080ec720f1,0x0764b412df0764b0,0xcbd23df7b0107608,0x1d51df8a0df87b9b,0xcd0f56f61b5cf46f,0x4f149f7b8a0df7b4,0x0b64b7b7d3df086c,0x7b07b7036cf60fb0,0xb8d3f877bd4f59f0,0xc5c3c87877b31f83,0xc73c73b3c7393df3,0xa94df3c93c4b3c93,0xfd4f6c4f3c1994df,0x9f7120f269f66f03,0x787cf73c04cf74c7,0x8783b8390df7b33c,0xf4b9cf8390df7b4b,0x6787b870ccb4b8ac,0x3781d1df37636363,0x3fd72c1df4b1df31,0x8399fadccf36bb37,0xf1df1ecab38ad8bb,0x1320b50b10b3becc,0x0b5d0b2b0b21320b,0xec80b371dfbb0b4c,0x230b2b6ec636360b,0x36738272df370bec,0x376360b64becf636,0xb2c3531377d2f2df,0x8d0b6ab37d367d30,0x0b6362f34df68d9b,0xf3878368d6dcf8d6,0x1bb36cb76f36b64d,0xf3878783be83dfbb,0x34cbb2b32b0b174d,0x3c5c3c230b8bb35d,0x4df3c73c3b9d83df,0x03b94af3c4b3c7c4,0xb71df86f9e4f3c02,0xb0fcf3b40f94cb9f,0x3ca9f3b3989092b3,0x533df530f1b893c9,0xf575db963df57b1b,0xabb525f4f7b51b96,0x8cb1b41b5d9f351b,0x5db57bdb7b8cb1b5,0xbb5257b1b781df57,0x7b97b765b61b50c5,0x357bfb24b57b60fb,0x2c7b62c0fb881df6,0x872382322c60bb4b,0x23727b21252827b2,0xb3b7b77b5d9b7b26,0xb814b7b4b7b8e9f7,0xdf84b84b981df28a,0xb7b877b3b7b71ab0,0xf3ab0dfa6f7b97b4,0x4c87154f8636c81d,0xdf801af18705f7b0,0x0df870af9bf9fe91,0xf7b7991df2af4c24,0xe5f8591df491dfb6,0x7a3f87f1f691df9b,0x5f8d6f7878c6fe6f,8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[Ji,Jy,Jc,Je,Jb,Jd,Jf],[Ji,Jw,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Ki,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jc,Je,Jb,JS,Jd,Jf],[Ji,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Ji,Jc,Je,Jb,Ja,Jd,Jl,Jf],[Ji,Jc,Je,Jb,Ja,Jd,Jf,Kx],[Ji,Jc,Je,Jb,Ja,Jd,Jf,Ky],[Ji,Jc,Je,Ja,Jd,Jf,Jh],[QS,Jc,Je,Ja,Jd,Jf],[J0,Jw,Jc,Je,Jb,Ja,Jd,Jf],[J0,Ki,Jc,Je,Jb,Ja,Jd,Jf],[J0,Jg,Jc,Je,Jb,Ja,Jd,Jf],[J0,Jn,Jc,Je,Jb,Ja,Jd,Jf],[J0,Jc,Je,Jb,Ja,Jo,Jd,Jf],[J0,Jc,Je,Jb,Ja,Jd,Jf,Kx],[Xa,Jc,Je,Jb,Ja,Jd,Jf],[KA,Jw,Jc,Je,Jb,Ja,Jd,Jf],[KA,Jg,Jc,Je,Jb,Ja,Jd,Jf],[KA,Jc,Je,Jb,Ja,Jd,Jl,Jf],[JG,Jc,Je,Jb,Jd,Jf],[JG,Jc,Je,Jb,Jd,Jf,Jh],[Xc,Jc,Je,Jb,JD,Ja,Jd,Jf],[0x0a000a000a000a00,Jc,Je,Jb,Ja,Jd,Jf],[KE,Jg,Jc,Je,Jb,Ja,Jd,Jf],[KE,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jz,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jn,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jc,J2,Jb,Ja,Jd,Jf],[JO,Jc,Je,Jb,J8,Ja,Jd,Jf],[JO,Jc,Je,Jb,J8,Jd,Jf],[JO,Jc,Je,Jb,KC,Ja,Jd,Jf],[JO,Jc,Je,Jb,Vc,Ja,Jd,Jf],[JO,Jc,Je,Jb,JD,Ja,Jd,Jf],[JO,Jc,Je,Jb,JS,Ja,Jd,Jf],[JO,Jc,Je,Jb,Ja,Jo,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1041 [0xada0ffd87a0f707f,0xa1df15f71a1dfa0f,0xb7bc2df19b64f2b2,0x92df1a1cb192df17,0xf171a92df60a2dfd,0x3a0f1bb1211bba1d,0xb74f366b17a1df6b,0xdfbb01ad7cc2df17,0x3c1df14b3b2df1b2,0x15b1dfad3171a0f7,0xfe23df1bbb1bb1ad,0x1b0c1b013df5bd3d,0xfa1bcb1bac113df5,0x873dfa63df1ba53d,0xff91dfac8b53dfdb,0x4c1df1b1df1b0a1d,0xca1df16a1df5a1df,0xaa1df41f20b1dfbb,0x1a1df1ba0f1bacbb,0x2fda1df7b3b1df31,0xb49ffd2b1df1bac0,0xb84f3fa1dfea1df1,0x16bb4bfbcd3dfadf,0xda3df8a3dfbb0fb5,0xdfbb5c1dffbbb24b,0xa0ffb8a1dfad34a1,0x1dfbbfbad10da1df,0x454dfad7ad759f6b,0x7ad18ea1dfada0f1,0xbbadfdad7cc1dfad,0xc894dfad213df2c6,0xbb74dfbba30bb4b2,0xf8fbb1bb2a1df2c4,0xbc1dfbb2c60fa1df,0xd9cfbb78c1dfbb2c,0x4df18737bbb32bbf,0x4df09a4df8a4df26,0xac1df6b3b1df3146,0x4df10d121bb31fd1,0x564df17b714b1906,0x1df27eb1df212bb2,0x4b39313df36d231c,0x9b1df28664df2872,0xbb237fb1df210f21,0x1df15f9b4df74b72,0xb7a1dff5fac1df2b,0xb1dfbb13f26b1dfb,0xcfab1df79a1df3b8,0xbb6c1df7c1df7ad4,0x9c1dfbb95f28c1df,0x4b7b8ec1df7fcf3b,0xa866b87b7a87b4b7,0x86b36bbba2a876b6,0x6b06b06b7b70807b,0xb1ba89b8a7b0c1b0,0x81b2d1dfaac8a8a7,0xba7b40a86babba2a,0xfb06bb4bfb80fb81,0x0fbbb6b8b6b0fb20,0x2c89864b2c82c86a,0x7216b082c09f06b0,0xa27287b6b06b827b,0x8785d9b87be9f202,0xb4b8ab2dc204b83b,0x7b4b83d1df4b84b2,0x092df6b7b70d2df6,0xf1b66b361b6b1a08,0xb7f2df5ed3dff23d,0xb1bacc03df51b0c1,0xd1dfac8453dfa1bc,0x1bacdb6b1b5d1df4,0x6bdb1bac66d1df06,0xb6d1df0154df6870,0xdfcd1df7077d1df6,0xad9ad9d1df6bf3e1,0xdd1df737f7ad9ad7,0xdf9ad1df7bf4e1df,0x1dfbd1dffd1dfed1,0x2e1df1e1df93b70e,0xbf9f35d63937ba9f,0x2f3b104df9b87834,0x2df51b077b4b8984,0xc5b3f433df530fce,0xdfa243df85a73dfa,0x280df5dbb63df443,0xae1df1b53b9e1df5,0x1df50b52ce1dfa25,0x41ba1b5de1dfecbe,0xaf3b41b48b5cfa1c,0xb004df9b3b280df7,0x50df3bf24df83b73,0x53b280df4b3b93bf,0x280df0b25aec51d2,0x03df570b2a2eca3b,0x542f151012b57b70,0xb6bec6b173b0f1df,0xec753b5626156b20,0xc59b333df530f51b,0xcb5143df85b73dfa,0x5dbc63df5443dfa5,0x511b1753bfe1df57,0x8b8c150c51b50b52,0xb1b5b8b11b11c5b1,0x0bfb92754b2ec5b8,0xb3dfbb0bf93df55d,0xa3df0b053a3df054,0x121753b54bea3df4,0x0b50c51f1df0bec5,0xf3bff3df73b70b8b,0x3df3b4c7f3df6f3d,0xb79b9f3dfdf3df8f,0x13b2121251515179,0xb6f3df170b20b212,0x212ec21212b277b1,0x7f3df42f3b42f721,0x4dfa24df3b83b77b,0x13b7b742fb24dfd2,0x1213b42f0b251515,0x3df1f50df10b20b2,0x3ba24df434df188f,0x0b10b20b13b13bec,0xdf299f3df15d16c2,0x3b14b101b24df734,0xdf18af3df172ec21,0x1013a17b77b3be54,0x0b1212b6f142f60f,0xdf18bf3df1732617,0x0b12b27b77b3bf54,0xb5d0b2c2ec2173b1,0xfa4dfbb0bcf3df00,0x4df0b4b2c24df00b,0x0ba0b00b4b0b3bb9,0x8b0b5610b60b62c6,0x20b8bec62162160b,51206730262]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[JO,Jc,Je,Jb,Ja,Jd,Yd,Jf],[JO,Jc,Je,Jb,Ja,Jd,Jf,K2],[JO,Jc,Je,Jb,Ja,Jd,Jf,Ky],[JO,Jc,Je,Jb,J9,Jd,Jf],[0x0a0a0a0aaaaaaaaa,Jc,Je,Jb,Ja,Jd,Jf],[Qa,Jc,Je,Jb,Ja,Jd,Jf],[Qo,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0000000f000000,Jc,Je,Jb,Ja,Jd,Jf],[Kp,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Kp,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Kp,Jc,Je,Jb,Ja,Jo,Jd,Jf],[JP,Jy,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jw,Jc,Je,Jb,Ja,Jd,Jf],[JP,Ki,Jc,Je,Jb,Ja,Jd,Jf],[JP,Kw,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jz,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jn,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jc,XI,Je,Jb,Ja,Jd,Jf],[JP,Jc,J1,Jb,Ja,Jd,Jf],[JP,Jc,Je,J7,Jb,Ja,Jd,Jf],[JP,Jc,Je,J7,Jb,Jd,Jf],[JP,Jc,Je,Jb,Vb,Ja,Jd,Jf],[JP,Jc,Je,Jb,JD,Ja,Jd,Jf],[JP,Jc,Je,Jb,JS,Ja,Jd,Jf],[JP,Jc,Je,Jb,Ja,Jo,Jd,Jf],[JP,Jc,Je,Jb,Ja,Jd,Jf,K3],[JP,Jc,Je,Jb,Ja,Jd,Jf,Kx],[JP,Jc,Je,Jb,J3,Jd,Jf],[0x0f0f0000ffff0000,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0f0a0a0f0f0a0a,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jy,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jw,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jz,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jc,Je,Jb,JD,Ja,Jd,Jf],[JI,Jc,Je,Jb,Ja,Jd,Jl,Jf],[0x0f0f0f0f0a0a0a0a,Jc,Je,Jb,Ja,Jd,Jf],[0x0f0f0f0f0f0f0000,Jc,Je,Jb,Ja,Jd,Jf],[KM,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1089 [0xb4df14c3b40f107f,0x13b13bf50df13b80,0x4dfdf3df29120bec,0x14b13b121d24df1b,0x4df24c292ab0b10b,0x834df2ec3b2ec82b,0x20b2ec21252ec26d,0xb42f73bff3df73b7,0x1b4df434df0b4df3,0xb25151573b1734df,0x81ee1df270b20b70,0xb151574b134df182,0xf50df1ec3b574b74,0xf1df574b195914b5,0xf76b5157f1df1ec8,0x242f7b7e7fec9f1d,0xb7b97b4b7b8df1df,0xf9b830f7b62677b1,0x7b4b898d3f3b3f3d,0xac1b0df7b1b81b87,0xf1df1b0df81b81b8,0xb2102df61b002dff,0x01b1b0df7b07b028,0x600b60bb64b7bfb8,0x2c684b82c4b2c6fb,0x2b71d3b3d2df2b80,0x028701f2b018709b,0x3ba7a1d2b1d81d0b,0xba27fae82df1d31d,0xfa7ba1a2df2dacb9,0x2a8387a3ba86e92d,0xcb1a1d31d8eba0ba,0xd2df0b1d4348eb41,0xb0b9b0b5d0b1d3ba,0x21d0b17b0b4b2dfb,0xd0ba0b30b8020b30,0xb1d3b1d0200b4d21,0xf1f2dfde2df37af3,0x30b23233b33bee2d,0x1e3df2b3b2b0b20b,0x2df2b3af2b15283b,0xdf2b790f2b0187ff,0xa2b1d20870b02302,0x2df5a0ca1b1d7a3b,0xcacb233dfa30face,0xdfab33df8ac73dfa,0x3b202dfa7a8dbd63,0x2b1c3a0ba2a8387a,0x3cb1ba1d48bacb83,0xf0b4b24348cba1c4,0x50b60b4b0b3b4e3d,0xbb0be93df60b5d0b,0xbfb2a3df00b5b3df,0xb30b8020b3020b20,0x00b1d8b0b0200ba0,0x7f3b7af33b00b00b,0x3637b5e3df39b3b2,0x9b3b320b31d3263b,0x2f3df73b7de2df3b,0xf3b7be3dfae3df3b,0x22b2323ce3df0f3d,0x4c3b230b20ba3a2b,0xe3df273124c2a232,0x3272822b232781ba,0xbd3fee2df3b7b3b2,0xdf3b787be3dfd3f3,0x3b823d3f814dfa14,0x83b23d3f0b20ba3a,0xce3df25d3630b20b,0xb34b814df724df39,0x0df31a30b30b3233,0x32ba3a87de3dfa24,0xb73ba3f374d203a8,0xbee3df25d2b12322,0x28218783b364df24,0xe2df0b6a22b73b28,0x4dfbb0bfe3dfa5df,0x927a4b2914df6a3b,0x8b0ba4bc74df0b2c,0x0b3b0ba0b93fa1da,0x3230b323820b80b7,0x14df4b4df0f3df39,0x1da31d20b34b23ba,0xb217b5b4df29b292,0xd20b2824df1d31d3,0x2df5e3df3b232a20,0x3f73b2f3df73b71f,0xa7724df4b4df3b7d,0xf232a7fd70b20ba3,0xae2df09b29b0ee1d,0x3b0c4b74ba0a74b7,0x83b73b7e3df9b3b7,0x0c4b3b93bcb614df,0x2df082cb232cb22b,0xdf07080768ab4b4d,0xf69b01076064b512,0xa6865c69b64b8d2d,0x64b612df6db67626,0xdf08a5f616eb0160,0x2df070768ab4b2e3,0xb0106011f64b07b0,0xd2df53e3df133dfd,0xfdb9a0df5db9bdbe,0x1badb8db801bdb17,0xa02df902df9a0df0,0xfc1fdb61b01b1c1b,0x1b01b1c1b9a0dfe0,0xdff0fdb6c02df060,0xb6db1bdb1c01b9a0,0x827694f22fdb1b61,0x05d608ab4b164df0,0x3c6e2f04b0107c6f,0xdf0524df680804b0,0x4f04b01020706c02,0x3b83b73b9b99b0ca,0x1210c719124df3b8,0x3b0b20b2121293b9,0xb73b4c95e2df3b9b,0x83b4c237293bcb83,0x938ab2b0b20bcb82,0x8789bdf1df8cb232,0x77b20878984b8d3f,8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[Jj,Jg,Jc,Jb,Ja,Jd,Jf],[Jj,Jc,Jb,Ja,Jd,Jf],[JM,Jz,Jc,Jb,Ja,Jd,Jf],[JM,Jc,Jb,Ja,Jd,Jf],[Kf,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Kf,Jc,Je,Jb,Ja,Jd,Jf,Ky],[JX,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jy,Jg,Je,Jb,Ja,Jd,Jf],[Jy,Jc,Je,JA,Jb,Jd,Jf],[Jy,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Jy,Jc,Je,Jb,Ja,Jd,Jf,Jh],[QX,Jc,Je,Jb,Ja,Jd,Jf],[JH,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JH,Jc,Je,Jb,Ja,Jd,Jf],[Jw,Jz,Je,Jb,Ja,Jd,Jf],[Jw,Jc,Je,JV,Jb,Ja,Jd,Jf],[Jw,Jc,Je,KQ,Jb,Ja,Jd,Jf],[Jw,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jw,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Jw,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jw,Jc,Je,Jb,Ja,Jd,Jf,KD],[JR,Jc,Je,Jb,Ja,Jd,Jf],[0x5555550055555500,Je,Jb,Ja,Jd,Jf],[Ki,Jc,Je,JV,Jb,Ja,Jd,Jf],[Ki,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Ki,Jc,Je,Jb,Ja,Jd,KZ,Jf],[Ki,Jc,Je,Jb,Ja,Jd,K0,Jf],[J6,Jc,Je,Jb,Ja,Jd,Jf,Jh],[JY,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Q0,Jc,Je,Jb,Ja,Jd,Jf],[Xx,Jz,Jc,Je,Jb,Ja,Jd,Jf],[Qq,Jc,Je,Jb,Ja,Jd,Jf],[Qd,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JU,Jg,Jc,Je,Jb,Ja,Jd,Jf],[JU,Jn,Jc,Je,Jb,Ja,Jd,Jf],[JU,Jc,Je,Jb,Ja,Jo,Jd,Jf],[JU,Jc,Je,Jb,Ja,Jd,Jf,Ky],[0xa0a0a0a0aaaaaaaa,Jc,Je,Jb,Ja,Jd,Jf],[Kw,Jc,Je,Jb,Ja,Jd,Jf],[KU,Jg,Jc,Je,Jb,Ja,Jd,Jf],[KU,Jc,Je,Jb,Ja,Jd,Jf],[Jz,Jg,Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1275 [0x9b59b30f4c30f07f,0xb59b30f9b59b59b5,0xf732dff22df54ca9,0xdf822df9e1df842d,0x2dfa32df132df922,0xbc22dfb22df96fc4,0x52dfc32df432df59,0x9be22dfd22df51f0,0xdf9b59b232df59b5,0x59b59bf32df4ca22,0x91dfb32df532df9b,0xf632dfa4caff1dff,0x32df902dfaafd32d,0xdf932dfad51df4c8,0x4ca4c4d1df34fe32,0x42df142df742df9b,0xf42df9b30f242dfb,0xffe1df032df342df,0x9b4c30f781df332d,0x2df442dfc2f042df,0x42df002df0a1dfd4,0x2df642df202df4c5,0xf942dfa02dfbaf15,0x7f252dfa42df2d1d,0xaff7fe42df5d1dfc,0xf87e52df7b09b813,0xf2b687b752df162d,0xaf87d52df9b0852d,0x7b7c52df062df4c3,0x8a52df952df0f1df,0x723fb52df652df9b,0x02df262df7302df8,0x0b08f8f52df7878b,0xa6064b2cd94df62c,0xf63b60b64bd74df6,0x4b393263ab2c762d,0x6d26d6e3df36d86d,0x1bab6ab36d662df3,0xb81bcc51b9b1bb3f,0xdb973dfe63df1ba1,0xdf822dfcc2b033df,0x2df51ae1df1b5922,0x62dfab5abe62dfd6,0x2df311b5ccc62dfb,0xf1ba1bcc6b515107,0x4c783df83a3af62d,0xf1ba22df5b0df0c8,0x2df09b8be1df572d,0x1a1df85b0df61f67,0xb842f8780772df1b,0x00b6077b87b31f83,0xf0684b8e94df082c,0xa72df01d72df2a1d,0x3c5c75c73b5c7087,0xc95c4b5c9dd3df5c,0xdf5c2fd3df0e3df5,0x615f79b872df7772,0x5fa72df078972df7,0xb01f2b72dfc72dfb,0x4b8783b8790df7b2,0xf4b4a1df8790df7b,0xf50c7b81b4b8082d,0xb87b1b343df8980d,0xf980df8dbf63df8c,0xf282df1c22dfb22d,0x7b581bce1df5682d,0xf5782df382df0f4f,0x980df7b07b87b0d1,0x87b0482df15a1df8,0x83b8980df7b582df,0xdf8980df7b4b8987,0x982df80882df16a1,0xb818652df9b7b87b,0x0df1710f82df2b09,0xa17e14df1719b1f5,0x137f1df19b19d1ab,0xdf17141816f92dfa,0xa181361b1719b634,0xbb13df17b77b1616,0x137b292df10b1211,0x66b82a2df127f19b,0xb62c60b61bf3616b,0xdf6a4b696360df64,0xdf680cf69b64be74,0xdf3cacbf6f6a1c92,0xdf5c25c75c25cd70,0x95c4b5c95c17ff03,0x70df8d3df9d3df5c,0x92df5c3cf82df5cd,0x792dfd70df492df5,0x1df2a2df1d70df9b,0x16b143c616143c7a,0x1df6b16b7b992df6,0xca63ff6f49d1dfad,0x67b77b61b6b3ca43,0x6b9b692df63ad3df,0xb0460df07c9a66b6,0x703ba3b07a9b05d9,0xdf7ca04b80707080,0x881df7c01f1df9a2,0x0a04ba8bf0aa2dfa,0xba0a8a1dfba2df0a,0x71cb70c4b0ca2df4,0x19da13179d534df1,0x3b2d00b019d1d19d,0xb3a13df17b77b7bb,0xb15d19bbb1293df0,0x0f800f00b02bb010,0xa2df000f793df0b0,0x77b06b01d01000ff,0xb0b2df6bc93df07b,0x3df5c75c3b906b27,0x4b5c7f83df5c3cd0,0x97b2df5c25b5af5c,0x9a1df3b27f99b95c,0x96b97b91916b1269,0xf9b2df8b2dfbd1df,0xdf5db9bdbc3fdbb9,0x1bdb1b543dfdbea0,0xfea0df0adb8db8db,0xffb2df4e22dfd22d,0xdfb62df0b40b0c2d,0xb6bb4bb1c2df0c62,0x6565ea0df52fdb5d,0x5b5db63c2df06060,0xaa1df2c2df0ea0df,0xb780adb4606db404,0x84b83b8788b0df87,0xa1f7b0ec2df86b89,0x9080fc2df2b8b0df,0xb8752df6b5d7b06b,0x77af31d3ba0507b6,0xd2dfa74b39a934ba,0x704f7d2df1d9bf36,0x30f8f1df53b53a3a,0xdf6d2dfa1b562df5,0xf1bf22df575db073,0x11bfb2dfaabadd2d,0x1bcb1b41b5cd2df3,0x56d2dfa5cb1b53b5,0xb032df575db173df,0x1b57d5ab513e2df1,0x57d35b8b1b50c50c,0x2df50fb0b4bfb5af,0xe2dffb5fa3df7d7d,0x7d0c50c9a2df5354,0xc2a4df7d2c0b7dfb,0x4df7d2ca2c02c4b2,0x7d8b7d5617d2c6f7,0x73837ab327d3ab2c,0x2df355b36dbd2df3,0x54bab7dab30c31fd,0x685763b759b55d9b,0x68586ed2df586757,0xb656563b54b5d2df,0x4b3bab3bab656ab4,0xb737af3b4bab6ab6,0x31d73837373831d3,0xdf9390f2df4b3738,0xdf52b32b3b54b9d2,0xd51d5e82df1d3ce2,0x32b32b3b33b37af1,0xfa6f7b1bc5ffe2df,0x3df843df362df530,0xfec2df8372df1be7,0x2df5c70df8db273d,0x6f2df7b513f2df13,0xb8042b57b04f2df5,0x4df3b8462df9b877,0xc70df7b4b898786b,0xdf1b8cb865f2df2b,0x1b943df952df5e70,0xb373dfec2df8cb7b,0x57303df332df575d,0x0c50c56a03df57b7,0x805b2b50c50c00c8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[Jz,Jg,Je,Jb,Ja,Jd,Jf],[Jz,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Jz,Jc,Je,Jb,Qh,Ja,Jd,Jf],[Jz,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Jz,Jc,Je,Jb,Ja,Jd,Jf,QI],[Jz,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Vx,Jc,Je,Jb,Ja,Jd,Jf],[0xaa00aa00ff00ff00,Jc,Je,Jb,Ja,Jd,Jf],[Xz,Jc,Je,Jb,Ja,Jd,Jf],[Q1,Jc,Je,Jb,Ja,Jd,Jf],[KH,Jc,Je,Jb,Ja,Jd,Jf],[KO,Jc,Je,Jb,Ja,Jd,Jf],[JT,Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Jn,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Jc,Je,JA,Jb,Ja,Jd,Jf],[Jg,Jc,Je,JV,Jb,Ja,Jd,Jf],[Jg,Jc,Je,KQ,Jb,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Jm,Ja,Jd,Jf],[Jg,Jc,Je,Jb,JD,Ja,Jd,Jf],[Jg,Jc,Je,Jb,JD,Ja,Jf],[Jg,Jc,Je,Jb,JS,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Kg,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jo,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Jp],[Jg,Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jg,Jc,Je,Jb,Ja,Jd,Jf,KD],[Jg,Je,Jb,Ja,Jl,Jf],[Q3,Jc,Je,Jb,Ja,Jd,Jf],[Q7,Jc,Je,Jb,Ja,Jd,Jf],[Vy,Jc,Je,Jb,Ja,Jd,Jf],[Vz,Jc,Je,Jb,Ja,Jd,Jf],[Qe,Jc,Je,Jb,Ja,Jd,Jf],[Kq,Jc,Je,Jb,Ja,Jd,Jf],[Kq,Je,Jb,Ja,Jd,Jf],[Jn,Jc,Je,JA,Jb,Ja,Jd,Jf],[Jn,Jc,Je,JV,Jb,Ja,Jd,Jf],[Jn,Jc,Je,Jb,JD,Ja,Jd,Jf],[Jn,Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jn,Jc,Je,Jb,Ja,Jd,KZ,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1442 [0xb8a52df4c8cb807f,0x2df5232dfe70df8c,0x2df50cdf2df81baf,0x0cf2df2be70df0bf,0xdf05d7b4b7b707b8,0x4b0b3df0fb00bb52,0x010507b757403df5,0x1b8e52df2d7ef2df,0x6bb03df2b7b86b28,0x2c00bf52df05d601,0x3df0684b83a4df08,0xdf6b97b603df0190,0x2df706b864b08162,0xc73bb03df262df85,0xdf2b3c03c5f2df05,0xdf85b4b09124bfc2,0xf2d2df6b9096b9f2,0x10cf2df5b5c71d2d,0x533fef2df5bf82df,0x103df203df75c521,0xf603df078503df76,0x90f2703df803df73,0xdf6b85867f2df570,0x6b56c03df574bdc2,0x9b5d7b4b74b092df,0x809b810c4b8783b8,0xb086b4b89874b04b,0x3b89b27f7b077b56,0xf809b810c4b89878,0x2df780f03df1ba1d,0x013df5a0f552df45,0x5914b5ac2df18581,0x51113df5a0f74b19,0x13df77b515192df1,0xdf2bccf28f313df2,0xb4b9c2df2b818413,0xb813df574b6b9196,0x3df77b515292df12,0x30f19f59538f2b91,0xf73dfc43df352df5,0x5d73df1b5172df1b,0xd5dbaa2dfaa82df8,0xbd62df50b432df55,0xf0505f13dfdb565b,0xca1dfc13df05e13d,0xcb5db46ad13dfdba,0x50b042df55d5db95,0x1b3dfdb57b5bb5fb,0xcb5851b51b053df5,0x00c00c57baa2dfa5,0x0da1df723df8b50c,0xfcc0606823dfdb8b,0xdf743df442df532d,0xdf07bdf1df1b5934,0xf8cc687b028b2a33,0xacc81b7b1bdb473d,0xba1b3ba0ca7542df,0xa9ba9daabaf14df1,0x8b1cb8f1df1b510c,0x81bdb573dfa1ba14,0xdf632dfcc2bcba1b,0x1b5144dfb43df642,0x1b519bccdb1ee1df,0xa1b81bcc6483df01,0xdfb3f8d01bdb1bdb,0xdd2df1b5842df732,0x2df1b3f2df51b3b5,0x3df0b500f682df28,0x5b3f0b0c2df252f4,0xdf51b500f51b500f,0xf8d572df00f1baf2,0xf00f500f500f583d,0xa1b1df083df1b5b3,0x7f1b183df1c1ba8d,0xda81c1b8643df1c9,0x673df1cdba43dfa8,0xd43dfadbb7faf0df,0xa75fe43df1b46f8d,0x942dfa970df8da8d,0x87a81b70c83244df,0xa6f7b0c7b0b44dfa,0xdf491dfa970df7b8,0x3df8040a81a1bf53,0x970df8a86acbdb77,0x0ca1bd43dfa832df,0xf6153dfa353df7b7,0xb970df7b0c7b970d,0x53df1970df591df7,0xf932df0b0df87b62,0x1b28b2e43df1a42d,0x9f7b5d64dfc53df8,0xf80b0df7b07b0dbe,0xc1df81b283df063d,0x1b8553dfdbea1dfe,0xc42dfa32dfac8db8,0xfbb57b6f2df1b51b,0xacbb1c2df252d53d,0xbcb1b5df2df1b51b,0x56b56b883df36b87,0xaf1b353dfa1bac7b,0xfaf1bdb1bcb1b0cc,0xd42dfb32dfac8a3a,0xdf1b51b3b083df1b,0xdf1d82dfc82df413,0xdf62f2263df0bc13,0x13df1b51bac0b2c2,0x7b983df310c1b9b8,0xf633dfac43f723df,0x53dfa383df1bac30,0xdf44f1bdb1bcb1be,0xe42dfa5da83f8163,0xa0cadb8abba2ca0b,0xb68ba084dfdbadb9,0xdb560ca9ba8604d8,0x1df163df8a6cb19f,0xfdbcba1b863dfafa,0xdacbdbcba81b363d,0xb4052dfc32dfc3f0,0xabe62df242f43dfa,0xdf242d53df4f2df4,0x3dfdb56d782df382,0x56d56d5c3fdb95f1,0xd672df6d56dbf2df,0xd5db56d56da83df0,0x63dfa33dfc3fdb56,0xb40d4102df0b1df2,0x73df41bc33dfdb4d,0xdf4712df812df1b6,0xdfdb4db456f0d153,0x1b8d1df841b48653,0xf3c5dba0dadba0da,0x1c1b152dfd32df17,0xf62df1b1c3b183df,0xdf482df1b5f2df47,0x4244bd13df45c882,0x3df323df54db972f,0x2df49549673df422,0xb17f5c2df6c2df4c,0x5c1bcf2df5b1b1c1,0x5b5cb83df3c772df,0xdfb23df5d2f823df,0x7b2df0c5b545ca23,0xf1b833df933df17f,0xdb1b43c2b1df383d,0x4c4f3c253df4db1b,0xb0f1b32f4553dfdb,0xb841b853df953df8,0x63df4cd1dfdd1df1,0xc563df663dfa48f3,0xdfac81be4fcb4a43,0xf582df1b252dfe32,0x3dfac5024246982d,0x061b8c2df7c2df42,0x9bc23df1b56c83df,0xf1ba01bdb1bac0c0,0xdf780df8cb68763d,0x1df583dfcd2dff32,0xd9f883df8072dfde,0x83dfe13dfdb2df0c,0xf8780df3c2df82fa,0x483df0c3b1df983d,0x3dfc02df65fb83df,0xc0c6d1dfc83df868,0x8763b53b6754c5d4,0x54c5d4c4bcb87576,0xb656564bcb868656,0x4bcb4b1dfe83df6c,0xb07a9b5d9b0c4bcb,0x4b7b70707b703ba3,0xdf09b5d9b0a0a00c,0x07b4ba0a5b1df293,0xb7b77b40f4c4ba7b,0xb4c7b97b4b5cb7b3,0xdf1cb7b6cbbc7b87,0xdf622df7cb7b6393,0x74b195914b5cb722,0xc40f4ccb76b515cb,0x4b5cb81b81b3b1b4,0xc4bcb2df959693df,0xb81b81b3b54c40f4,0xdf00f500f593df5c,0xb54c54c51b8ccfa2,0xb81b83b1b3b1bcb1,0xcb522df322df7cb1,0x5cb74b6b9596b4b5,0x53f5b93df6b993df,0x422df7cb70b2df7b,0xf92fa93df893dfcb,0xba34df076cb7bb2d,0xb2b3df0bb607bfb4,0x44dffb9dfbab0fb4,0x6fb9da9d39dfb9d0,0xdfb0bfb9d18bfb51,0xdf69dfb0fb3b3df9,0x7b4bc64df07b3444,0xf0fb0b691df05d60,0xb4b0bfb3bbb25a3d,0xba2df0b3b82df0bf,0xfbb10723df9b0b51,0xf6b3dfbbfb5d0a3d,0x4b0703b02bb09a3d,0xf0500bda2df08080,0xb00b000f0c06593d,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[Jn,Jc,Je,Jb,Ja,Jd,K0,Jf],[Jn,Jc,Je,Jb,Ja,Jd,Jh],[Kc,Jc,Je,Jb,Ja,Jd,Jf],[Q8,Jc,Je,Jb,Ja,Jd,Jf],[0xaaaaaaaa0a0a0a0a,Jc,Je,Jb,Ja,Jd,Jf],[JB,Jc,Je,Jb,Ja,Jd,Jf],[JB,Jc,Je,Jb,Ja,Jd,Jf,Jh],[VD,Jc,Je,Jb,Ja,Jd,Jf],[KP,Jc,Je,Jb,Ja,Jd,Jf],[Jc,XG,Je,Jb,Ja,Jd,Jf],[Jc,XH,Je,Jb,Ja,Jd,Jf],[Jc,0xafafafaf00000000,Je,Jb,Ja,Jd],[Jc,J1,Jb,Ja,Jd,Jf],[Jc,J2,Jb,Ja,Jd,Jf],[Jc,Kk,Jb,Ja,Jd,Jf],[Jc,JE,Jb,Ja,Jd,Jf],[Jc,JE,Jb,Ja,Jd,Jf,Jh],[Jc,Je,JA,Jb,JS,Jd,Jf],[Jc,Je,JA,Jb,Ja,Jo,Jd,Jf],[Jc,Je,0xf000f000ff00ff00,Jb,Ja,Jd,Jf],[Jc,Je,J7,Jb,Ja,Jd,Jf],[Jc,Je,J7,Jb,Jd,Jf],[Jc,Je,JV,Jb,Ja,Jo,Jd,Jf],[Jc,Je,JV,Jb,Ja,Jd,Jf,Kx],[Jc,Je,0xf0f00000ffff0000,Jb,Ja,Jd,Jf],[Jc,Je,KQ,Jb,Ja,Jd,Jl,Jf],[Jc,Je,Jb,Qw,Ja,Jd,Jf],[Jc,Je,Jb,VI,Ja,Jd,Jf],[Jc,Je,Jb,Qx,Ja,Jd,Jf],[Jc,Je,Jb,XS,Ja,Jd,Jf],[Jc,Je,Jb,0xf0f0fff0f0f0fff0,Ja,Jd,Jf],[Jc,Je,Jb,XT,Ja,Jd,Jf],[Jc,Je,Jb,J8,Ja,Jd,Jf],[Jc,Je,Jb,J8,Jd,Jf],[Jc,Je,Jb,0xf5f0f5f0f5f0f5f0,Ja,Jd,Jf],[Jc,Je,Jb,KC,Ja,Jd,Jf],[Jc,Je,Jb,XV,Ja,Jd,Jf],[Jc,Je,Jb,XW,Ja,Jd,Jf],[Jc,Je,Jb,0xfa00fa00fa00fa00,Ja,Jd,Jf],[Jc,Je,Jb,Qh,Ja,Jd,Jf],[Jc,Je,Jb,Qy,Ja,Jd,Jf],[Jc,Je,Jb,Jm,Ja,Jd,Jf],[Jc,Je,Jb,Kl,Ja,Jd,Jf],[Jc,Je,Jb,QA,Ja,Jo,Jd,Jf],[Jc,Je,Jb,QA,Ja,Jd,Jf,Ky],[Jc,Je,Jb,JD,Ja,Qj,Jd,Jf],[Jc,Je,Jb,JD,Ja,Jo,Jd,Jf],[Jc,Je,Jb,JD,Ja,Jd,Jf,Jh],[Jc,Je,Jb,JD,Ja,Jd,Jf,QJ],[Jc,Je,Jb,0xff000000ff00ff00,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1402 [0xdf0fb4b080fb207f,0xc06993df0506bea2,0xdf4b74b90fbbb6b0,0x0dfab2dfca2df082,0xf5cef2dffb0bfba5,0xf5c9d93dfb4f823d,0x6b3dffb1a3dfa50d,0x3df4b0bfb0b6b1df,0xa3df6a3dfd4ffb5a,0xf9aa3dfed1dffb97,0x3bdb3df70460df86,0x07070807962df3b0,0xc94b04b0807c4b08,0x3df5057c07c57c57,0xdf7c90392df7c092,0xdf7b1dfeb3df0460,0xf0fb3df9402dfcb3,0x3b7bfb7b0df8d02d,0x97b94b7b8023df7b,0x91502df817b0dfbb,0x6968e02dfbb4c3df,0xa2df18581123df57,0xb95151574b194b57,0xc3bfb5af90b90b70,0x23df58e72dffb855,0xdf4a2df8580d3df2,0xfb55c3b55c97d5a2,0x2df5c55ca23df55c,0xbfb3bfb5af5c9549,0x69ffb9c3df3b9fb3,0x2df5b3b97d97d97d,0x23df5bf72dfeb29f,0x6a2dfeb3c5b3ceb3,0xb3b95c94bd93df5b,0xb5bebb23df5beb25,0xf95cd93df9592dfe,0x7d8b1df3b5af8c3d,0x3df966ffbac3df3b,0xf9fbdc3dfcc3dfbc,0xdffc3dfec3dffd1d,0xdf0808423df07b71,0x0c23df577b94b3a2,0x4c94c077b9692df6,0x62df3b53b3d3df75,0xdbcb87574d3df878,0x6dfd2df54c94cdb9,0x5cb856d8662df6d5,0x40f4c5854c54cdb9,0xdbcb9b1df5d3df89,0x8ac9b0ccbdb98db9,0x089b2b8984b83b87,0x22df70c80dd3df2b,0x4b39a934ba222df1,0x73b79b74b0c3a3a7,0x9b4c233df9bff2df,0xdf79b73b57fe93df,0x7022df1f3df4cf12,0xcde3df3b73b73b4c,0xcfe3dfdafee3df74,0xb003df73b79b58f4,0xff93df9b4c333df9,0xf4cd12df79b73b12,0xb73b4c7e12dfef3d,0xf3df74caf3df3b73,0xf72bf4ccf3dfd7fb,0x45f0a3df9b4c633d,0x3bf4c404df504df7,0x3df9b103df73b79b,0xb73b9b947f9b4c83,0x73b4c7940df4c979,0xf947f74c904df3b9,0xdf2203df3b94c947,0xabf014df933df872,0x8c3df1a3df9792df,0x47fab1df3b30f99b,0x04df979f7a04df3b,0x1df97d04dfc04dfb,0xb94cf04dfe04df0e,0x31f877b79737f877,0xf04b8aa4df31f2c6,0x87877b082c4b184d,0x0787874b89877b4b,0xb8b33df73b77bd3f,0x73b7d3f55f2a3df7,0x73b87c12dfb14df8,0x6a4bf8914df3b73b,0xdcb29fa1a9f1df2c,0xdf9da4b2c4afa2c9,0x2c02c024dfa2c284,0x1917ab219d1acb9d,0x4df1aab0db12df17,0xd2dfa0a0abcb13c1,0xbab9ba6f1df09b0e,0xd9b04ba0a0ab0ab3,0x0703b7a0ab5d9b05,0x3b03bab4b8070708,0x0701483df014b04b,0xdf3b601802df6708,0xdfe33df673b4b1e2,0x93b262673b9b2131,0x73b8224df3b73b82,0x2df3b762626263b9,0x0b20b18f33df7b6e,0xb73b8424df173b87,0x09b7e2df3b020820,0x20b2892df043df02,0x809d14df3b073b9b,0x3b973b73b4b3b73b,0xb7af2e2df3b4c230,0xb9b20b20bcb82873,0xb873b80b83b22b73,0x3b7cb233b93b4b2c,0xb70b20bcb7b9e2df,0x3b73b87cb78e3df3,0x3cb73b93b4b17d3f,0xb8289bbe2df3b4c2,0x9e3df3b9b3b4c4bc,0xcb2c1df3b22b73b7,0xcb873b714df83bdb,0x784b89877bcb234b,0x143df7b3b742f078,0xb742f14f3a3df7b8,0xdf83b73b73b87873,0x5bfc24dfef1dfe24,0x3b83b74f3df3b70c,0x3b8034df1742f3b7,0xec71820b73b93b4b,0x6fec443dfa19b171,0x1f50df24f4a3df10,0x3b13b13b13bec3b7,0x4b13b817171813b1,0x14bbf1df919334df,0xcecaeca6b16b1aec,0x4df3b2ec173b9b10,0xbecf50df3b73b8e1,0xb20b2ec13b93b4b3,0x5f3df3b9b3b9b0c0,0xb3c1df3b212173b7,0xdf3b73b924df83bd,0xc4b6b1214b3b8234,0xdf73b70784b89870,0xb873b70b20b18943,0x93b4b3b8b34df173,0xbcc9bcc0c820b73b,0xa9bcc9b7b1b9bcc9,0xb1b3b1b3bcc9ba9b,0xb7b3b1b3b1b3b1b3,0xdf9a9e34df4ba7b1,0x1b7ba7b1b7b4b8e1,0xf8da8dd34dfa1b7b,0x3bcb3e2df3bb3fdc,0xf8db3f00f303df1b,0xc1df3bb3f0b20b00,0x0c3b1b8a7ff14df4,0x244df3b93b4b3b8d,0xf3bb60df0b20b28d,0x403dffb3b5af4e2d,0x60df4b16f053df5c,0xb824b39f5c1df3bb,0x4df4b3b8c34df3bf,0xb0b62c64b6cffb44,0x1df69b64b60b70b3,0x26cb6d34dfa64b75,0x4df28d26d36d0b8d,0x877b2628d26d8d54,0x032177b4df18705f,0x2c0bd6f05d650f13,0x04b944df01a44df0,0x08704b384df04b87,0x5cc81df15c5f2df1,0xa3df6a8f0253df41,0xf29c3dfac3df67f5,0xfa04dfe6f1af7160,0x23c073b7b4df904d,0x744df844b09124b1,0x26e1df7e1df39093,0x944df478844df73c,0x91df3962ba20a68f,0x4c84c7817b34b08e,0xbcb4bcb4b8713b80,4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[Jc,Je,Jb,VN,Ja,Jd,Jf],[Jc,Je,Jb,QC,Ja,Jd,Jf],[Jc,Je,Jb,JN,Ja,Jd,Jf],[Jc,Je,Jb,X2,Ja,Jd,Jf],[Jc,Je,Jb,JS,Ja,Jd,Jh],[Jc,Je,Jb,QD,Ja,Jd,Jf],[Jc,Je,Jb,QE,Ja,Jd,Jf],[Jc,Je,Jb,X3,Ja,Jd,Jf],[Jc,Je,Jb,Jt,Ja,Jd,Jf],[Jc,Je,Jb,Jt,Ja,Jd,Jf,Jh],[Jc,Je,Jb,Jt,Jd,Jf],[Jc,Je,Jb,Jt,Jd,Jf,Jh],[Jc,Je,Jb,X4,Ja,Jd,Jf],[Jc,Je,Jb,Ja,KX,Jd,Jf],[Jc,Je,Jb,Ja,KR,Jd],[Jc,Je,Jb,Ja,0xff550000ff550000,Jd,Jf],[Jc,Je,Jb,Ja,Kv,Jd,Jf],[Jc,Je,Jb,Ja,Kv,Jf],[Jc,Je,Jb,Ja,QG,Jo,Jd,Jf],[Jc,Je,Jb,Ja,QG,Jd,Jf,Ky],[Jc,Je,Jb,Ja,QH,Jd,Jf],[Jc,Je,Jb,Ja,Qj,Jd,Jf],[Jc,Je,Jb,Ja,Ks,Jd,Jf],[Jc,Je,Jb,Ja,Jk,Jo,Jd,Jf],[Jc,Je,Jb,Ja,Jk,Jd,Jl,Jf],[Jc,Je,Jb,Ja,Jk,Jd,Jf,Kx],[Jc,Je,Jb,Ja,Jk,Jd,Jf,Ky],[Jc,Je,Jb,Ja,Jo,Jd,Jh],[Jc,Je,Jb,Ja,Vi,Jd,Jf],[Jc,Je,Jb,Ja,0xffff00000f0f0000,Jd,Jf],[Jc,Je,Jb,Ja,Kd,Jd,Jf],[Jc,Je,Jb,Ja,KS,Jd,Jf],[Jc,Je,Jb,Ja,JC,Jd,Jf],[Jc,Je,Jb,Ja,JC,Jd,Jf,Jh],[Jc,Je,Jb,Ja,VS,Jd,Jf],[Jc,Je,Jb,Ja,Jd,0xffff0f0f00000000],[Jc,Je,Jb,Ja,Jd,Jl,Jf,Jh],[Jc,Je,Jb,Ja,Jd,Jl,Jf,KD],[Jc,Je,Jb,Ja,Jd,Ko,Jf],[Jc,Je,Jb,Ja,Jd,KZ,Jf,Kx],[Jc,Je,Jb,Ja,Jd,K0,Jf,Kx],[Jc,Je,Jb,Ja,Jd,Jf,VU],[Jc,Je,Jb,Ja,Jd,Jf,Ql],[Jc,Je,Jb,Ja,Jd,Jf,Yg],[Jc,Je,Jb,Ja,Jd,Jf,0xffffffff00aa00aa],[Jc,Je,Jb,Ja,Jd,Jf,JJ],[Jc,Je,Jb,Ja,Jd,Jf,0xffffffff00ff0000],[Jc,Je,Jb,Ja,Jd,Jf,K2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 1147 [0xdf09b07f2dfa707f,0xdf0453dfa79baa81,0xb87b4b74b74ba531,0x8713b804c84c7817,0xb8980e44df1bb1df,0x87810c683df80c84,0x13b809bf81df89b7,0x980f44df1054df87,0xb89877b7d1df84b8,0x3df7981df4b70784,0x4df712bc3df12b55,0x73d1df4b74b74bb0,0x17b2b2354df254df,0x1df8713b8989b078,0x098f02df554df2cb,0xb8989b07817b8987,0xf654df2db1df8713,0x810c892b7098012d,0x1df8713b809b89b7,0x4b877b89870982eb,0x2df28798786c1df7,0xf972df503df25c9f,0xbcc3df6a3df210b0,0x23b73b37fc04df27,0xdf723c744df7c1df,0xdf27254df97cf844,0x3b737f2b854df754,0x7b931f7b8853df7b,0xc1df78b4df3b737f,0x931f983b973b8786,0xf472df28f2df3b98,0xdf631dfb54df953d,0x7bdc3df7a3df9992,0x7c1df3b37fd04df9,0x851df2644df3b31f,0x54df954df97254df,0xb804c84c7817b78a,0x9870982fb1df8713,0x81df39b3013dfa70,0x731df3a53dfa9ba2,0xdf8af064df8a3dfa,0xfde81dfd81df71b2,0x3a4b39a934ba7fd7,0xf464dfb53df4b73a,0x77b4b74b7a92dfbb,0xf70c76a364b7b97b,0x9a934ba081dfe71d,0xaa64df3864dfa4b3,0xf71df70c776f378f,0xc9feaf964df764df,0xbcf62c4b2c7b62c6,0xbb326cb6864dfa2c,0xdf2cba64df36d06d,0x413df126236d8f64,0xe53dfa9bd71df19b,0x777f9a3df1931df3,0xb18a3a4b391934b1,0xf53df9b513df3b77,0x4b173b7870b20b13,0xf3b73b7320b3b93b,0x74b18063df9b613d,0x878cc1df7204df3b,0x74df1737f3b74b3b,0x0b6913df2c4b3b80,0xfbb60163df1cf0b1,0xbb2c3b0b2c5d404d,0x2c89f0b2c4bbb4df,0x1983df310b320b0a,0x54dfcb4df140f19b,0xb3130718374df370,0x0d212919b10b1210,0x974df2717b674df2,0xc215d3df22b22b23,0x23728774df282924,0xdf2c0b2ce50df20b,0xf051df4ba72df603,0xf9ec3dff6f3c363d,0x2ce04dfe50df8b2d,0xc4b74b8c1dfbb4df,0xc944dfacf4b0b3c2,0x2c9954df754df2c3,0x4dfc71df4b91e1df,0x7b2b290df3c93ca7,0x9089b023df82f1df,0xf92b3b82c290dfbb,0x9894b8112df0984d,0x41df39b3123dfa70,0x4ba70b90ba3a9ba8,0xf1df0e2df639a839,0x63dfa9b64b69c4b3,0x4df6360df626f9c4,0xf3bf84df70c1df87,0x94df96a9ca3b673c,0xc67686768212df60,0xb0c6969c94b696a9,0x9b99b99b99b99b99,0xdf974df7b99b99b9,0x51df3b394df7a1c1,0x2cf0dc14dfa3ba74,0x7b7494df7bdb9dba,0xb9db97ba7b0d7b7a,0x2c3b2c4afdb9db9d,0x223dfab72df703df,0xafbf541df9b694df,0x9dab8f3c563dfa9b,0xba3b3c3b2c4af9d9,0xdf2c8a3b92c3b3c3,0x92c99da3ca2c8761,0x803df3b93c99d99d,0x5c6c323df4c72df2,0x663df45c4741df6c,0xc3dfaa3df94c8f3c,0x3b4aff04df9b2dff,0x2744df43b9d9c1df,0x354df943c428cf6c,0x1df92ca54df854df,0x4df93c94ba74df2e,0xf69b423df6793ca7,0x36f0763dfa9b441d,0x74bcb7096894b076,0x0df5cb83df3c5c4b,0xf3090df9b014df09,0x10123c7ac1dfcb4d,0x4df01312f44df3c6,0xe1df4e1df6b038b5,0xf6a4df3c93c4b3c3,0xbc83df06b3c95a4d,0xb860df8787a4df06,0x72df2903df762df3,0xf3bc92df3c863dfd,0xf3b860df4b9b493d,0xa44df4b024dfbc1d,0x73b4af3b273b823c,0xf20d20d20b200f4b,0x93df6b20d00fca4d,0xa4df20d27b6b07bb,0xb020ab2ab920d7be,0x94b9460dfba3df9c,0x9803b97312df9cb2,0xb2dfca3df9cb7cb7,0x62ab6cb79b9b3df2,0xf9cb299bbb3df9cb,0xbcb798983b97412d,0xfa63df78684df977,0x3df9d92dfd8f8a4d,0x979b1c3df3b2dfda,0xb74df97ad1b454df,0xc3df9878784df99f,0x9cbfc63df17879b3,0x93b12194b97ea3df,0xf979821213b9713b,10008653]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd,Jf,K3],[Jc,Je,Jb,Ja,Jd,Jf,Qm],[Jc,Je,Jb,Ja,Jd,Jf,Yi],[Jc,Je,Jb,Ja,Jd,Jf,VV],[Jc,Je,Jb,Ja,Jd,Jf,K7],[Jc,Je,Jb,Ja,Jd,Jf,QI],[Jc,Je,Jb,Ja,Jd,Jf,Jp],[Jc,Je,Jb,Ja,Jd,Jf,Vl],[Jc,Je,Jb,Ja,Jd,Jf,K8],[Jc,Je,Jb,Ja,Jd,Jf,QJ],[Jc,Je,Jb,Ja,Jd,Ql],[Jc,Je,Jb,Ja,Jd,JJ],[Jc,Je,Jb,Ja,Jd,Qm],[Jc,Je,Jb,J9,Jd,Jf],[Jc,Je,Jb,J3,Jd,Jf],[Jc,Je,Ja,Ks,Jd,Jf],[Jc,Je,Ja,Jk,Jd,Jf,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1017) (nx := stop_x_8) (decHints stop_P 304 [0xd63df2b22b23907f,0x9399b5c3df9e92df,0x4df9798233b9723b,0xd74df970c3b897c7,0x20ab90c8c84dfecf,0x9798983b97512df9,0x929cab90ccbe84df,0x79829c63b97612df,0x79b89360dfe74df9,0xfa3df9e8f5c173df,0x4dff74df974b95af,0xf96b0373df6b7819,0xb97206b94b970b3d,0xb9cb294df9798983,0x0dc3f6da03dfab2a,0xab94b9cb1b3df96d,0x820db44df3b9720d,0xdf79890c084df979,0xc3df2b3df97b0473,0xdf9737f9731f79b6,0x573df7cb594df184,0x3df3b3df9f92df3c,0x894af284df979b7c,0x3df97b0773df6239,0x798983b972399b2d,0xb3dfcb7897384df9,0x873df7cb75b2df9a,0x3df0a2dfdbf9a4df,0xdf454df76b2df92c,0x84df70c471df9884,0xa0fb73df7571df9d,0xdf79af4b3df241df,0x371df88f2b4dffa4,0xb3df1a2dffdc73df,0x4b2df3f0df5b4df5,0x960df98ffd3b4df7,0x283df7b3b713df7b,0x8304df960df4b7b8,0x4b8cc1df73b8b4df,0x383df74b3b8ab4df,0xf0b2a2dfebfcb4df,0x4df73b0b87f26b3d,0xf0b74b74b3b73b50,0x00073b0bd5f2bb4d]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 394 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jq,Jc,Je,Jb,Ja,Jd,Jf],[Ku,Jc,Je,Jb,Ja,Jd,Jf],[Ke,Jc,Je,Jb,Ja,Jd,Jf],[Jr,Jc,Je,Jb,Ja,Jd,Jf],[Jx,Jc,Je,Jb,Ja,Jd,Jf],[Kz,Jc,Je,Jb,Ja,Jd,Jf],[Jv,Jc,Je,Jb,Ja,Jd,Jf],[Kh,Jc,Je,Jb,Ja,Jd,Jf],[Kb,Jc,Je,Jb,Ja,Jd,Jf],[Ji,Jc,Je,Jb,Ja,Jd,Jf],[J0,Jc,Je,Jb,Ja,Jd,Jf],[KA,Jc,Je,Jb,Ja,Jd,Jf],[JO,Jc,Je,Jb,Ja,Jd,Jf],[Kp,Jc,Je,Jb,Ja,Jd,Jf],[JP,Jc,Je,Jb,Ja,Jd,Jf],[JI,Jc,Je,Jb,Ja,Jd,Jf],[Kf,Jc,Je,Jb,Ja,Jd,Jf],[Jy,Jc,Je,Jb,Ja,Jd,Jf],[Jw,Jc,Je,Jb,Ja,Jd,Jf],[Ki,Jc,Je,Jb,Ja,Jd,Jf],[JU,Jc,Je,Jb,Ja,Jd,Jf],[Jz,Jc,Je,Jb,Ja,Jd,Jf],[Jg,Jc,Je,Jb,Ja,Jd,Jf],[Jn,Jc,Je,Jb,Ja,Jd,Jf],[Jc,Je,JA,Jb,Ja,Jd,Jf],[Jc,Je,JV,Jb,Ja,Jd,Jf],[Jc,Je,KQ,Jb,Ja,Jd,Jf],[Jc,Je,Jb,QA,Ja,Jd,Jf],[Jc,Je,Jb,JD,Ja,Jd,Jf],[Jc,Je,Jb,JS,Ja,Jd,Jf],[Jc,Je,Jb,Ja,QG,Jd,Jf],[Jc,Je,Jb,Ja,Jk,Jd,Jf],[Jc,Je,Jb,Ja,Jo,Jd,Jf],[Jc,Je,Jb,Ja,Jd,Jl,Jf],[Jc,Je,Jb,Ja,Jd,KZ,Jf],[Jc,Je,Jb,Ja,Jd,K0,Jf],[Jc,Je,Jb,Ja,Jd,Jf,Kx],[Jc,Je,Jb,Ja,Jd,Jf,Jh],[Jc,Je,Jb,Ja,Jd,Jf,KD],[Jc,Je,Jb,Ja,Jd,Jf,Ky]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 394) (nx := stop_x_9) (decHints stop_P 1366 [0x3f79a40df4be42df,0xf97a2f20f95f1df0,0x312df02f79713f90,0xfb2fcb9cbc2fd0f9,0x0c92fa40df0cb22d,0xb41f81f51f71f52f,0xf0fe1fa40df4b0c4,0xfc1f23f91f62f61f,0xf1f82f4b04f94b72,0x74b94b9d1fe0fa1f,0xa22df7cbfd1df70c,0xf33f53fd2f7940df,0x4b94b74b74b94b43,0xd1df7b0c80c90f7b,0x86f1df67f7e40dfe,0x8cb8cb12f84b760f,0x5f7b7e40df7922df,0x40df4b94b7b824f4,0xf4bfe0df9755f87e,0x5fd0f9894b74b814,0xdfdd1dfc7f0c90c7,0x1f97f1dfd7f79740,0xf79754f12f97daf0,0x740dfcb4b212df44,0xf22fa7faafeafe2f,0xfcb34faf0df9af85,0xf32f740df4b94bb7,0xfcbcafbaf3f0df64,0xfaf65f4b74f94b97,0xcb4bcb4b94b87fcb,0x78f1dfcb180df30f,0xb632dfe02dfcb7cb,0xc8f7f0cb5f180df4,0xf0c1bfcb0ccba5f0,0xcb94f73f8180df41,0x8c5f08f33f18f63f,0x2d1df70ccb0bf28f,0xdf4b742df732dfcb,0xfc1f58f48fcb7032,0xd1dfcb0ccb7cb783,0xcb79f1dfcbbb0df1,0xdf4b832dfcb240df,0x8f5bfcb3bf7b7bb0,0xf78f7bb0dfe0f7b6,0xcb7cb4bf88f7cb2b,0xffc1df4b0ccb7878,0xb74b7af1df4b190d,0x7bf190df4bc02dfc,0xa4f9bf86bff5f8bf,0xe5fb4f8190df4bcb,0x3af74bcb4bcb4bcb,0x4b932dfc12df7cb7,0xf16fa5f0c06f70c7,0x4f9af531dfa8f751,0x12df7cbdb1df70ca,0x2df4b842dfa32dfa,0xf94fdbf36f26f7b1,0xc8f61f241dfd8fb8,0xbfe8fcbf2bf441df,0xb1df70ce5f3f0dfe,0xf74bb32df7240dfb,0x1f93ff8ffbf8841d,0x7f809f7cb7741dfd,0xdf4bcb9b1df70c78,0x19f0bf1cf29f7d02,0xdf49fb40df74b74b,0xdf79f739f3b0c8e1,0xdfbf1df4cf59fa42,0xb3bcbd4f3cf3bcf1,0x69f4b3bef1df5cfc,0xbd51df20f3bc32df,0xc651df70c7b40df4,0x2f851dff7f751df0,0x73b73b73b7b40df5,0xf45f56f3bf746f3b,0x0c39ff5faaf66fc4,0x1df60f74b7cb8cf7,0x8acf762f9cf7b896,0xb0c371df3cf3bbaf,0x640dffa1dfdcf0c3,0xcf3bcb7e1df471df,0x71dfb42dfd71df78,0x3b0f1dffe1dffcf5,0x1f3bd32dfb71df4b,0xf73b7640df4ba9f0,0xecf89fcb99fbcf76,0x640dfccf72fc71df,0xbb9f3b73b7cb7cb7,0x97fcb86f55fe4f7c,0x160dfea1df4b0c4b,0xe1df4b74b940df4b,0x7160df3f1df4bcbe,0x96f081df281df73b,0xdf82f4bc9f08fd9f,0x4f4b74b3b73b7160,0x70c65f14f4b4bf7f,0x2dfe32df5e1df7cb,0xf70c70c6e1df4b94,0xf6bfa7fe81dfd81d,0xaf0c7df1df0c4b0d,0x32df4e1df0ccb0c3,0x4b0dff9f0c70c4bf,0xfc6f7bcf826fb6f7,0xf0df8a3f7878081d,0x7ff1df0c080dfcba,0xf0c30fcb1df0c70c,0x0af0c080df4b042d,0x8f05f7b080df0ccb,0xaf991df89fcb1afb,0x7bfbfcb7bc9f43f2,0x0cb7fcbd6f19fe6f,0x74b7002df4b590df,0x0d1df4bcbab1df4b,0x1a1df7b590df4b0c,0x83f2a1df0a1dfc8f,0xb741df15f7b4bccf,0x8a1df7cb7b40df74,0xaa1df70c74b142df,0xdf792fba1dfb5f0c,0xaf7bfe2fda1dfca1,0xf5b1df7c81dfa6f3,0xb1df80c739f8202d,0xdf4b6a1df8cb8cb1,0xa1df90f8242df7b1,0xc7651df0c73af4b7,0xaf0c83b1df2b1df0,0x6f873af71f4b1df0,0x7878281df8b1df77,0xdf30fcb22f86b1df,0xdf79a1dfa81df981,0x3cf451df402df4c1,0xf1b1df0b1dff81df,0xdf591df131df8c1d,0xc1df4bfb1df0c691,0xa1dfd0f11f342dfb,0x751df0caa1df30f5,0xf9f06f3b1df2b1df,0x1f0c1df0cec1dfcb,0x6f9c1df1c1df30f8,0x99fcb2c1df961df3,0x96fd2fcc1df3c1df,0x1df5bf6c1df5c1df,0xf24fdc1df7c1df84,0x40df4b34fac1df29,0x4b7502df4bf40dfa,0x91df4bcb491df4b7,0x1df0cba1dff40dfe,0xf0c1df16f4b1df85,0xdf6d1dff40df4b1b,0xdf7d1df9cfd8f9d1,0xcd1df4becf48fad1,0xf8f68fbd1df8d1df,0xc1dfb6f761df70c7,0x7cb7e1f6d1df7b81,0x78f74b442df881df,0xc732f8de1dfce1df,0xf1afcb2c1df7cf70,0xa1df91f2f1df7d1d,0x74b542df7640df70,0x0c7cafcb1f1df7cb,0x3f4f1df3c1df6cf7,0x1df4bcb74b991df6,0x0df0c70c4b74b7e7,0xb73b70cb40df3bdb,0xc7102df7b3b73b73,0x7f0c4b0ccb302df0,0x2df77b77b77b77b5,0x0df8bfeaf702df60,0xb0c1b1df46f7b724,0xf5c1df7b0c731df7,0xf8d1df7bc5f86c1d,0x7931dfbbf240dff1,0x878cf8222df802df,0x87cbf4fa02df7b9f,0x12f8642dfb02df4b,0x2df78787cb74b2cf,0x6f7b7b70dffaf890,0xdf7b631df4b0c4b5,0xf4bb70df4b7b87c1,0x41df4b7c42df322d,0x4be4f8cbfce1df75,0x4bcb4be40df112df,0x2df70c70c4b780cf,0x74b7d5fcbe12dfd1,0x85f022dff12df8af,0xf9c1df0ceb1df9bf,0xf9d1df05f73f522d,0x1df71a1dff0f622d,0x122dfd42df730f9e,0xdf422df77f74b7cb,0xdf050dfb4f64f722,0xd81dfc4f602dfca1,0xa3fa8ff12df6b1df,0xcbac1df38f4b0c4b,0xfde1df050df4bd6f,0x32df4bacfe8f422d,0x4b86fcb1f1df4b73,0x902df98f4b7822df,0x4bcb740df4b09fcb,0x3c0df0cec1dfcb0c,0xdfcb7cbdbf522df8,0x53f132df4f1dff71,0x232df7b7f02dfd9f,0xc0df84f0c4bcb1cf,0xc3d1dfcb87873b72,0xdf23f432dfad1df0,0x640dfcb72c0df2a1,0x7012dfcb3b73b7cb,0xcb795fcb4bcb7878,0x1df70c5d1df4d1df,0xfa1f532dfbd1dff9,0xb0ce7f74bcb7cb15,0xf622df7b690df0c4,0x8f432df2f1df241d,0x0c70c4b94bc71df5,0x4b993f532df7be9f,0xf0c4b94b7412df0c,0xdf0ca40df9cbc22d,0xfc6f8b1df73b7940,0xb2af18f132dfcc1d,0xe1df4b04f9cd1df4,0x1df20f90c90e1df1,0xdfbe1df940df0c4a,0x3b441dfd42df7ae1,0xf7a02df4b74b73b7,0x7fe0df9112df4b88,0xf812df512df612df,0xdf151df760f9712d,0x4b74f9822df4b051,0x1f9cb9d22dfe22df,0x32dfdc1df7cbabf0,0x1df74b94be6f28f2,0xdf74b94b74b70c2e,0x90df7e40df7cbf22,0xdf66f702dfda1df4,0xcb531df022df8e81,0xdf0c3e1dfcb4b94b,0x4bcbebf722df8490,0xb98781dfcb7cb4b9,0xfcb4bcb7912dfcb4,13333517]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 40 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[Jc,Je,Jb,Ja,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 40) (nx := stop_x_10) (decHints stop_P 42 [0x2fb2f91fc40df14f,0x71fe0fa1fa2f92f5,0xff1f81f11f43f03f,0x1f04f02fe1f20f57,0x72fd0fd2f13f62f5,0xfc2f82f60f12ff0f,0x1f45f23f61f41f53,0xc1f90f55f33fd1f0]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
def stop_x_11 := toC16 stop_d_11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_11 : 1 = stop_d_11.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12315731722521366479
def wit : Circuit := ⟨[⟨.and, [0,4]⟩,⟨.or, [6,1]⟩,⟨.and, [6,5]⟩,⟨.or, [2,3]⟩,⟨.and, [7,9]⟩,⟨.or, [6,2]⟩,⟨.or, [0,4]⟩,⟨.and, [3,12]⟩,⟨.not, [13]⟩,⟨.and, [10,14]⟩,⟨.or, [15,8]⟩,⟨.or, [11,5]⟩,⟨.not, [17]⟩,⟨.or, [16,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127872__k14

theorem PEqualNP.Outside.V_meta_127872__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315731722521366479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12315731722521366479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127872__k14.upper, PEqualNP.Outside.V_meta_127872__k14.lower⟩
