import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128873__k13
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xff000000ff0000,0xa0a0a0a0a0a0a0a0,0xff000000ff000000,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a,0xcccccc00cccccc00,0xffffff00ffffff00,0xff000000ff00,0x3300330033003300,0xffccff00ffccff00,0x33ff000033ff0000,0xff330000ff330000,0x2222222222222222,0xaa00aaaaaa00aaaa],[0xcc00cccccc00cccc,0xcccccc00cccccc,0xaa00aa00aa00aa00,0x3300ff003300ff00,0x3333000033330000,0xfcf0fcf0fcf0fcf0,0x22aa22aa22aa22aa,0x2222aaaa2222aaaa,0xfcfc0000fcfc0000,0xffff0000ffff00,0xffa0ffa0ffa0ffa0,0xfcfcf0f0fcfcf0f0,0xffccffccffccffcc,0xcccc0000cccc,0xffffcc00ffffcc00,0xaaaa0000aaaa],[0xfff0fff0fff0fff0,0xeeaaeeaaeeaaeeaa,0xf0fff0f0f0fff0f0,0xf000f000f000f00,0xf0f00000f0f0,0xcc000000cc0000,0xaaa0aaa0aaa0aaa0,0x222222aa222222aa,0xaa00aa00aa00aa,0xf000f0f0f000f0f0,0xcc000000cc000000,0xfcfcfcfcfcfcfcfc,0xfcfcfcf0fcfcfcf0,0x30f030f030f030f0,0x33cc33cc33cc33cc,0x5f005f005f005f00],[0xeca0eca0eca0eca0,0x3030f0f03030f0f0,0x3333330033333300,0xf0f00000f0f00000,0xececa0a0ececa0a0,0xeeeeaaaaeeeeaaaa,0xa0ffa0a0a0ffa0a0,0xecececececececec,0xffffccccffffcccc,0xff33ff00ff33ff00,0xcccceeeecccceeee,0xffff00ccffff00cc,0xecec0000ecec0000,0xffffa0a0ffffa0a0,0xffcc0000ffcc0000,0xcccc00cccccc00cc],[0xff003300ff003300,0xa2a2a2a2a2a2a2a2,0xdd00dd00dd00dd00,0xeecceecceecceecc,0xff00ffccff00ffcc,0xccffccccccffcccc,0x8888888888888888,0xcc00ff00cc00ff00,0xcccc4444cccc4444,0xccff0000ccff0000,0x3333cccc3333cccc,0xfffff0f0fffff0f0,0xaaffaaaaaaffaaaa,0xf000f000f000f0,0x3030303030303030,0xf0f0fff0f0f0fff0],[0xff00fff0ff00fff0,0xccffcc00ccffcc00,0xcf00cf00cf00cf00,0xa000a0a0a000a0a,0xfcfc0000fcfc,0xffccccccffcccccc,0xc0c0c0c0c0c0c0c,0xff30ff30ff30ff30,0xa0aaaaa0a0aaaaa,0x5f5f00005f5f0000,0xff33cc00ff33cc00,0xf0f00000f0f0000,0xf000f000f000f000,0xffcc3300ffcc3300,0xf0f000f0f0f000f0,0xfc00fc00fc00fc00],[0x33ff330033ff3300,0xff00ffaaff00ffaa,0xff00cc00ff00cc00,0xaaaa0000aaaa0000,0xfffcff00fffcff00,0xf0ff0000f0ff0000,0x33cc330033cc3300,0x22ff222222ff2222,0x4c4c4c4c4c4c4c4c,0x20a020a020a020a,0xf0fffff0f0fffff0,0xf00fff00f00fff0,0xfff00000fff00000,0xaa22aa22aa22aa22,0x55ff000055ff0000,0xf00ff000f00ff00],[0xfff0ff00fff0ff00,0xecececa0ecececa0,0xc0c0c0c0c0c0c0c0,0xfcf00000fcf0,0xcc00eeaacc00eeaa,0x300ff000300ff00,0xaa22aaaaaa22aaaa,0xffa0a0a0ffa0a0a0,0xffa00000ffa00000,0xfcf00000fcf00000,0x202aaaa0202aaaa,0xa000a0a0a000a0a0,0xeeeeeeaaeeeeeeaa,0x3330333033303330,0x2020a0a02020a0a,0xccffcc00ccffcc],[0xff005500ff005500,0xffff3300ffff3300,0xfc00f000fc00f0,0x2200220022002200,0xaa88aa88aa88aa88,0xcc000000cc00,0xaff0a0a0aff0a0a,0xffcccc00ffcccc00,0x3330fff03330fff0,0xffcc0000ffcc,0xaaaaaa00aaaaaa,0xccccffccccccffcc,0xfcf0f0f0fcf0f0f0,0xff00cc00ff00cc,0xffcc00ccffcc00cc,0xcece0a0acece0a0a],[0x202020a0202020a,0xeecceeeeeecceeee,0xfcf0cc00fcf0cc00,0xfc00fcfcfc00fcfc,0x22aaaaaa22aaaaaa,0x2020a0a02020a0a0,0x20a020a020a020a0,0xf0fcf0f0f0fcf0f0,0xdddd0000dddd0000,0xeea0eea0eea0eea0,0xeeccaa00eeccaa00,0xfc00f000fc00f000,0x8888aaaa8888aaaa,0xcc00fcf0cc00fcf0,0xa0a0ffa0a0a0ffa0,0xff30fff0ff30fff0],[0xfff00000fff0,0x33000000330000,0xff00f000ff00f0,0x22ff000022ff0000,0xccccff00ccccff00,0x44cc44cc44cc44cc,0xccc0ccc0ccc0ccc0,0xcfcccfcccfcccfcc,0xeeccee00eeccee00,0xcfcc0f00cfcc0f00,0xff00a000ff00a0,0x2200aaaa2200aaaa,0xce00ce00ce00ce00,0xfda0fda0fda0fda0,0x2200ff002200ff00,0xaa88aaaaaa88aaaa],[0xcc00ee00cc00ee00,0xffff00aaffff00aa,0xa8a0a8a0a8a0a8a0,0x3333ff003333ff00,0xcceecceecceeccee,0xff00f000ff00f000,0xffffaa00ffffaa00,0xff22ff22ff22ff22,0xfc000000fc0000,0x33ccff0033ccff00,0xa0aaa0a0a0aaa0a0,0xcc80cc80cc80cc80,0xfc00fcf0fc00fcf0,0xce0ace0ace0ace0a,0xfefeaaaafefeaaaa,0xff00fffcff00fffc],[0xaaa0a0a0aaa0a0a,0xcc00ee00cc00ee,0x3333303033333030,0xffff0f00ffff0f00,0xccccfcfcccccfcfc,0xfcccfcccfcccfccc,0xfcfcccccfcfccccc,0xa8a8a0a0a8a8a0a0,0xfff00000fff0000,0xffddff00ffddff00,0x3300000033000000,0xff000f00ff000f00,0xcc44cc44cc44cc44,0xffff00f0ffff00f0,0x88008800880088,0xff550000ff550000],[0x8800880088008800,0xccff0000ccff00,0xffaaaa00ffaaaa,0xcc33cccccc33cccc,0x2200222222002222,0x220022aa220022aa,0x3300cc003300cc00,0x33cc000033cc0000,0xcc330000cc330000,0xffffdd00ffffdd00,0xaa00aaa0aa00aaa0,0xffcccc00ffcccc,0xcf000f00cf000f00,0xf030f0f0f030f0f0,0xffff3030ffff3030,0xec00ec00ec00ec00],[0xff00ccccff00cccc,0xcfcf0000cfcf0000,0xfcccf000fcccf000,0xcc0ccc0ccc0ccc0c,0xfffff000fffff000,0xf0fcf0fcf0fcf0fc,0xccfcccfcccfcccfc,0xcc000000cc,0xf030f030f030f030,0xc0ccccc0c0ccccc,0xfff0f0f0fff0f0f0,0xc000c000c000c00,0xf500f500f500f500,0xeca00000eca0,0x1300ffa01300ffa0,0x300ffa00300ffa0],[0x20aeeaa020aeeaa,0xcc004400cc0044,0xcccc0000cccc00,0xf00000f0f00000f0,0x3333cc003333cc00,0xa2ffa2a2a2ffa2a2,0xa8a8a8a0a8a8a8a0,0xcc0000cccc0000cc,0xeca0a0a0eca0a0a0,0xfc000000fc000000,0xeeecaaa0eeecaaa0,0xdd80dd80dd80dd80,0xff000300ff000300,0xccaaee00ccaaee,0x33cccccc33cccccc,0xa8a8a8a8a8a8a8a8],[0x3ff000003ff0000,0xff00ff00ff00ff0,0xccc0c0c0ccc0c0c,0xdd005500dd005500,0x5f0000005f000000,0xa0ff0000a0ff0000,0xff220000ff220000,0x303030f0303030f0,0xfc30f0f0fc30f0f0,0xff333300ff333300,0x8a8a0a0a8a8a0a0a,0xcc003300cc003300,0x33ffcc0033ffcc00,0x44cc444444cc4444,0x7700770077007700,0x88aa88aa88aa88aa],[0xff00f0f0ff00f0f0,0xfcccfcfcfcccfcfc,0xff300000ff300000,0xfcfc00f0fcfc00f0,0xf300f300f300f300,0xff3300ccff3300cc,0xfc00fc00fc00fc,0xc0ccc0ccc0ccc0cc,0xc000c000c000c,0xf0000000f0000,0xce00ce00ce00ce,0xccc0ccc0ccc0ccc,0xcccc0c0ccccc0c0c,0xccccc0c0ccccc0c0,0xc0c00000c0c0000,0x30f0f0f030f0f0f0],[0x8888000088880000,0xee00ee00ee00ee00,0xfaf0faf0faf0faf0,0xec000000ec0000,0xececec00ececec,0xa00aaa00a00aaa0,0x33ff20a033ff20a0,0xb3ffa0a0b3ffa0a0,0xffb3a0a0ffb3a0a0,0xa0ecececa0ececec,0x22aa222222aa2222,0x30ff303030ff3030,0x3320ffa03320ffa0,0xb3a0ffa0b3a0ffa0,0xeca00000eca00000,0xeeeeeeeeeeeeeeee],[0x3000f0f03000f0f0,0x33ff000033ff00,0x5f0000005f0000,0xdddddd00dddddd00,0xf0ff0f00f0ff0f0,0xcc004400cc004400,0x33ccffcc33ccffcc,0x33ffcccc33ffcccc,0xfcccccccfccccccc,0x2222a2a22222a2a2,0x30f000f030f000f0,0x3c3c3c3c3c3c3c3c,0xfcf0fff0fcf0fff0,0xfcfcf4f4fcfcf4f4,0xff000a00ff000a,0xff002200ff0022],[0xff002200ff002200,0xff00a000ff00a000,0xfdf0fdf0fdf0fdf0,0xf3ff0000f3ff0000,0x30ff000030ff0000,0x330033cc330033cc,0x33ffff0033ffff00,0x8a0a8a0a8a0a8a0a,0xa2aaa2aaa2aaa2aa,0xaaaa22aaaaaa22aa,0xf8f0f8f0f8f0f8f0,0x5d005d005d005d00,0x88ff888888ff8888,0xa0eca0eca0eca0ec,0xaaa0aaaaaaa0aaaa,0xaaa2aaa2aaa2aaa2],[0xcc33cc00cc33cc00,0xeecc0000eecc0000,0xff33ccccff33cccc,0xccffff00ccffff00,0xffcc33ccffcc33cc,0xf5f50000f5f50000,0xffff0a0affff0a0a,0x3300ffcc3300ffcc,0x22002200220022,0xff88ff88ff88ff88,0xaa000000aa0000,0xc000c000c000c0,0x33ff00cc33ff00cc,0xfc30fc30fc30fc30,0xff0f0000ff0f0000,0xf0f0f000f0f0f0],[0xf0000000f000000,0xaa000000aa000000,0xf0000000f0000000,0xf0000000f00000,0xffff2222ffff2222,0xc0c00000c0c00000,0xc000c000c000c000,0xcececececececece,0xa0ffffa0a0ffffa0,0x202eeaa0202eeaa,0xeecceeaaeecceeaa,0xec00a000ec00a0,0xeca0ffa0eca0ffa0,0xaa0000aaaa0000aa,0xaa2222aaaa2222aa,0xfdfd0000fdfd0000],[0xffffeca0ffffeca0,0xaaccaaaaaaccaaaa,0xc00ccc00c00ccc0,0x202020a0202020a0,0x2200eecc2200eecc,0xcceeccaacceeccaa,0x22aaeeaa22aaeeaa,0x22ff220022ff2200,0x22ff22aa22ff22aa,0xddffdd00ddffdd00,0xa0eca0a0a0eca0a0,0xec000000ec000000,0xffecffa0ffecffa0,0xeee0aaa0eee0aaa0,0xeeeceea0eeeceea0,0xeeffeeaaeeffeeaa],[0xfcfffcf0fcfffcf0,0x33cc000033cc,0xccfcfc00ccfcfc,0xcc00fcfccc00fcfc,0x3300cc003300cc,0x33330000333300,0x88aaaa0088aaaa,0xfcf00000fcf0000,0xfff00f00fff00f0,0xaaaaaaa0aaaaaaa,0x3330303033303030,0xfc303030fc303030,0xfcfcfc00fcfcfc,0x22a222a222a222a2,0xa222a2a2a222a2a2,0xcc00cf00cc00cf00],[0xccffffccccffffcc,0xffff22aaffff22aa,0xa000a000a000a00,0x8800aaaa8800aaaa,0xff00aaaaff00aaaa,0x1300ff001300ff00,0x135f0000135f0000,0x2020f0f02020f0f0,0x20f020f020f020f0,0x2222000022220000,0x2a2aaaaa2a2aaaaa,0x2aaa2aaa2aaa2aaa,0xf300ff00f300ff00,0x30ff30f030ff30f0,0x7070f0f07070f0f0,0x3330ff303330ff30],[0xff33ffccff33ffcc,0xffff33ccffff33cc,0x70f070f070f070f0,0xf0f030f0f0f030f0,0xf0f0fcf0f0f0fcf0,0x33ff30f033ff30f0,0x3fff00003fff0000,0xf5ffa0a0f5ffa0a0,0xaa00eeccaa00eecc,0xaa222222aa222222,0xec00ececec00ecec,0xeca0ecececa0ecec,0xffecff00ffecff00,0xff030000ff030000,0xff33a020ff33a020,0xa2a2aaaaa2a2aaaa],[0xaa0aaaaaaa0aaaaa,0xaa88aa00aa88aa00,0xcfcc0000cfcc0000,0xfccc0000fccc0000,0xf050f0f0f050f0f0,0xf0c0f0f0f0c0f0f0,0xf0f3f0f0f0f3f0f0,0xf0faf0f0f0faf0f0,0xcc00f0f0cc00f0f0,0xcc0ccccccc0ccccc,0xccc0ccccccc0cccc,0xfc00cc00fc00cc00,0xfcfcfc00fcfcfc00,0xecffa0a0ecffa0a0,0xff33ff30ff33ff30,0xfffff030fffff030],[0xf0fc00ccf0fc00cc,0xffff00c0ffff00c0,0xf8f8f0f0f8f8f0f0,0xffffc000ffffc000,0xfcfca0a0fcfca0a0,0xffc0ff00ffc0ff00,0xfdfdf0f0fdfdf0f0,0xaaeeaaaaaaeeaaaa,0xee22eeaaee22eeaa,0xeeaaaaaaeeaaaaaa,0xff0cff00ff0cff00,0xeeffaaaaeeffaaaa,0xfcfff0f0fcfff0f0,0xecec0000ecec,0xccccc000ccccc,0x4c004c004c004c],[0x88cccc0088cccc,0x5500ff005500ff00,0xf000ff00f000ff00,0xff33f030ff33f030,0xff770000ff770000,0xcc0ccc00cc0ccc,0xcc88cc00cc88cc,0xcf000000cf0000,0xec00ec00ec00ec,0x8800888888008888,0xa00aaaa0a00aaaa,0xa00ff000a00ff00,0xff000a00ff000a00,0xfff5ff00fff5ff00,0xc00cccc0c00cccc,0xccccccc0ccccccc],[0xff22ffaaff22ffaa,0xdd550000dd550000,0x4c004c004c004c00,0x4c4c00004c4c0000,0x555f0000555f0000,0x8800cccc8800cccc,0x5d5d00005d5d0000,0x7700ff007700ff00,0x77ff000077ff0000,0x80cc80cc80cc80cc,0xaaaa2222aaaa2222,0xaaaaaa00aaaaaa00,0xcccc8080cccc8080,0xffa2ffa2ffa2ffa2,0xffaaff00ffaaff00,0xcc00cc88cc00cc88],[0xcc00ccc0cc00ccc0,0xccc0cc00ccc0cc00,0xccee00aaccee00aa,0xccfc00f0ccfc00f0,0xfcfc3030fcfc3030,0xff88ff00ff88ff00,0xcf000000cf000000,0xff222222ff222222,0xff303030ff303030,0xffc0ffc0ffc0ffc0,0xc4c4c4c4c4c4c4c4,0xff0aff0aff0aff0a,0x50f050f050f050f0,0x5500550055005500,0x202eeee0202eeee,0x2222eeee2222eeee],[0xfc0000f0fc0000f0,0xeeee0000eeee,0xfc00a000fc00a0,0xa0aaaaa0a0aaaaa0,0xf0f3f3f0f0f3f3f0,0xf0fcfcf0f0fcfcf0,0xffff020affff020a,0x202ff0a0202ff0a,0x25f0202025f0202,0x2ff020a02ff020a,0x2ff0a0a02ff0a0a,0x30f30f0030f30f0,0x3300ff003300ff0,0x3ff00a003ff00a0,0xa00ff0a0a00ff0a,0xacc0a0a0acc0a0a],[0x13ff00a013ff00a0,0x20ff20a020ff20a0,0x20ffa0a020ffa0a0,0x222022a0222022a0,0xa0fca0a0a0fca0a0,0xa2aaa2a2a2aaa2a2,0xecff0000ecff0000,0xcecccecececccece,0xa3a0ffa0a3a0ffa0,0xa8ffa8a0a8ffa8a0,0xfc00f4f4fc00f4f4,0xec00a0a0ec00a0a0,0xecffeca0ecffeca0,0xfca0a0a0fca0a0a0,0xfffcffa0fffcffa0,0xfd00f500fd00f500],[0xf0000000f0,0xaa00aaa8aa00aaa8,0x2200aa002200aa,0x22ccee0022ccee,0x22ff220022ff22,0x88ff880088ff88,0xaaaa0000aaaa00,0xcc00ee22cc00ee22,0xcc22ee00cc22ee,0xf00cf000f00cf00,0xf0fc0000f0fc0000,0xcccfcc00cccfcc,0xcceecc00cceecc,0xcceeee00cceeee,0xccf0f000ccf0f0,0xccfccc00ccfccc],[0xccfffc00ccfffc,0xfccccc00fccccc,0xa020a0a0a020a0a,0xa080a0a0a080a0a,0xe0c0e0e0e0c0e0e,0xa200a2a2a200a2a2,0xa2f3a2a2a2f3a2a2,0xf4fcf4f4f4fcf4f4,0xae0caeaeae0caeae,0xff00a200ff00a2,0x500555005005550,0xcc00cc00cc00cc0,0xff000000ff00000,0xff0f0f00ff0f0f0,0x1110555011105550,0x13005f0013005f00],[0x13ff000013ff0000,0x2222220022222200,0xfdfda0a0fdfda0a0,0x22eeaaaa22eeaaaa,0x22ffaaaa22ffaaaa,0x300030f0300030f0,0x30fc30f030fc30f0,0x30fcf0f030fcf0f0,0x30fff0f030fff0f0,0x3330330033303300,0x333033f0333033f0,0x3330ff003330ff00,0x337f0000337f0000,0x33ff030033ff0300,0x33ff220033ff2200,0x33ff300033ff3000],[0x33ff303033ff3030,0x33ff333033ff3330,0x3c3cf0f03c3cf0f0,0x3cf03cf03cf03cf0,0x4444444444444444,0x4c004c4c4c004c4c,0x555f5500555f5500,0x55ffff0055ffff00,0x5f1300005f130000,0x77ff770077ff7700,0x7f3300007f330000,0x88ff880088ff8800,0xb3ff0000b3ff0000,0xff130000ff130000,0xffb30000ffb30000,0xecffecececffecec],[0xa2ff0000a2ff0000,0xff5dff00ff5dff00,0xffa20000ffa20000,0xa2a2a2aaa2a2a2aa,0xfff0ff30fff0ff30,0xcc00cceecc00ccee,0xcc00ccfccc00ccfc,0xcc00eeeecc00eeee,0xcc00ffcccc00ffcc,0xcc444444cc444444,0xfffc3330fffc3330,0xf8f8f8f0f8f8f8f0,0xfcfcfff0fcfcfff0,0xcccfcc00cccfcc00,0xcceecc00cceecc00,0xccff00ccccff00cc],[0xcfcc00cccfcc00cc,0xddffcc00ddffcc00,0xec00a000ec00a000,0xeecc00cceecc00cc,0xf00ff0f0f00ff0f0,0xf03cf03cf03cf03c,0xf3c0ff00f3c0ff00,0xf3ffc000f3ffc000,0xfc00ccccfc00cccc,0xfc00fcccfc00fccc,0xfc30fcfcfc30fcfc,0xfcfc00ccfcfc00cc,0xfcfccc00fcfccc00,0xfcffcc00fcffcc00,0xff220022ff220022,0xff330022ff330022],[0xff330030ff330030,0xff333030ff333030,0xff33f0f0ff33f0f0,0xff880088ff880088,0xffdd00ccffdd00cc,0xfff300c0fff300c0,0xfffc00ccfffc00cc,0xf0ff00f0f0ff00f0,0xfc00f0f0fc00f0f0,0xfc30fcf0fc30fcf0,0xfca0fca0fca0fca0,0xfcf000f0fcf000f0,0xfcf030f0fcf030f0,0xfcfc30f0fcfc30f0,0xee00eeaaee00eeaa,0xdd00ffaadd00ffaa],[0xdd00dd88dd00dd88,0xee22aaaaee22aaaa,0xeea2eea2eea2eea2,0xff220000ff22,0xc00cc000c00cc,0x22222200222222,0x88888800888888,0xaaccee00aaccee,0xc0f0f000c0f0f0,0xcc000c00cc000c,0xcc00c000cc00c0,0xfcf00cc0fcf00cc,0xaaee00ccaaee00cc,0xff3f0000ff3f0000,0xfff30000fff30000,0xffff000cffff000c],[0xffff0088ffff0088,0xcc00fc00cc00fc,0xccc0cc00ccc0cc,0xf0303030f0303030,0xf0fcfcfcf0fcfcfc,0xccf0fc00ccf0fc,0xcf00cc00cf00cc,0xdd000000dd0000,0xee00cc00ee00cc,0xfc00cc00fc00cc,0xcff0c0c0cff0c0c,0x88aa888888aa8888,0xfaf0fafafaf0fafa,0xcc44cccccc44cccc,0xcccfcccccccfcccc,0xcceecccccceecccc],[0xccfcccccccfccccc,0xff000c00ff000c,0xff003000ff0030,0xff008800ff0088,0xff00c000ff00c0,0xfff0f000fff0f0,0xa0aaa0a0a0aaa0a,0xa0aff0a0a0aff0a,0xc00cc000c00cc00,0xc00ff000c00ff00,0xc0c0c000c0c0c00,0xccc00000ccc0000,0xccc00cc0ccc00cc,0xcff00000cff0000,0xf000f0a0f000f0a,0xf00cfcc0f00cfcc],[0x2222ff222222ff22,0x3030b0b03030b0b0,0x30f0303030f03030,0x30fc30fc30fc30fc,0xc000f0f0c000f0f0,0xf3fff0f0f3fff0f0,0x3f00ff003f00ff00,0x44cc000044cc0000,0x44cccccc44cccccc,0x5500555055005550,0x55dd000055dd0000,0xa000f0f0a000f0f0,0xf5fff0f0f5fff0f0,0x5f0055005f005500,0x5f5500005f550000,0x8800ff008800ff00],[0x8888880088888800,0x88cc00cc88cc00cc,0x88ff000088ff0000,0xa0a0aaa0a0a0aaa0,0xffffa2a2ffffa2a2,0xaa00aa88aa00aa88,0xaa888888aa888888,0xaaa0a0a0aaa0a0a0,0xffffaaa0ffffaaa0,0xc0cc0000c0cc0000,0xc0cc00ccc0cc00cc,0xc0ccccccc0cccccc,0xc0ff0000c0ff0000,0xcc000c00cc000c00,0xcc00c000cc00c000,0xeeaacc00eeaacc00],[0xffff0c00ffff0c00,0xffff8800ffff8800,0xcc00cc0ccc00cc0c,0xfcf0fcfcfcf0fcfc,0xcc00fc00cc00fc00,0xcc0c0000cc0c0000,0xcc0ccc00cc0ccc00,0xcc440000cc440000,0xcc88cc00cc88cc00,0xccc00000ccc00000,0xccc0c0c0ccc0c0c0,0xcccc000ccccc000c,0xcccc0088cccc0088,0xcccc00c0cccc00c0,0xfcfcf0fcfcfcf0fc,0xcccc0c00cccc0c00],[0xcccc44cccccc44cc,0xcccc8800cccc8800,0xccccc000ccccc000,0xcccccc44cccccc44,0xcccf0000cccf0000,0xccee0000ccee0000,0xccfc0000ccfc0000,0xcf00cc00cf00cc00,0xcfcccccccfcccccc,0xdd000000dd000000,0xdd00ff00dd00ff00,0xddff0000ddff0000,0xee00cc00ee00cc00,0xeecccccceecccccc,0xf000f0a0f000f0a0,0xf0fff000f0fff000],[0xfffffc00fffffc00,0xfcfc00fcfcfc00fc,0xff888888ff888888,0xffc0c0c0ffc0c0c0,0xff000c00ff000c00,0xff003000ff003000,0xff007700ff007700,0xff008800ff008800,0xff00c000ff00c000,0xff00dd00ff00dd00,0xff00ff22ff00ff22,0xff00ff88ff00ff88,0xff0c0000ff0c0000,0xff22ff00ff22ff00,0xfff3f0f0fff3f0f0,0xff77ff00ff77ff00],[0xff880000ff880000,0xffa0ffaaffa0ffaa,0xffc00000ffc00000,0xffdd0000ffdd0000,0xfff000f0fff000f0,0xfff03330fff03330,0xfff3ff00fff3ff00,0xcccccceeccccccee,0xcccceecccccceecc,0xfaffaaaafaffaaaa,0xaa000000aa,0x222200002222,0x330000003300,0x888800008888,0xaa000000aa00,0xaaa0aaa0aaa0aaa],[0x2a2a2a2a2a2a2a2a,0x3f003f003f003f00,0x3f3f00003f3f0000,0x4444cccc4444cccc,0x7777000077770000,0x8a8a8a8a8a8a8a8a,0xa0a0aaaaa0a0aaaa,0xa0aaa0aaa0aaa0aa,0xaa0aaa0aaa0aaa0a,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa8888aaaa8888,0xaaaaa0a0aaaaa0a0,0xc0c0ccccc0c0cccc,0xcfcfcccccfcfcccc,0xeeeecccceeeecccc],[0xf3f30000f3f30000,0xff0cff0cff0cff0c,0xff0fff00ff0fff00,0xffff0c0cffff0c0c,0xffff8888ffff8888,0xffffc0c0ffffc0c0,0xffffffccffffffcc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2828282828282828
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x20]
def n2_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 63 2 6 64 0x41 0xfff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x6a6a6a6a6a6a6a6a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40]
def n6_QM : List Nat := [1,4,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n13_T : Nat := 0xaec0aec0aec0aec
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n13_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n13_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n13_B n0_B n0_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800]
def n13_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0,1,5,4,3,2,6]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 2 [0x29c74261e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 10 3 [0x1c1d0807c231f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 2) (nx := n13_x3) (decHints n13_P 8 [0x441302]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxHeartbeats 0 in
theorem n13_len4 : 3 = n13_d4.length := by decide +kernel
def n13_d5_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 3) (nx := n13_x4) (decHints n13_P 14 [0x52500063e07e11e0,3]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n17_T : Nat := 0x1afc1afc1afc1afc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0x3333333333333333,4,[2,0,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3300330033003300,3,[0,2],false),(0x5555555555555555,3,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n17_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n17_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n17_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n17_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n17_B n8_B n8_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[2,3,4,5,6,7,9,11,12],[0,1,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n17_QM : List Nat := [1,2,0x100,0x400,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 7 7 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[2,1,3,0,4,5,6,8,7,12,14,15,9,13,11,10],[16]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 2 [0x2210cb0434841234,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 1 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxHeartbeats 0 in
theorem n17_len3 : 2 = n17_d3.length := by decide +kernel
def n17_d4_0 := decStates n17_I wBank 10 10 [0x1f049fc2e29c232d,0x60916244091705e,0x74a71d4887cec1f1,0x863a1b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 2) (nx := n17_x3) (decHints n17_P 30 [0x2510800570075153,0x45004055044]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 10 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 10 9 [0x4784e1f08c7c061f,0x243c090f8063efe,0xac7c5c1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 10) (nx := n17_x4) (decHints n17_P 201 [0x1501922511300315,0x44a4835115001511,0x1022264422262233,0x6304004224333601,0x1e25e027e1443433,0x2251133000b05315,0xb05312001515111b,0x101011652b533005,0x3b40001112111515,0x4040111754b5404,0x3432215152e20020,0x10003061e2622444,0x4433436363330410,0x4224]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxHeartbeats 0 in
theorem n17_len5 : 9 = n17_d5.length := by decide +kernel
def n17_d6_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l6_0 : LevelN true n17_T 6 n17_d6_0 := levelStep_fast (nl := 9) (nx := n17_x5) (decHints n17_P 26 [0xb1212b91813b3013,0x722a43231b30b34]) n17_cfg n17_l5 n17_len5 rfl (by decide +kernel)
def n17_d6 : List (List Nat) := n17_d6_0
theorem n17_l6 : LevelN true n17_T 6 n17_d6 := n17_l6_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 7 := lowSearch n17_B n17_l6 (by decide +kernel)

def n19_T : Nat := 0x2ce02ce02ce02ce0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n19_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n19_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n19_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n19_B n3_B n3_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000]
def n19_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0,2,3,1]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 12 [0x1e27e11e035e0300]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n28_T : Nat := 0xeac8eac8eac8eac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n30_T : Nat := 0x2cceea002cceea0
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,2,18)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xa0a00000a0a0000,3,[1,3],false),(0xffff0000ffff,4,[0,3,1,2],false),(0xf000f000f000f0,3,[1,0,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0x404040404040404,3,[3,4],false),(0x2222222222222222,3,[3,2,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0x4040404040404040,3,[3,4],false),(0x5050505050505050,4,[1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false),(0xaa00aa00aa00aa,3,[1,2,4],false),(0x8888888888888888,4,[2,3,4],false),(0x808080808080808,3,[3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n30_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 17) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 6) n30_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 6) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 3) n30_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 3) n30_B n0_B n0_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,2,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(3,2,3)]),(12,[]),(13,[]),(2,[(1,2,3),(0,0,4)]),(14,[]),(15,[]),(0,[(0,2,3)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(16,[]),(0,[(0,0,2),(2,3,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(0,0,3)]),(0,[(0,0,3),(1,1,4)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,4)]),(2,[(1,2,3)]),(2,[(3,2,3),(1,1,4)]),(0,[(0,0,3),(1,2,4)]),(2,[(1,1,3)]),(0,[(3,0,3)]),(0,[(0,0,3),(2,2,4)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[5,7,9,10,11,13,14,15,18,19,22,23,25],[0,1,2,3,4,6,8,12,16,17,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [0x20,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def n30_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 37 37 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[11,4,9,5,7,8,2,3,10,15,0,6,17,14,18,23],[13,12,1,26,24,29,19,20,25,28,31,16,33,34,30,27],[32,381,1751,22,199,40,41,50,54,46,901,37,51,106,816,44],[43,45,53,208,229,411,21,39,42,49,52,61,62,89,228,283],[818,1411,364,55,66,238,226,148,248,162,183,274,242,268,325,1317],[1394,38,58,63,48,57,47,81,196,123,83,88,184,211,67,68],[69,121,131,197,164,198,75,185,192,237,80,133,145,146,127,232],[194,224,263,489,1334,908,1428,372,464,516,56,215,307,85,96,136],[149,210,206,218,135,193,207,234,247,70,72,122,163,200,165,204],[233,76,79,103,93,142,144,151,315,182,188,221,249,230,293,333],[273,305,1499,485,1414,363,426,430,687,731,59,60,140,141,295,190],[124,153,152,154,155,82,92,97,134,245,147,220,143,231,269,300],[301,304,342,64,65,74,203,189,257,252,78,241,258,90,91,87],[86,117,137,166,179,187,348,343,216,217,317,223,235,286,340,267],[275,308,341,118,456,36,1358,358,357,394,405,421,1366,35,1844,2182],[294,186,84,243,244,180,138,170,246,98,161,171,77,94,271,102],[112,150,128,159,173,169,177,195,214,299,212]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d3_0 := decStates n30_I wBank 10 27 [0x400538002349da68,0x1841a0f011309321,0x19dc9190c1a06011,0x10cef00886779704,0x4024b4032623b802,0x1d693403600ad26,0x13034005fe34058,0x3402a009e068004f,0x10f027340e21e01c,0x6190340f1ff340e,0x206860091c099004,0x340f001404000392,0x21a1c09a0c0b0908,0x712c1501a1600b48,0xb5160431c4b0540,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x33]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxHeartbeats 0 in
theorem n30_len3 : 27 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n30_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 27) (nx := n30_x3) hs n30_cfg n30_l3 n30_len3 rfl
def n30_d4_0 := decStates n30_I wBank 10 192 [0x7d040980c0103e82,0x4c1f350160200c0,0x69680b23c1f3511e,0x34860009da691a4e,0x12e424238160dc02,0x1218ca9004000910,0x384e39a200b26c,0x73440be038e6690b,0x190a0cc0a842008,0x62781a8190a0c607,0xe80300a781d0063,0x4cf2258600900a70,0xc089e06a3c8a67,0x61781c08a409c,0x44e80d006070229,0x10f003044d20d01c,0x1b8227106003044d,0x1328341582271068,0x63028d12a81a051a,0x1e2d64b0683c48c,0x182e0c60181c921e,0x6411a418808960d0,0x54058304118c1801,0x40e009200c06a411,0x4c3004802390341b,0x341e004635b0022,0x38aa3c0340c00463,0x326a14cd22d06e0,0x501e298327203c53,0x38193501e030326,0x49380709c1936006,0x64ac0b8324e09c1,0x49a407028193282c,0x90060c9886a0c81,0x65a01925c060c92c,0x9032660496d064c,0x13509e078326a03c,0x6a03c19390d40783,0x2b7032565b819270,0x7064d23500e0c9a,0x20c94e04064a6160,0x4c064d40a8325381,0x16f01c2724110350,0x20788180709c9044,0xd8389205a1c4072,0x60071e9100c00e3d,0x1682c01c7a3c0580,0x5060008d27805e07,0x1e05a3c07cb80d25,0x5a092d0070416815,0x303a98c17828b40,0x60ef258a03a94c50,0x60c1dc163b3bc760,0x40381e299e20d1d,0x4532d0100201e29a,0x1f0716804494b4b8,0xb20401a0500c810,0xc59498062d0cc03,0x63424e03168d30,0x60011d0063c0023a,0x1a031a830004063,0x4c5842250031683d,0x40016108008000,0x790c6a03e0f2d016,0x5c8d23b10c5a0100,0x10040c08d08008d6,0x610049d000234084,0x2000d669004001ac,0x6e25802000d67100,0x33c4203b3b8761e1,0x5a05a112d00e41ae,0x403806419e017848,0x5c0d8d42d06c4196,0x40086a99807354,0x100d743c00e5597,0x20181c7801e132e0,0xe2c06e1b01c784a,0x1a0103703920388,0xe139b0770dc0e3c,0x4d8b780e139b0180,0x80709cf03600e13,0x1702c0600709d101,0x1cb83884e585d427,0x2e5c21c272e1501,0x173a06c0b96866,0x1700b188173a0162,0x58b81b2545a21c17,0x2c5a198162e1e80,0x58d80f01a0b1b036,0x17087058b80f07c0,0x1ce401aee5a05176,0x1c87b19cb40185e3,0x5174339681a00c67,0x1681a19cac1b0ce5,0x28aa20a565a08978,0x1940d1440a329720,0x28726b1541e0340a,0x1645a04caa330265,0x180200110810dd2c,0x3d0b2020a2191943,0x28cc59084d72e02a,0x84662e036331641,0x1806061e035198b8,0x310818024061c84,0x10040c420020004c,0x61b099030ac1004,0x61f042061b00d084,0x1e81a1798]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := n30_g4 (decHints n30_P 106 [0xf80f545000d20d38,0xd1bc1accdaccd461,0xd436d35d14d1259d,0x2cced0d7e3f3f336,0x81122283335d2dd1,0x224b22326b6b1118,0x3224b24b002224b2,0x623fd31d4d2bc122,0xdc9dc3dc28506b02]) (by decide +kernel)
def n30_d4_1 := decStates n30_I wBank 10 123 [0x18593507a2105e72,0x1c81a03459318f01,0x8203d9e01a10859,0x3c01a0002401a409,0x3040033c13400006,0x19e091040033c08,0x5400e019e0430fc,0x7900cb42180e019e,0x45a0200410c03412,0x1e2d1084f1686d27,0x10a12c3c5e896219,0x150d8b42086c5a06,0x906c723d4362d4,0x160d8962386c5300,0x42106c5a85c362d4,0x5a244362d0861b16,0x63c0310c12c293d4,0x1801cf63480e091e,0x18002091e2191d8,0x71048b43880e091e,0x132102c01c0f3c0,0xe0004c740780100,0x12d2581a0004c740,0x547b94cf33dc961e,0xe21012400800811,0x683c2ecd24f83600,0x90590c12e004d20,0x1cb238878039a61a,0xec1a0f17b319780,0x443c258787c12e1b,0x784b068040f0c63,0x603425af81e12c77,0x340c1f263870763,0x6804060c60c43a4b,0x43c0c12c77060960,0x103a328c82803063,0x6059034302c8160,0x74342c87c181645a,0x6e710f40d0dcd22,0x20b20d950590680d,0x1a41e03415348585,0x90e0a9641e0f815,0x1881b38816200367,0x38585921c1b2c816,0xe84c802001d08,0x23e801000e8be802,0x548007426430000e,0x1360b85e8e85a0d4,0x784bc340f0014404,0x2108026c10c34004,0x100a8f210802881e,0x72e0360c04200a,0x7803a217e01cb8b5,0x580c00e880b0181,0x34423913256148be,0x685a264302d0345,0x7c342d1f41a1689a,0x580c0f86a5f87d0,0x683d2b4b4c02fe5a,0x341b9f678364ad2,0x60430d0b02186058,0x2a109e00b4bc343,0x4f02d02a109e00d,0xf815084f01c82a1,0x58427802c15084f0,0x3c0ba0d86a7802c1,0x30b07c3c0160d8f8,0x1c0b07c3c01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_1 : LevelN true n30_T 4 n30_d4_1 := n30_g4 (decHints n30_P 75 [0xe310f300f371f80f,0x1f510f500f571f72,0x1dcd2fd2231e2028,0xc3280f17acac20cd,0xf7d382961f224b2d,0x81fec3cced3a1f91,0x461f21e39933b1f3,0x7ff6f2e24222]) (by decide +kernel)
def n30_d4 : List (List Nat) := (n30_d4_0 ++ n30_d4_1)
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := (LevelN_append n30_l4_0 n30_l4_1)
def n30_x4 := toC16 n30_d4
set_option maxHeartbeats 0 in
theorem n30_len4 : 315 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n30_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 315) (nx := n30_x4) hs n30_cfg n30_l4 n30_len4 rfl
def n30_d5_0 := decStates n30_I wBank 10 192 [0x39812b8c80c4406b,0x4a0f9e82e604ba1,0x50000300a0fa6006,0x441f3e00c0883e7,0x7a28530081f3d01c,0x103e8a004060081,0x4098040f99c04018,0x1f3d0020980c0fa2,0xc0181f3d026030,0xc0fa202a0181f3d,0x303e98004000,0x7d140800c0f9e801,0x181f450080080c0,0x20340607cf405802,0x5703e5e02c0607cf,0x30101f338ce0f978,0xf9a8bd0001f3d01,0x53e11e0f9288f004,0x15050853c8280b10,0x60e92c180141d368,0x1d2e8160b83a7c1a,0x2790100f074dc170,0x4e181da5b02c1b07,0x425090d60984a121,0x487900411090da0d,0x2601048670ac110,0x54242d8303a8486b,0x2240100023091023,0x1848910040008c24,0x2612214010002,0x4428161504867004,0x9112058020004,0x401000244482a008,0x486b00410090da0d,0x136008486b2a4010,0x1018090d6498485b,0xe64f02c1b090d63,0x4cda0a818399ac0c,0x4001cd12008003,0x19a42c01c733582a,0xf02a399ac2c01c7,0x51509e0a842399e8,0x2a19cfc014543384,0x4278222a13cbf014,0x4f03c02150dcc10a,0x25fc422a1b80c150,0x150ce008002a1b,0x62a13c101509e5f8,0xb1509e068a84f60,0x275038020a009430,0x7a02812750282502,0x4094905c02812751,0x3c05024ec0900602,0x127309805024ec0,0x508a028127508805,0x2524078a6010128,0x6008094501e29804,0x303802025140780,0x4049d81700809370,0x20500404a141600,0x5040002801012850,0x809430240180404,0x3c0202514078240,0x49b815008093989e,0xb8fc049e80f0640,0x3024f40c0f4049b8,0x5e124ab024dc078a,0x60d82e049e8ab024,0xa024ea24a60049a,0x2570e40a024ea068,0x74078dc049b82e02,0x3024f436806049,0x127610c03024f442,0x20078126e0000f0,0x3c09370200781276,0x1782203c093d0020,0x24d6578125e1d809,0x8810024e6148200,0x78184493c2e224ba,0x1b40c2809e069124,0x60205013c01000a0,0x6232e80e13c447,0x782003142798907e,0x13c4a610ba253084,0x449e0cb0a5706585,0x729895d311f87c9,0x19863d006072647a,0x22141f2251f81a0,0x38283e0321411c0e,0x2004038284300e0,0x38505e01c270a0f8,0xa0f206800141d46,0x313d330a0bc1600e,0x3e00c089147a0662,0x60088a3d01c08914,0x1296c0f14c253d00,0x53d0140304a7914c,0x45018253c81e0304,0x4304a5b300252d8,0xa094ea0502e129f,0x27c06c0a094f2098,0x420604a7c0d40a09,0x43a094ba2784a5b0,0x143f80a751d0f12e,0x4052b89e0100a730,0xa5706075014ce0c,0x100500c02a44750,0x18053d05c0300a79,0x14c4b1bc053987a0,0x58a02d80a731ac05,0x8187014e69a00a5,0x702c029f188014b6,0x14ea28814029d41,0x50e013014ea0f014,0x4a014b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := n30_g5 (decHints n30_P 435 [0x81a7d29db2175bf4,0xa30d38222339c1f8,0xb1b0d28821cd0d11,0x383822217f81e299,0xb27f882211222832,0x88ac861f23811133,0x61f37f1b261f1821,0x8323e383823c31df,0x31e93e32833cd8ac,0x7fd1f1e91e21e91e,0x33232010244b04f4,0x8221b014f526bf00,0x170b4234dddbc1b2,0x7f020b757f70be1f,0x6d022000277f226,0xd0097f387f24b24b,0x5bfec16d00013004,0xced01131ec10117,0xb1f3110c1112b301,0x84b0c740c91f1133,0x2b300201723ed44b,0x90fcc1021132b333,0x3f1f3a7f00506b50,0x5320f02f24f37bf3,0x7f3334f333533b7f,0xb2370df0b5c7f2dc,0x50222b22b22d7f22,0x2e7f59bf58bf2050,0x52b52b236b23a0f0,0xdf14bbfabf01350,0xd344acb080675186,0xabf8cc1b833cc331,0xff7f343a14141b1b,0xf3b2344f234b480d,0x4f12f54f902909bb,0xb3b0f308f84f74f6,0xb006b0fd01023172,0x5218f12c9094f000,0xa4f2210005552250,0x122f08db4f02]) (by decide +kernel)
def n30_d5_1 := decStates n30_I wBank 10 192 [0x3c05398420600a7c,0x2401a164053987a1,0x180a920001200c05,0x900602a48040480,0x61d8240180a92034,0x98053a13c0296,0x4029d804098053b0,0x3a1d84c029d80d09,0x2671d0052ec4e029,0x667e00a571901801,0x430014b20209e029,0x6e029c43d0dc053c,0x4f00f02a029e41a0,0x6802304ea0a84202,0x86095cb0304ba1,0x2282e8081d18275,0x7e975353f4ba0,0x3c193c8ae0c9e44f,0x4f20c82257064112,0xc06044f40a00c08,0x3120897858044bc0,0x706f044af1482257,0x1c08a6003038113,0x6006070227801003,0x17016044b80b8225,0x2810050227525011,0x1758a044ba098225,0x68060a022791f411,0x17432044ba610225,0x44ba9b0225d3f811,0x15c030bc1139a6e0,0x44f44e0225d0bc11,0x6803044e6090060,0x1822790dc03044f2,0x44ba208225c0ac0,0x30225e03c112f1fe,0xa4112d8a40895c2,0x7c540893c5e044b6,0x13c180449e328224,0x44ae2b8225730c11,0x225b1c0112b8340,0x68112e8440896c4f,0x11608974c4044ba1,0x7437044ba228225d,0x4ba9c0225d62c112,0x225d060112698a08,0x4112c91808964c60,0x7f158fc1b044b20a,0x31713c3a8b4bb160,0x6893d821fc5e3f00,0x302cd12b9a23f034,0x2d8063f96c061fcb,0x7020041fcce2f0fe,0xc07e278fe5b1fc7,0x22d65b0f00348cd7,0x1ad241f8069216c3,0x4004269ac182e04d,0x44d35a002696c1,0x409a6b24c4d2d8ca,0x35830019706b1901,0x4823586600904,0x411cc2c01c823c83,0x23d06a411780b06c,0x4616e311f8361a90,0x23580c690047a00d,0x12064023380c0c80,0x2011ac4f06402358,0x7435032011cc6a06,0x69008f40b8fc011,0x680403c53009140b,0xa6012480f14c023,0x50ed190047a0200f,0x18023d15f198047,0x11cc16018023d02e,0x4e00c011e8130180,0x23d0080780c01228,0x2f018023d0ec0300,0x4011ac4701802399,0x661f00c011ac0d01,0x406008e61c80c011,0x46b03cc0008f405,0x1e430047a010c00,0x50023d008430046b,0x1e817254023d01f1,0x1906011e81625802,0x8f43d9a8011e80,0x1260d5008bc019a8,0x70049200c680380,0x43d81c011e8030bc,0x2490080181c0122,0x40e009300d006070,0x68ba038023d06e01,0x1c011b836038023,0x8f80d01c011d8b1,0x17827008bc0384e0,0x60060b8047a4e402,0x634022f0900b8047,0x30047a00d2a008f4,0x3d0060b0047a0b41,0x6058022f0520b004,0xb0047a02016008e,0x23d02a0b0047a088,0x7a5e0022f0063380,0x69d004731044e008,0x23980e050047511,0x6098]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_1 : LevelN true n30_T 5 n30_d5_1 := n30_g5 (decHints n30_P 483 [0x45228f2230f2b0f3,0x444dc4505c4f545,0x550001b8bf355c4f,0x538f00540054438f,0xf2e5000b7d000505,0x22545dc4241b821d,0x58f566252555248f,0x8068f22555005022,0x20441b441b78f84,0x1514460df3000100,0x11960df560df380f,0xb1479a1f0b1f3f0b,0x88cbf1b1b007f440,0xb41b1e871ff6f444,0x1f371f24341b8541,0xf2f6f81f244533ba,0x88410f488f00f481,0x40b88f07f4409744,0xb440b40b0b410f4,0x7800444841b41b44,0xbf790f590f6798f5,0xf04a42f2332f231d,0x7472341423417052,0x31d4f40117447244,0x6b2ba8f1476be4f2,0x8940df7f4f4940df,0xf34311c1f3a74a8f,0xf14c7f353434f37b,0xf1360df31ebfb60d,0x2c0f21b462f28205,0x5c254f272f33372f,0xb44b21b2325c04b2,0x4f33c0f21b030d21,0xa24ba203a04b3a25,0xfc0f3926923aa020,0xdf283fbf5ccb39c0,0x9c215f82f21b20a0,0xa2f22b1b292f892f,0xcfb2f925facb29c9,0xdf9cb09c0dfb2f90,0xf35f89b8f992fac0,0x92b2832b21b32b0d,0x942832b283c2f21b,0x2f21b2421b2c8f08,0xb45f42421b424b2d,0x29cac0df02421b22,0x20280dc0df4b45f]) (by decide +kernel)
def n30_d5_2 := decStates n30_I wBank 10 192 [0x2802278001900475,0x2760116c2e008ae2,0xc023d1223d8047a,0x1200c02490820,0x18046b11c03008e6,0x3d030018046b0f00,0x300c023d08401804,0x11789100c023d08,0x22f052c70047a8d4,0x5e0a441008f4c700,0x22d9ea0117a36008,0x11f0c7008b65900,0x42781e011e84803c,0xf008f51b81e011e,0x4760e80f008f80a8,0x1e00004730002600,0x4b0008aec7804571,0xe011cc3a2c0023a,0xda2f002011ad3c1,0x783f008d61d00201,0x47901048008da2,0x4a7a240047908848,0xc0022d858038047,0x506e011cc34008b6,0x5402399780116c1,0x11b41a0ac0239810,0x11074011e4040e80,0x8bc0a898011e8,0x1f1e815084023d47,0x40181c9f9e8da019,0xe2a8bc0181c551e,0x4159545b0dcaa2d8,0x5a04c8d2b8831c97,0x22f0de5114c58288,0x6d97822348b6079a,0x606496111b65b03c,0x503257038192780,0x40649e040140c99c,0x190326d0c8192782,0x60649e190324d010,0x368324f00c192588,0x603c19278240c91d,0x2b01e0c9780f0649,0x495cf70649e07832,0x649e00032573dc1,0x8324f040192b820,0x1c192787e0c93c0,0x38324d01007064da,0x11419279160c93c0,0x3b200c93c45064ae,0x10f3064d6c80325,0x58520c92cf306496,0x7004064ce2f0324,0x64ae2a8324f0645e,0x324b070192b8aa0,0x8192d8440c92c4f,0xd40c9cc22064a61,0x28192d8d40c92c04,0x32530206a064d63,0x1c903e0980c9386a,0x2600709c903c00e1,0x39207a0200709c90,0x1f8f403920590202,0x2010171f8f40982e,0xb8fc7a02c171f8f,0x11f8f4058fc5b020,0x3d1b8341f8b41a00,0x2370ea3d178181d4,0x80607a370c80c0f,0xb0d27a1907a2f0,0x693d03c0b0d27a03,0x25b030692d8100b0,0x692d060349681e1a,0x26e060031d4d6c88,0x3401a005b2f8181d,0x3d0bd923d0d71d1,0x6c299680f218533d,0x4533d020078a67a0,0x6c0803c533d00807,0x47435a4a5a040532,0xc7a01c27018f092,0x80b80c7a04c170,0x58063d0160b80c7a,0x1e81e058063d0180,0x3814031e40805806,0x18f206814031e40,0x104014018f205814,0x49818031e82e018b,0x18b601818031e9,0x326004270063d0c,0x180c7a0040000c,0x62d01a0180c7a04,0x47a0400f018f41b0,0x1a0000c790100f01,0x63c8b40000c790,0x643e000063c87200,0x20031e40b000063,0x18f22e802031e41c,0x7007018f20580e0,0x4808031cc51018b6,0x190605808031cc3,0x3406358100e008,0x316c080f8063581,0x63d0e80000c7a238,0x1d0062d07a0000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_2 : LevelN true n30_T 5 n30_d5_2 := n30_g5 (decHints n30_P 649 [0xf290220028102302,0xf289d0f33955f2d8,0xcf2e8f365f52bf0d,0xf75f7231f8f02311,0xf02001df09f2ff0d,0xae2f02d8f330ce0d,0x25c2b219f22b5c33,0xc295c25c7219f92b,0x24b21b2601df19f5,0x1b325c32b332b323,0x2306b305232b322b,0x802341420202020,0xf3511df22312b311,0x5521b711df0ca01d,0x11df22365f2021df,0xf67724bf8fb2f659,0xb3a4b5c212b31075,0x9a294b46b1b4b822,0x35cf2f8f2fcb0808,0x1f33c1fa1e166113,0x29f8cc24f331143c,0xf33112cf3331139f,0xf50df4133b7f4324,0x3b7f333434f50df3,0x5ebf534f7bf53413,0xb32b334fa7f50b3,0xbf1f30b33360df3,0x2d20f30011df3cf3,0x1449f351402f3111,0x33159f314cf129f5,0x43cf80f29f5185f3,0x1143331141133311,0x4333114333114333,0xf111333116754451,0xf3f39f4cf61d4495,0xb60df133311011df,0xd60df3e30b0df4e3,0x1e30c2822e3c60df,0x1e3288822833830c,0x22c41df233223332,0xf0b232b0b22b3232,0x2b3225cf0b22b25c,0xb28820e1b21b20b3,0xdf1e41b442821b21,0xdf221b2bc69f2470,0x54b259632c341301,0xcef0df1e3953934b,0x280df72f3cb33355,0x99555252959972f2,0x2999254e2525332b,0x3f22331e25522233,0x1133381e31185330,0x2881a11b11b38228,0xb80dfa21b50194f0,0x2a5f033a1f023b06,0xc3a53a18f6b5f791,0x4f2000203a166355,0x61f212a7922044f4,0x987d12c31df0894f,0xaafd2229979f122c,0x2217f27f27d2]) (by decide +kernel)
def n30_d5_3 := decStates n30_I wBank 10 192 [0x40062d0680080c7a,0x8031e834018b41,0x18b430900031e994,0x1b8610e8063c0ee0,0x60262c1780104c58,0x583e002000b06,0x8b06e040582f002,0x2d840020b07a02c0,0x316c0f218b408180,0x158b635ae45b0408,0xc765b0d8562da56,0x408b614820811e50,0x1a440709c233e044,0x1684691004000c42,0x20001811a1401000,0x2339842060467600,0x1000234293a000,0x467301c0008cea0f,0x1a0004675140000,0x40008d284e8465b,0xd401000234a0420,0x800379d4261bcb4,0x6b2d8203795c0,0x58023592c001aca6,0x1e8041acb6008d65,0x2d9cc503685b,0x1342d93a2d96c5,0x58028096d018f0b6,0x47c5e098c82d47a3,0xd95358691f96c88,0x32c5b0f195278780,0xe402d860cb16c03,0x12a7a01c275ccf00,0x50080b92a7a04c17,0x4c952d8160b92a7,0x515ccb96d03254b4,0x58963d0180b12c7,0x316c08058963d03c,0x660b62112c5a0309,0x19e80709c833e146,0x2f00e419740800c8,0x597808354bc289aa,0x5d0ba041565e04ca,0x717803038ae3d002,0x3e00e13b327c05ca,0x328c0e3d00e13c82,0x71e80304c0e3d00,0x18d00726003030,0xe490068201c7a01,0x2f038f402006178,0x1c7a0f42f038f40d,0x20a0181c7a068590,0xc0e3c06c0181c7a,0x200400c0e4500e0,0x71e81a0100303924,0x20006071e94000c0,0x3038f4a0806071e8,0x7a41803038f42200,0x181c7a03403038,0xe3d0ee0181c7a1e,0xc900c0e3d016018,0x1c980103700c0e4c,0x13c0716855010030,0x6836038b41b01c5e,0xec1a01c5a0c00e2,0x6877038bc0d00807,0xf12101c5a2b40e2,0x7437038f00d06e07,0x4e7c01d0709cf01,0x600e0a04e7c01c0a,0xc273c00e1904e7,0x39f007048273e00e,0x1580e139f02c01c2,0x709d180200e139f0,0xb01c273e0100200,0x6139f01c01c273e0,0x273c00e139702001,0x2c01c274c058038,0x8139b80409cbc04,0x273d01613978080,0x2e7a011392f01016,0x161882e7a04c310,0x4c173d0160502e7c,0x1784804c173e0060,0x60360982e7a04c17,0x1e8b305cbc2502e5,0x58060b9e80400c17,0x5cf8058000b9f00,0x41880105cf820002,0x2402e7c1740105cf,0x73e0162402e7c010,0x5e01c172e0160382,0x72d11e0b968a405c,0x5e0200405cdc1a02,0x72f0880b9784005c,0xb9e8c905cbc0582,0x40360b9e80b06c,0x3802c173e0ba0b97,0x1682c7a28c162f0,0x163d03c1682c7a03,0x1e050163e010168,0x5c0b170080c8163e,0x162f0060602c7a0,0x2c5e0540c058f406,0xf40f0060b1e8600,0x3400058f8040060b,0x2c7c16800058f80,0x607c0002c7c0e400,0x4163e0160002c7,0x3c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_3 : LevelN true n30_T 5 n30_d5_3 := n30_g5 (decHints n30_P 651 [0xf1e4a41ba4216323,0x32a23a32333112a5,0xa3443a311a616231,0x25e12e21e323366a,0xb30b262b13f0b16b,0x2226b112e23b3234,0x226b6b213f23f26b,0x2123f0b0b126b113,0xf9939921103f16b,0x5dc0df26cf52333c,0x9c5f22052b36d0f3,0x29561277f4b22c5f,0x944bd5f4bc5f356,0x5292622545477990,0x24b502224b22287f,0x4b2220067f97f005,0xf0013024b06cf002,0x197f297020067f87,0x33f1129132b3103f,0x77003233297cf429,0x1e01df2132923499,0xe35b0df838361032,0x9233288289288cf1,0x281b282299228222,0xcfe5f94442994242,0x35fae0f40e0f09f8,0x27a0df89f235f22b,0x43082e3408a0df0b,0xcb9d2ca471f98082,0xf785cd0fcb08343f,0xca0df838e0f1e30c,0x8040f6f9cf24f433,0xf480880808808440,0xdf0330330880ea0d,0x4433852f09cf9ea0,0x335caf0dfa5c5c33,0x82444822ff0df15f,0x3328328223332882,0x328448222a407f22,0x251df4e233822c33,0x22333b2f9cf993e2,0x383338399f2f3323,0x38e0f33383336b1e,0xdf3e5f35335b0df8,0xf8f0f3fa0df33fa0,0xe3881e3bcf8acf59,0x9f826bb1f99f3381,0x23334a433826b834,0x5f6bf212f3348823,0x3883e382226ba9ff,0x39939293923332b3,0x2233221e32333283,0x2f22233228322282,0xf1e2332228823380,0x8242882881bf5fa9,0xcf1e26ba4f2281b2,0x47ffb0df53fc]) (by decide +kernel)
def n30_d5_4 := decStates n30_I wBank 10 192 [0x7807058f80382c5c,0x2c5e02007058f80,0x40162d17a0b16851,0x2c5e02004058ec1,0x2c162f01a0b17844,0x3c0b1783b058bc0,0x6808058bc6c82c5e,0x2a0b1e81e054163,0x70163e0b40b17008,0x1285e02c942f03c0,0x79761f0104a1781e,0x4b621006519ea431,0x633979771fa8451,0x40f19cbc018ce5a0,0x7c110ce5b0a4672d,0xcd97813668bd220,0x134c0b628c8a5b03,0x4271e8041044e3d0,0x6603814839e40409,0x4130c4b66e026189,0x26189e89f04c3139,0x31489101896c350,0x4000c5226e00200,0x8001000314893e0,0x8627906c000c4f2,0xc4b6ce0625b1740,0x28627a420312d936,0xb4b2062745b02c3,0x696c520302d3985c,0x3d0400605a730302,0x11802d2d8420605a,0x16a4452004000b52,0x20005a7908001000,0x2d3c8b40005a7903,0x4150042d3c87c000,0x36a185a5b1442d2d,0x43b0342d2d8f2169,0x520054433c8e3b91,0x1db3a3b1499d298,0xa0148501cca2ec9,0x20640521408010,0x57028ba598145d02,0x17014751980a2e9,0xa3c802060146d02,0x40d00c0a3c80e018,0x1615014750d80a2d,0xa3a81a00014750,0x14793600a2e81600,0x1a008146d0d0010,0x1c0a3a83c008146d,0x200401c0a428080,0x600e051e407028ba,0x28ba0401a0519c2,0x51d40d1240a36948,0x5808051d4390100,0x10340a3681a05174,0x6814754240a2e90,0x23281006814750e4,0xb06c0a3c8100681,0x205260221300a3d0,0x78038147c06c3500,0x5452e8161a8147c1,0x3a2228a575147e03,0x45d128d6278286b1,0x133a8026b1744a35,0x64f0c8132e8000a0,0x132b894099744a04,0x40995d3604cae5c8,0xa04cb6cf0265b51,0x4078265e31c132da,0x100013428ec0997,0x66d02c0004cea198,0x826750e80104,0x4132e8c400826751,0x680996c8f04cb603,0x4dd04cb6148265b0,0x2e2202657184132b,0x65715c132b8a0099,0x132e8720995c9f04,0x2099e85d04cba1d0,0x2c1f8069616c1b0d,0x63e974640624936a,0xd1f4ba038fa5d0f,0x71fc963f01e4a2e8,0x1107515d9f2bb3,0x2d866009106b004,0x4417833220b62e11,0x42e842060287c0d4,0x5b04003050f23002,0x20f0540a1b436050,0x30000143ca160a17,0xa1d440000143a8,0x5a2008e0a1d40b00,0x7050da200020a1,0x285d0b007050f202,0x143a8600a164510,0x2879424142e87220,0x42150287c078150,0x50f00a8420002898,0x17410308ba0a8420,0x48ba300645d03032,0x541]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_4 : LevelN true n30_T 5 n30_d5_4 := n30_g5 (decHints n30_P 317 [0x492942482a21e833,0x1b22244284442332,0xf222821b22424244,0x3f4e288282888420,0x1f84441b2888ccf5,0xb8f75c82fa20e1bd,0xa2f25f00aa870df8,0x1b1b9c0df39c99ca,0xf132920b64401297,0x8202301f20123201,0x3213200834604538,0x6294129671002012,0x1660033102450045,0xdcf511331100331,0x74f315f503e0f05,0x1829f8152ecf308d,0x5b4f90f5055090f5,0xf113b9f1598f94f5,0x3484874f22f1d0d,0x6a260032cd64f13f,0xacf5071201662fcf,0x25d0df02660c113,0x6b727cf25d0df06b,0x921df3e8f5389a20,0x4b8255351351224b,0x3c9f36bd1f84b1e2,0x324b24b884b851df,0x102]) (by decide +kernel)
def n30_d5_5 := decStates n30_I wBank 10 192 [0x40322e8080006475,0x646d010010c8da0,0x6858038647901007,0xe4040c8ea288645,0x4a12191740d0c8ba,0xf42e8100a8647,0x58944f078003d0da,0x4a2ea16251750,0x78082513c47128ba,0x13c441289e200944,0x28ba058944f6804a,0x945d6804a2e8722,0xb32e836251640b,0x72616c1b2ccb60,0x742e35cba171ae57,0xba000cc5d000d72,0x4c75004662e82033,0x4662b8cc3f02c011,0x3a0605c571987a05,0x45700c2e2c818171,0x2e2e9b017174d80b,0x21715c040b8ae008,0x210b8ae1d85c5703,0x20405c570782e2bb,0x5d0342e2e8921717,0x30b8ba170f43e0b8,0x5085c5d2042e2e87,0x40542e2c83c17175,0x3f8ba7f0fc210b8b,0x64ae5c8fcfe1e8aa,0x9e9b0fcb91b8165,0x184f4dc0c27a1806,0x40c2ea1a06175460,0x185700c2f030e652,0x40c2db440616c2f0,0x68000480303124a3,0x6061cc1200c0c3,0x200c2f082061781a,0x4c061d8b2030b6a,0x240c2f04c0617800,0x1b420004000310aa,0x7000061b40d0000c,0x30ba0f002061b43,0x68185b01c0c2e890,0xc00c2d8a40615cb,0x7b460616c5e030b6,0x13cde0309e1d8184,0x30ae2b818572040c,0x185b6900c2d8340,0x640c35a940616c4f,0x185b0540c2d82a3,0xc0c2e874061753c,0x2061b05a030ba2,0x30ec10802061f021,0x5421030f4100420,0x5c9a3f07021030f8,0x49c3f4987e01a4c5,0x66d296e501fc9e3f,0x40f180bc018c05b0,0x36038c05d004602e,0x43016c601f852301,0x4c180bc0a8c05b08,0x417ca23f084602f0,0x1f83c8613d0c1fa1,0x58089d96d461fa6e,0x2ad316e531dca43,0x3d0d3e0160dca879,0xd0790da552d8200,0x20ba1b0d05b03403,0xdc4f09a562f01a3,0x2cb4d3824371ea57,0x5e910d9042d806a,0x6179cc0100003,0xbce406806179cc1,0x20f4120bcf421006,0x905e72068120bce,0xbcea1305e5a0f4,0x570f4000bce60080,0x72b8681796c100bc,0x2c9ac03960b60685,0x4210062c9e80d00c,0x26164f40d0242c9e,0x2c9cc26164b40d0,0x59358602c96c1a00,0x23f01d0e2e8343c0,0x743cba01cb45b96,0x42d81ea617a5b1f8,0x3d9e80b428b61129,0x60201e3d9e81003c,0x6b4a4032d8203d96,0x208067a0050500c,0x2000800090069801,0x3490020002401a,0xf00009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_5 : LevelN true n30_T 5 n30_d5_5 := n30_g5 (decHints n30_P 348 [0xf10235116b355010,0x31010104f47f38dc,0x3003011d0df10102,0x9ffb0dfbd0dfd9f0,0xf64f584f12f08f5e,0x2844001b244f5864,0x5021b405021b2080,0x20505045021b884,0x874f41b41bf9fd9f,0x664d0b1e874f874f,0x6f4849bed0df2529,0x90af1e0df0205640,0xe0dfb0f0af63f207,0x68ed0df256080293,0x63f7e833823306f7,0x4b81e0df63f93c5f,0xf679f673e0dfd9f8,0x10030a246b33f79,0x233081b441b73300,0x93397d0f3016f334,0x2430f220144aa24,0x331e9535329d441e,0x5499007799235353,0xf621532622545494,0x77326f349343f28,0x6f21221223299340,0x9355f2313a672a02,0x373f80302cbf07a2,0x32228228202531af,0x4322885822823038,0x288]) (by decide +kernel)
def n30_d5_6 := decStates n30_I wBank 10 192 [0xcf4040000900692,0xfc1200cf4080240,0x10067801c1200cf4,0xd008090069201c1,0x33d0100202401a08,0x78048033d01a0900,0x401a4877048033d0,0x20078067a0687804,0x32d008078067a0,0x67a011a900cf4d4,0x1a368067a0106d0,0x10033d076368067a,0x24804098033d0084,0x30067a0680409803,0xcb6968065b1e02,0x50067349c032dcb8,0xd00200006910682,0xcf206800019e4,0x730f80000cf22d00,0x8066b0681000c,0x33c9be00806791e,0x45d004033c860008,0x78bd8066b144032d,0x52e00cb6d50065b0,0x56d58065b3e0032d,0x3c00cd602078019,0x65b060f900cd6d6,0x4d602030019ac930,0x640400ce63203001,0x65b02c0400ce61,0x340335cba0196dad,0x65b6b8032d87a0,0x38032da500196e5e,0x6790680d00ce64,0x5086000067803437,0x4033c134008067,0x6006522b0032d086,0x108033d20601968a,0x19e81a108033d15a,0x6c884019e83d1080,0x200ce404084019e8,0x5a068fb00cf40d08,0x32d26601968fb00c,0x7a0104300cf44d00,0x4568065a0204300c,0x5b0709e2d8244f16,0x21d8085d16c102e8,0x2d2523f0f54d2daf,0x316c0f0d8b40906c,0xd8b60806c5b0003,0x386c5b114362d802,0xac362dcbe1b16c3,0x64c020978040d8b6,0x17844104bc038825,0x4bd308825e03441,0x4c65c02c412f4c42,0x79482f016d797807,0xb60f1645b3d47c0,0xe5b108b22d01059,0x4f63c8166396c043,0x247501cf62c85803,0x580382479034000,0x12390100682467,0x16834004123d0600,0x48b41a0245a0c012,0x1e5e010da2f34e0,0x3cec00800079f171,0xa41003cf4040000,0x1e5e0101003cdc,0x3cf404020079d81,0x62441003cf811020,0x2e00e079783f03cb,0x79785103cbc0381e,0x2f0100201e6624c0,0x7978e003cbc2001e,0x1d8b8083605e4400,0x3b625d0ec762f00e,0x10843380e421740,0x4c7c040af2f010,0x3b0020004c740040,0x263b03c0004c,0x1f84c5e040262f01,0x201c262e00e13178,0x2d0a41314852098b,0x601033098f47084c,0x684c5e06804098e,0x60414e2f0f013178,0x1f876a79780d53cb,0x39263916d271fa5a,0x1741a0a8ae2b8545,0x28ba2d0545d0e82a,0x6d0050b2e8ba1,0xba6c0005d0049d,0x1d4dc004003aaa00,0x4802001d45200400,0x10a14802001e4a,0x3004004481619802,0x1b0cc01001120a86,0x810803300400448,0x200244200cc0100,0xbc0080079080330,0x400368ca008006d,0x1b49200400368f20,0x5802001d41800400,0xc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_6 : LevelN true n30_T 5 n30_d5_6 := n30_g5 (decHints n30_P 788 [0xf43b54ce0df03283,0xdf01c9901df45a0,0x3801df33584e0f0f,0x335833e0ffe0df33,0xc4fb7f343334411f,0x2e3e2f0339443955,0xf49444953322aa00,0x1df2226b80dfa726,0x1df022921dfc4f82,0xf123803f11df26a2,0x21df32ecf1232a5,0x3811df1a11df12a6,0xa42a1b062a600f02,0xfc11df1d11df07a7,0x221df013212af000,0xf72610f023121df1,0x6f710f321df1421d,0xf30f48f18f013213,0x4248f58f28f58fb5,0x6f4000444351df,0xf31df28042a41df0,0x408a0df2220223af,0x7933e94900330004,0x991e01e300031e07,0x32e099932e9741df,0x44aa4244421e31e0,0x51df24024841df42,0x282f0808151df9d0,0x20043f2442841df2,0xaa4282e202251df2,0xe2003aa333833300,0x1f304aa221af2001,0x2211f01c300f0df1,0xe7f77002051df1e4,0x58875572339bf334,0x1df53530a252c5,0x251e35bf0df3315f,0xdf35353592fd8f53,0x8f3bf0dfd2f31021,0xcf592f33c2f352c,0x5c51df0df5c315c3,0x3881e343883335c1,0x42081b2885c5c883,0x1df0c33284e04244,0x3401df831130c350,0x85401df8f21dfc4f,0x4a31df4424443c44,0xdf28ed0df424dc24,0x1df2489f31df2a41,0xdc422e4941df4435,0x23af2265f424273f,0x32c33e2332b41df2,0xb3480df532b9221e,0x23b0b555f2333b32,0x80df335f341df32b,0xe32b32a353a01df2,0xe58851e30b3372f1,0x31df2731df205331,0xf4af20521f220229,0xf4af40022000200a,0x7509702021f02021,0x21f30c097246f409,0xf30c0c3acf441df5,0x779954941e353521,0x99541e05334543e0,0x7323253345e02332,0xf347903f00341e07,0xab80dfa779507938,0x22f0210236260290,0xb0f9f77f24b05021,0xd5f201321305023,0xb306b4b023f0136d,0x24b24b87f226b306,0xe02256f002026b2e,0x7f26b67f025d0df1,0xc2041df0230139,0x130212356f22]) (by decide +kernel)
def n30_d5_7 := decStates n30_I wBank 10 192 [0x400368d8008006d,0x1d450004003a9860,0x7802001d45700400,0xea0d002001d49,0x6080010010a38002,0x1e44f004003c83,0x23c8020022422004,0x6a0d830008008905,0x30000e61000e001,0x5719018000ce0d,0x398c80015cbf0,0x732f0002d81011,0xa00a80073080920,0x10002e8e00a80073,0x2a200175b2000ba5,0x75b3000ba4d0005d,0x720200075388002,0x34002e8160200075,0x5d0780d000da0,0x78003687c001745a,0x5d174002e83c1,0xf21001a001d487,0x16815000f20682a0,0x2800790e415000f2,0x3c8160a800790f81,0x734c102e8160d800,0x2052081ac52040a,0x36d0102d8520816c,0x278bc0816db5040b,0x13c180409e3c820,0x40ae2b820571b01,0x2020571c0102b834,0x6d8102d89e0816e6,0x18440816db7040b6,0xe8102e810110207,0x691608174c4040ba,0x1e491040ba218205,0x698a08175110a410,0x17552040ba888205,0x76661fcca3f15410,0x81d16075004b02,0x74011d0ba008e84d,0x7e00b704f0ea672,0x3ac18fc15274b6dc,0x65754c472b80e239,0x472e8162395c4411,0x6069c65d9a07e2d0,0x28155501e844dc96,0x5114d32e9a63f0e5,0x330ba06cd25d34c7,0x31741a0dcbb3c81a,0x4d614b745b034a,0x315d12004ce1a078,0x2074009b513004b,0x1004ba05874009b4,0x180025d37c012e8a,0x70d0013c86000964,0x9741a0dc013c86,0x4ea490025d6ec,0x5d02c62004ea0588,0x12e8ba009745a004,0x9e66a004ba4380,0x220036009e41e054,0x1b004f231036009e,0x1f93c650fc9e2e8,0x450fcba1107e5b06,0x2aa07e5d10c3f2e8,0x79034482e8aa1f97,0x60c00e4f0113d120,0x6b088072d8d80393,0x2ba80e5d0b01801c,0x5d124072e9680397,0x72c88a039745101c,0x3974a801cba3880,0x701cba8a00e5d10c,0xc00e6d06007268b,0x7268160200e75190,0x39740d01cba0680,0x501cba4380e5d0f8,0x4b80e591b007268a,0x19ac072c84403964,0xa80e590b05f01cf,0x501cf20f02a039e4,0x790b01801cd20402,0xc00e890b01801c,0x3205836039e4080b,0x42c6f0073c836039,0x5803a24040b0073c,0x161600e79020040,0x30072c8381600e79,0x4d85216c1b290b61,0x262493e6e1fcda3f,0x43b1249ede8925b5,0x512dcde3f0784927,0x23f02004144ce148,0x15144b6110a25b14,0x208a67600512d8,0x2a63f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_7 : LevelN true n30_T 5 n30_d5_7 := n30_g5 (decHints n30_P 443 [0x1f1230132123313,0x1df51311324af202,0xc6b241df00c6b14,0x120026522121f02,0x624b256f2522624b,0xfa4f2321321af236,0x50266f53f0028d68,0xf078f38f231dfccf,0xf00851df06bc9f68,0x51df66f231df951d,0xdf6284fb51dfe9fa,0x281013600be2fce0,0x82811822217f2e28,0xc778011227f3228,0x523b00500523b001,0xb5af622bbf500500,0xf06235012e31df24,0x88821a5f31338837,0x511228273f2470df,0x211632dd411df225,0x14f6bf31318fcf50,0x5f02122f026afa9f,0x1df14f004f531dff,0x823a0f6bb9f6af53,0x2be41df572b31723,0xc7a0df33233abf1,0xb0df833310c35f31,0x13801dfe60df3335,0xf3e5f1611df11551,0xf0df23f21dffe0d,0xc5cf331fa0df3830,0x858810c010c10c10,0x631dff0f55855858,0x1858810c31bcf302,0x338350c332b0df31,0xf00c0c111e891f11,0xf170df641df99f31,0xf3f4f0c1e10c501d,0x3383d51df101270d,0x8631df10c1010c11,0x383f51dfe51df85f,0x6712a6167110c113,0xf67129624b26712a,0x6712b36712adcf89,0x60c2bf41df67821b,0x671]) (by decide +kernel)
def n30_d5_8 := decStates n30_I wBank 10 192 [0x7c0d148ae0591e5b,0x45b5e47f388fe701,0x2a1f87a6f96c349c,0x1d9f03f0c12e2db,0x1e8605b068302d9f,0x35c0302d83c1816c,0x5b076d58fc080c0b,0x78681e16c340f096,0x16c1a0f096d60784,0x50b6020685b0683c,0x685b02c342d8341,0x68040dce6388ed7c,0x49ede8ec770dcb60,0x82199e731f810a8,0x6741d9261496c080,0x5e2d81a2f16e751d,0x1fcee3f9d87e470,0x220be5702c9b2bcf,0x58fe791f8162f95c,0xf24f9e87e840fd8,0x701827cf60c13c1e,0x160c13c440609f3,0x8676f8042bcfa3f,0x3c0e008670e00b0,0x5d54100ae1c88057,0xae059005702c402,0x7c3f02cb52b81631,0x5520349e8a81a4f9,0x1e4081a4f3780d27,0x24f2d80d2787a069,0xd279c80693c1e03,0x517d003f9fc7edf8,0x1f8768a93d151fa2,0x487ed70fd091fd02,0x5281fd063fa087ea,0x7e0f07c4f0ec3e27,0x41f90e3f5507e470,0x15caf430fe851fd0,0x581a470680d2b81a,0x2384f2d81a2796c0,0x5896e016c0b13cb6,0x12dc1394b61d92e5,0x222dd0e3b33465,0x16e116c1e528b67,0x6e881d8160d93673,0x4b6280be5b2f05f2,0x785b1405f2987a2f,0x41b420b65e0ec502,0x1aa28b7448ed081d,0x6101c45b06ce22d8,0x3ba2c760f02a3c9a,0x248b60a9245ba30,0x59185b12c922d84,0x10153983c4616c,0x682a5b110152d81,0x30ec152d8160a96c,0x2583c0a96dc3054b,0x412d13060b689830,0x60d6e20305b7101,0x416c500609605836,0x60b60d0304b1401,0x6cb7468ed131d834,0x365b27c1b2d8880,0x2c2c2d8160d96dc5,0x565b068040ace60,0x25c62d9b2a116c77,0x161d1740d0e8ba6,0x740d398ba069685d,0x4ba0e06059174492,0x640b06d2f3c81a1b,0x3c0e02a79168152,0x600b06cf22e83659,0x261e89771cb41,0x30f414820261e822,0x1e851130bc110202,0x512626178221144c,0x8401001284b8985,0x608035004004a040,0x3e1320015a8e000b,0x2084003e01a10800,0x1f039084003e0b,0x5842001f03e084,0x7d004bc0586a001f,0xe40025c3e8012f2,0x21004f00a842009f,0xa8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_8 : LevelN true n30_T 5 n30_d5_8 := n30_g5 (decHints n30_P 525 [0x7109f267126038ac,0x66e90df62281236,0x781b7a4a411df21b,0x81b282c54244471b,0x7220a281b22869f2,0x24b2221cf1b42427,0xf2af114b2204b022,0x1e24b22100112342,0xdf25af224b00204b,0x11c90df2af32f811,0x1f8fc11dfd90df02,0xaf1f11df21b23282,0x333122af21321327,0xdff60df737ca0df8,0xcf140f1155113901,0xb4ea0dfc11df81f9,0x4b2274b722d11df1,0x7ec62533111f01e2,0xa171171230c76766,0x588558d18f107712,0x5531558571ab5f60,0x2180df4e2ec38331,0x20b72224b2224b1e,0x244420c17cf2142e,0x2d8833f2252221b4,0x237744114224b884,0x22c72c72222c2221,0xc123740df36f114b,0x1e23324b17940df0,0x221177e1f5bf224b,0x424224b22711757f,0xfe4f121df2247727,0xe70df7211d70df36,0x3411433175f321df,0x8f11728701f32143,0x82421df1b4321df8,0x4441b0250037f130,0xde21df25a21df1e5,0x2231df66f0022025,0x385531df6af00220,0xc53995c32a35c45f,0x31df4b731df63f35,0x99449242436b24b8,0x422731df241e0df4,0xf32c9f2b0f378f42,0xdfd9f951df32851d,0x8fbd0dfa51df3e0,0x26b24b831df96b22,0x888221e8332931df,0x41df4b226b6b882,0xe84b88a51df33883,0xed141df3]) (by decide +kernel)
def n30_d5_9 := decStates n30_I wBank 10 37 [0x54073e0ba1a8027c,0x1f00b1f0073e0161,0x60f8039e01c1f007,0x5fc512f042289782,0x751e21178352a4bc,0x1583d108bc308845,0x40bc568845a06842,0x5223e068fb2f0c34,0x18e496a921f3903e,0x79084bca18425e2,0x1810968151e4213d,0x4213d03c0a8427a2,0x141a978fa1f0100a,0x49b0d4f44b86a5a7,0x301a9a88c0d4b40d,0xb4058361a9e81b0,0x306e731cb2d0583e,0x4f03217c5e190be0,0xe02a10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_9 : LevelN true n30_T 5 n30_d5_9 := n30_g5 (decHints n30_P 143 [0x38f51dfe51dfb9f2,0x3331f5e38e51df33,0x9d5f9f41df23942a,0x24224442422b2c22,0xf4151df442442424,0xe28228882424841d,0xdf8341b244228241,0xf1b141df48afa041,0x81b441b6b844770d,0x26b2226b2e24b84b,0xb222c4b1e1b1e86b,0x51df2e3a8f6b3324,0x4b24b3e41df5e38f,0x441b2c332c2324b2,0x4b951df8]) (by decide +kernel)
def n30_d5 : List (List Nat) := (((n30_d5_0 ++ n30_d5_1) ++ (n30_d5_2 ++ (n30_d5_3 ++ n30_d5_4))) ++ ((n30_d5_5 ++ n30_d5_6) ++ (n30_d5_7 ++ (n30_d5_8 ++ n30_d5_9))))
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := (LevelN_append (LevelN_append (LevelN_append n30_l5_0 n30_l5_1) (LevelN_append n30_l5_2 (LevelN_append n30_l5_3 n30_l5_4))) (LevelN_append (LevelN_append n30_l5_5 n30_l5_6) (LevelN_append n30_l5_7 (LevelN_append n30_l5_8 n30_l5_9))))
def n30_x5 := toC16 n30_d5
set_option maxHeartbeats 0 in
theorem n30_len5 : 1765 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n30_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1765) (nx := n30_x5) hs n30_cfg n30_l5 n30_len5 rfl
def n30_d6_0 := decStates n30_I wBank 10 192 [0x7c0d39c9e051ce5f,0xc0e83e6a034e72,0x180507cf41283e5f,0x3e5f0000507cfa0,0x7cfc030040f9e811,0x480207cfc070040,0x103e6f03c0207cfc,0x3d8080103e6f0040,0x181f3d0440103e,0xf9e8010181f3500,0x42400c0f9e001018,0x607cf4aa80c0f9a,0x67a2000607cf4020,0x2c0303e6a1840607,0x1f3f0740303e785,0x7c0104c1f3780807,0x4bc0603e5f04c1f2,0x7c040481f3f0dc0f,0x20003e6d0a81f2,0x401f2f8020003e7d,0x3e6f0100107cde0,0x7cbe0683e5f02c01,0x3e5e1081f2f0160,0x4c853e82c4297898,0x13c00050853e8020,0x14be0610a5f03085,0x3a6b054852d8384,0x28140283a7d08c24,0x141d3e8140283a7,0x697c2b0141d3e828,0x3f0280103a6f4581,0x40081d3781e0103a,0xe938220081d3d80,0x53e0060703a7a160,0x5e05c1d2f0020b83,0x2008140e9f416074,0x13074be008260e9f,0xa03a7d55c1d2f8,0x1d3688e0a03a7d00,0x4040501d378020a0,0x280e9bc400501d37,0x49e1c8280e9f4440,0x3a5f0301d278940e,0x4bc090060e9e80c0,0x3a5e03c1d2f0820e,0x4be0e0000e9f4260,0x740b0041d3e88e0e,0x20e9e41c0041d3,0x4c1d358920e97c1b,0x3a5f1941d278401,0x341d278300e93c5f,0x720e97c0d074be0,0x7c5d074be1f03a5f,0x4b63603a4f02c1d2,0x3a5b0541d2d8440e,0x5cd17806e692c1b0,0xa121cc010942437,0xbe2d80a121ec230,0x6c01008243782212,0x46121ec2b008243,0x10d600046121cc00,0x423090f6008461,0x58487b01023090f6,0x2f802098486f0005,0x21bc0c090be09848,0x368541217c010a82,0x1000243e80200048,0x1217c15000243d80,0x437808008486f040,0x1b00424358160084,0x21217c1b004243d8,0x5f090b6328485b03,0x60c0485b06024258,0x1ccbe02056121e,0x22a13c15000733d8,0x21509e028a85f01,0x6000a84f00c54258,0x4f00454278002a17,0x4279f82a13c04150,0x497d58024be5f8a,0x24ee670125f284,0x7e00828024ce0285,0x6128125f03828024,0x5024f60100a049d,0x27708c05024ee030,0x1402812750280502,0x4093b806028127b0,0x5c5e014093d82402,0xa0497c04014093,0x14093b8380281277,0x1dc4f014093d8400,0x78220497c0404409,0x6402024de3f8125,0x10126f01802024d6,0x3781401012770380,0x6008093782801012,0x499c03008093588,0x407804049bc12008,0x2024fc07804049b,0x27703c02024ec078,0x20010126f0000202,0x93782001012770,0x3c3f008093780201,0x4049bc8b008093,0x24d622804049dc45,0x17802024d6148040,0x1002024ce]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := n30_g6 (decHints n30_P 2533 [0x55cf5df85fc893df,0x55885176df666df5,0xa11276dfdf5df558,0xe122e19ce1311a11,0x2b2a88ddb1e25e31,0x9928222522121ac1,0x1e2a1f11ac222bc2,0xbca411f5d8f2e2bc,0xd5d12a814f80db12,0x332e13bb361df18d,0xc11dc22ac234d939,0xbbb1e1ec16d311e,0x332b351b332b207f,0xaab1dfeb1df1e1df,0x822236c1df34d32b,0xaf2d1dfb1f6d316b,0xd1df2e1df1ec1a39,0x12214d12b39c1df3,0xe2121462df262df2,0x1e29222310f921b1,0x2bc22cc111d222bc,0xb2232123122fd7d2,0x1f93221212212213,0x32332332932288f8,0xfd291f8f3f811132,0x3931e13b3b1131e2,0xf1d1131133392233,0xf22e127d12edac71,0x4e122e13116d1180,0x211e232e12e321e3,0x19393313319196e1,0xe2925e91111e9313,0x17b862df1e131e91,0x80f2dd21d3193931,0xdf1e13ec2e1ec111,0x93931e1962df1962,0x3111aa1e12e23133,0x962df2e1b62df211,0x9392233311962df1,0x1fe1aa3e12e23133,0x11e929921e9a11a0,0x122e137e1211e219,0x32e15e33e1b62df1,0xb0b27b0b5e1211e2,0x1b2132ca3df35d20,0xfab3df413b18891f,0xb1fed2a244b3dfaa,0xcca2e34df054df1b,0x32b32b221e3bb0b3,0xba37b0b30b32aa3,0x2212b1d2a8baf9b3,0x2832282222b5df82,0x2281181e2fd2e283,0x33b83b5df2288282,0xa5df1b09b111227d,0xf33ec5df81dc2a84,0xf1cfc5df800f2280,0x5df2c6df218832f3,0x51c3c6dfa2a1f89e,0x1a271f3b151266df,0xdf1e2de6df1e200f,0xb22b1e2aa1b22ee6,0xb3b333220b0b1e22,0xb332b32b23aa333,0x3df1b430b3332f6f,0x44424442b44484a3,0xfaaf098f84441b3d,0xbfe3df8da3dffa3d,0x90f98f33d3df2023,0x444a64df824df411,0xbb64df1b441b1e48,0x444dfa44df934df9,0x1b44e76df5023b81,0x1a6df44842b2443c,0xf84441bda6df444,0x103142f010101779,0x8e4f545400100030,0x2020020880800084,0x2f0204130f10b002,0x2386a1df4551413,0x740df36b33e1df10,0x16b34e1df01740df,0xe3131e11e35e124e,0x31116b111e21e11,0xf3ac2df30393398b,0x3300081e03008c2d,0x2df3223380003803,0x32852f383282e3ff,0x3b03df2e3232321e,0x233823222e3a03df,0x3df42442281e2333,0x40102e2884e248c2,0x45b3df01018da3df,0xdf0b13f3df810081,0xdf14f3df110233d3,0x1301105d3df1d3,0x1230010306d3df1,0xdf6f3df085f3df10,0xdfaf3df7f3df16d3,0x3131000cd3df1bd3,0x6f3df17f3df12e01,0x924df80100100033,0x64df881100224488,0x32b4df233933980d,0x1e30333435323243,0x323293233223300,0x43505df320377700,0x232e038000320300,0x33d25df352e32323,0x3740df3332333223,0x5320377700032323,0x300031e032030043,0xf02885df45002300,0x4bb5df41eb5df1e4,0x2f76f18d5df58100,0x1700130276f0f4f5,0xf1113338300fd5df,0x1001230010b008f4,0x3e02036b13110001,0x1410077010142f01,0xdf11012e026b3330,0x312004056df41256,0x956df10007700131,0xf1e0100223330141,0x6df8558810100032,0x776df1100228876,0x576df151f56df58,0x6df510076f010080,0x1001577011010116,0x7700131311e0330,0xb22e011303004151,0x8a6df407700821b1,0x312e088022020048,0x419b6df107700131,0xe12e018000130300,0x2e10010003e10108,0xe102021e32331e03,0x12e01e11e012e01,0xf23341df9e01e31e,0xd0df05a8fb2f1020,0x6f1e05005050025b,0x86af8631f67108f0,0x20f002365f1cf067,0xbb7f7294f8f5b10,0x482df6682dfc82df,0xd82df02a7f529576,0x262000202182df22,0xff1f00524b1e0606,0x22e82df0200c1,0x13024b11e029f2,0x750f82df00c1fa7f,0x75b092df1f1f290b,0xdf6392df492df156,0xfa8f401012971292,0xf07646b3df06067b,0x65f235b5df764f8,0x2267296b5df24f41,0x234b31e2002255df,0x2f00249f112e24b3,0x1fa7f0027bf59f20,0xf113465df765df0c,0x5df80427b5df42f1,0xb5df6049f624b497,0x420f06785a5df468,0x159f24f2cf165f50,0x4b4b32021e022010,0x2cf4010102303222,0x30039f002f004b2f,0x773176876df21062,0x610b002533377157,0x6df396df22215776,0x2696df496df22289,0xb772200661e2772,0x177720012313210b,0xb3230022213b6df2,0x202010232323224,0xf7773175f0b95f0b,0x3113223337714b6d,0x10b77f2f0b010266,0x210b70b1cf05b0b1,0xdf1172b34208046,0x80427b5df40c7ff5,0x60df12b4cf4975df,0xf1b60df10ebf34f5,0x2332860df960df85,0x2e04220200077004,0xf1185f9bf55131f1,0xc60df2e34141370d,0x75b1170df0085f23,0x772e1008e133e177,0xe32331e032e10017,0xdf041270df102021,0x23242343445cff60,0x1e01047770004240,0xdf80418b5df10004,0xd60df11417234475,0x2e32e010031f60df,0x177700010130322,0xdf00485f470df41,0x2d042e3114410f6,0x2e31114141117171,0x17171860df402d04,0xe32e60df3314142e,0xf0170df960df5cf2,0xbf1175b717111085,0xdf148cf350bcf50c,0x53531b356b52b5b0,0x9f33553341133f0f,0x41df69f422bbb336,0x8af14e90df35b4f7,0x70df05f0b122ffcf,0x805404b941df57fd,0xf52e464f4c0f2004,0x41b4423f8af4870d,0xf6cf35ce0dfa41df,0x41df62f26b281b62,0x15045046f0e7f40b,0x41df770dfe1f1504,0xdf0046f1484e7f5e,0xf041921df66f8531,0x5caf415b41dfe41d,0xdf31114114bbf30b,0x7cf343433386f461,0xf180df6e1df331e1,0xdf18af0b7e1df69,0x1de1df03f5483f48,0x1153155111ee1df5,0x333d7f43180df331,0x3494f6e30f1dfdaf,0x131f1df33d7f3334,0xf5bbf594f7cf5134,0x7f53350b544f2f1d,0xf394fe70df533558,0xd90df35bb1df3f1d,0xb3e34f1df0b330b3,0xb33f330b30b97f0,0x67f0c1df0b7f1df3,0x1df03f1179f72f34,0xf9f1df0a0df87f8f,0xf5c1dfaf1dffbf97,0xf514280df314c90d,0xdf7c1dfbf1df480d,0x10b102df002dfff1,0xdf5535111602df5,0x702df513331e140a,0x1e145341117c1df1,0xe140b341110b1333,0x3331]) (by decide +kernel)
def n30_d6_1 := decStates n30_I wBank 10 192 [0x7002024ee010124f,0x126b13c02024d60,0x1844010127b08802,0x80937044010127,0x30127b0640927898,0x3d08c070127e0700,0x105c093f00607012,0xb0125e05c092f00,0x2024fa0a014049f4,0x49f47d024be0081,0x600828049bc00050,0x5f030092f8180493,0x13d0dc0493ca5024,0x1c00c093d8240181,0x6078125e104092f0,0x5e210092f8da0497,0x13ea2e0497c26024,0x1c000093b8020001,0x6530125f040092f8,0x490249e0d802049e,0x6228125f124092f8,0x7b10c092f94e0497,0x6328124f0705e024,0x55010093b8300493,0x60497c1c010093b8,0x39024be068125f2d,0x61f0125f564092f8,0x5f154092f91c0497,0x13d8380497c0b024,0x5b088092d8382781,0x32f8360496c15024,0x4493c05224be5bd2,0x224fa001125f008,0x5017c3e224be0e00,0x280be011404f014,0x742305b004a02780,0x70ed182f81a8c17c,0x7387e3639c5fa507,0x70528c96c10464be,0x17c04560be262325,0x680c011427b01295,0x17410284be001425,0x3c7e01b9e5b040a1,0xbe990fc034c8b6e,0x1c5f034ce2f80867,0x5862f8094b17c3b3,0x3ee80fccf740be06,0x400014283a820ad1,0xa141dc04014283b,0xbe1d80a141dc0d0,0x5c0e008283f02214,0x1c141f800008283,0x20ee0401c141f804,0x1f40c0a0be000181,0x800141d40100028,0xa0ee0f000141dc0,0x417c100a0be04000,0xa0ba038505f0fc2,0x417c08010283380e,0x228be210505e0342,0x31147a0088a2f822,0x228fc031145a0100,0x6ab65fa5c7e0201c,0x36982f9caad96c0,0x304a5f01802094f6,0x5c252f00c1296c0,0x814129f431094b6,0x28252e8141297c0,0x68261295c13094be,0xc252d8000604a7,0x701e1297c12094be,0x17476094bc0784a5,0x14ba0804a5d00025,0x4a5b114252f80e1,0x6c252f9ba1296c29,0x1a1293c2b094be0,0x4a5f0ec252f84a3f,0x425278961297c380,0x2e1296c0b094ae1d,0x41b094b61104a5b2,0x3ce384a5e114252e,0x23f0d4252f098129,0x3f3c47e241e25da6,0x7014be7e80a5fa68,0x29ec5b134053d8f,0x605004029dc06008,0x6014f209004029d,0x27900c06014f4050,0x80300a7b0000601,0x53d81a0300a7b0,0x7808018053d87603,0x4ea7480a5d160052,0x1023014ee0004602,0xa7703423014ee0,0x14be3780a570ec23,0xa5fa6c052fb0e0,0xc8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_1 : LevelN true n30_T 6 n30_d6_1 := n30_g6 (decHints n30_P 2454 [0xe14534111902df51,0xcaf10b1c02df3331,0xe1444f34111d02df,0x551e4e02df543331,0x355bf02df54451e1,0x12df0b1141d90df,0x31411fbf0b0b31e1,0x355333612df53133,0xff1df13131514e35,0x11d02df111bf1df1,0xb3333e1441702df1,0x38012023b162df04,0x329333d2df3390,0x80df1e3443e3bb38,0xb5f326b33603df31,0x332b333832323833,0xf33b80df2e30b323,0x448424241b43280d,0x41b50f44424442b4,0x1120473df1072f1e,0x8af120883df10f7f,0xdf0015c3df0480df,0xef3df770df1270c3,0xf41200103f132001,0xb441b111e484a24d,0x344dfb44dfe64df1,0x74df322b82812a41,0x933113454f342e3a,0x34aa329332f4df33,0x477f3e3437a4df32,0xfd7f343362f44333,0x833c5fcd4df53f4d,0x4329377739800323,0x3237b33433344333,0x23332b333725df32,0xf54f33327f3330b3,0x135333c90df05f67,0x2a3b16cf22b282a8,0x3298c3c5f2023b,0x34329377739c35df,0x341e343e1f434433,0x5dfb75df01575006,0xf2080113f55dfd6,0xf86a5df80eb5df1c,0x800141795dff95d,0xc5df001416df4278,0x816df400241b5f3d,0xf441ba5f1b4421e4,0x418f320426df1113,0x16df0015e5df0411,0x6df60141d70df20c,0x16e5df023b15772,0x6df0377f20546dfa,0x151177712e5df1b4,0x13131e141453314,0xb1211777113e5df0,0x44141417f33141f,0xdf686df566df5050,0xb0b500b123f50a46,0x976df52b151f7fd,0xb46df786df0b1552,0xdf001208e5df0150,0x15100b5886df1d76,0x131786df5d76df50,0x41777114e5df0013,0x157f4331141d86df,0x8004241b41411141,0xb4440a6df4477744,0x1313179f1e41bf,0x1417b6df41777118,0x6f151db141114331,0x5334151092f15514,0xeb5df133e1510023,0x96f15f1102388041,0x5051f41df6000e0f,0xdf55341114101517,0x5115b31e177757a0,0x5f1172b320804121,0x3012e010031089f3,0x55177700101306b,0xf5000221e01089f0,0xdb0077250150946d,0x45df319c5df745df,0x6776252aa5186df8,0x20b0807025711755,0x715516776082aa,0xa5df2645df808087,0x2523599933a95df2,0x511846df15ac5df5,0x3cb35853b5235311,0x5b3885566df33353,0x971dfa71df671df3,0x5df0000cf023b04b,0xb96f050001c5df45,0xc5df93f800500523,0xdf555695df0a5df3,0xcf50b2e55c5df195,0x525775aaa5755000,0x2225225ad4df1155,0x75a25775aa575525,0x225220b11555aa57,0x5775aaa37cb15525,0x73599f3311511800,0x7775a8005775aaa3,0xdf976df311511aa1,0x5df2c6df3bdb37c5,0xaa221b0db2abfa6c,0x20051551677621b2,0x1a5df3b325df282e,0x55001b54405595df,0xb351b2521bf5f525,0xa1b1b3035535f5fd,0xf81dfad3a1be5f52,0x6b521b69f22b2a9f,0xa350fc2fe5f23432,0x9b25c2f212f47f23,0x3b1b20e1b11b381b,0x2383002882225323,0x32e288828582e283,0xb31b128231b2881b,0x32a0e1b01b5522a1,0x50f5df51b51b51b5,0x53558292b12f32a8,0x11333133185fe5df,0x83c8f3335336bf33,0xe3c2f2e351b34335,0xc5df4c6dff0f31b3,0x443b4255f5f35307,0xba0322e42aa21b42,0x5aa13d2fa4f231b1,0x11a3313353f32b23,0x53f4334d2f243434,0x2331e24636344334,0xe343434342a3a324,0x453f334233242242,0x620023aa3a4f244a,0x3222e30031aa1677,0x50425186dffb5df3,0x55b86df00946df0,0x571df35b300b6766,0xf9c0df871dfb71df,0x62a799789ca2f8d1,0xaa82778999875677,0xc855db81c888228a,0x8388b33df8882f8a,0xb8c03df823882b2b,0xdf5580bac0df2e80,0x5558522599955c63,0x2023b604df55850b,0xfac0dfdc0df183df,0x21b804dfb8f5545,0x4e5a04df673df582,0x4df8af582f558a3f,0x53b3df49a3df1b42,0x8624df2a3df8b8f8,0xb80b3e8b8f80b4e,0x4fb34dff34df0a8f,0xa5566556f4df5567,0xe585db55585225aa,0x3b85942a1c1e5881,0x5a2f5d1f532b2335,0x553325df53be15df,0x5ccf50b55523552b,0x552b55585a850b2e,0xe5182e5850b55525,0x3e585858858860f2,0x53331e5850b2e5a8,0x206df55185135df8,0xf5dfdf5df5551155,0xb55585558588588c,0x2599955203c5df23,0x5f50b555055b3f52,0x5755852259993e52,0xdf17712355850b55,0x56df67290bb2f456,0x6df1e5855585f0b5,0x25aaa1e585adb558,0xdb55566577756852,0x1a86df235df35585,0x29776df1023276df,0xdf2e58555876df67,0x581e5885176df376,0x1e585586df0b5a1e,0x655852b855ec6df8,0xb53cb31e5850b555,0xb5552552a5df52b2,0x34c3820b555d1f50,0x96df996df8882b28,0x45f2e80b8cb6df8a,0x4c5df555b2f0b80b,0x5559c50b2e55c5df,0x5ec6df559852850b,0x52855585db555995,0x55599555d6df5598,0x894f6df1e85585db,0xb81c89988007df6b,0x5aaa551e8dc0df8d,0x7755566577562522,0x22233382555225db,0x1182211222b28128,0xaa552e285e29e5df,0x5556657775625225,0x42aa3e522522dbaa,0x5db6650065777060,0x4140d8f10004000,0xdf3010800af7164f,0x7a1df0802804b871,0x526b822833208028,0xdf82f00742df0d9f,0x57404f21b4050442,0x1500046556770090,0x555053e050e42df1,0x52df800a2e045e9f,0xbc1b24440044542,0x881252df28162df0,0x108f52df1db1828,0x565562529950804f,0x22525552250b1155,0x664666556b556b55,0x500522542540b500,0x4000450582df5000,0x5582df5055040054,0x404520b566445550,0x17105584f2550050,0xb1010507ed0df50b,0x50]) (by decide +kernel)
def n30_d6_2 := decStates n30_I wBank 10 192 [0x5c052f0060700a7a,0xa5e00016014f80,0x34053c8620296c16,0xa7d0b4052d8001,0x28060500a790b80a,0x28053e8000500a7,0x29dc04028053b802,0x1d814029dc0d0280,0x2014fa04014029dc,0x5d0340a014fa2481,0x21d814029f40a014,0xa014ea40814029f,0x60295c13014be040,0x14014fa3e80a5d04,0x40297c32014ba000,0x2e014ba1700a570b,0x297c00030053e8,0x68014f2ae00a5f03,0x20297c68014ba018,0x2f014e63700a5f74,0x2029ec2f014ae018,0x53d0b20297c0316,0x1200c0539024018,0x6029e46d00c053d,0x4f602006029ec000,0x6c03014f60680602,0xa730f403014f61,0x706e0180a7906803,0x12014ea2080a5,0x100a7701012014ee,0x3b8760900a770341,0x603c052f0100900a,0x2b04c0297876014b,0x29f54f014bc1300a,0x3ed380297c0018c0,0x5000052e81a0000a,0xa7d0ec00014f,0x53a8700000a7d078,0x20000053a8380000,0x297415000053c8,0x63014ba2380a5f04,0x25300a5d330052e9,0x48014ba1c002029f,0x62480a5f01c052e8,0x7b384052f8a40295,0x61480a5b12c5c014,0x4b3a0053dba40297,0x20296c203a005398,0x5398961980a7b37,0x25f178052d840198,0x527aba0297c5f01,0x297c18014be0c0,0x53b8380200a7701,0x408010053b840020,0x2e2000a5f32c052b,0x25f200052f880029,0x52f96a0297c6201,0x40297c0d014beaf0,0x1d014bee980a5f16,0x6ea00a5f33c052fd,0x5f238052f87c0297,0x52fd3c0297c6c014,0x297ea0014bf4f80,0x3014bee080a5f2c4,0x6f00a5f334052f87,0x70f4052f9020297c,0x2f83c0297cb6014b,0x295dbf014be7200a,0x14ae2800a571100,0x29dc1c034053b8ae,0x2b8340295c200340,0x70ec1c014ee0580a,0x1d840029dc70014a,0x325c052d89e0296c,0x2d82a0296c22014b,0x29743a014ba0d80a,0x14ba7300a5d2d00,0x300a5d0dc052e88a,0x3047e10800029f0c,0x54bf508fc3a304ba,0x100eb17dd51f96ae,0x3f510fcfd1fbac3f,0x26f57c112f89a089,0x3e010225f0100204,0x404018113d80c089,0x3e2b0225d018112d,0x25f08c112fac0089,0x3a0201c089f45b04,0x25f138112f81c089,0x112f99408974ca04,0x897c0a044ba050,0x46044fa0a0225d05,0x60897c46044ba020,0x112d808018227b00,0x40897d61044be018,0x2a044ba318225f04,0x6008225d000112e8,0x2c40897]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_2 : LevelN true n30_T 6 n30_d6_2 := n30_g6 (decHints n30_P 2740 [0xf33800089229ab08,0xe08222084e02cc2d,0x3822322328222381,0x2422281e283e20b3,0x2441b41bf13df842,0x42441e244463f1e4,0xd23df8f23df82224,0x56556228242243e2,0x55250b1150025299,0x63df545645500552,0x299560464455e453,0x4425a63df1150044,0xdf25008040045250,0x55a73df50055d04,0x81b5445500520,0x244004020d73df8,0x3df45014df4b0f40,0x8114df455021b18,0xf8808d73df214df8,0x83df614df408314d,0xff73df5714df0807,0x14df4455021b983d,0xf500a14df0554058,0xa3fb14df450540a3,0xdf5d83dfc14df405,0xf555773df5454e83,0xdf05005193df093d,0x724df4404f551e0,0x4220b8443a3df844,0x3e0df881b1b00040,0x2c3df50077048,0x53b0770df500054,0xce3df1153e02335,0xe200080040040054,0x14df8314df82e081,0x5008002008000222,0xb14df5005005251b,0xf5d9f54800814df5,0x59db34df9b05870d,0x6540050b544df010,0xf555225556556566,0x552552552252674d,0x5625554666555252,0x545220874df50065,0xb135450200522542,0x5566558508050b33,0x555084df525225,0x22526f5525050555,0xa84df566442555,0x11556b2550050404,0x28fc84df129b84df,0x95596b50b10b1152,0xca4df33555443b25,0x2543f4252003e505,0x2525255562f555f4,0xc4f51af5243f223b,0x2525225225025225,0x525a22e56e202022,0x5055b4df56b4df55,0xa21e521e5252001e,0xdbf1b5440c4df555,0x524543f421b1b1e5,0xdb55fcd4df4b4df3,0xc4f5510c4df5b4df,0x4df1afdb156b4df3,0xdf1158d4df12967f,0x556226fd4fe9f9d4,0xdf56650625225556,0x28f2e5d0f2525dd4,0x5656550055025222,0xed4df500252255,0x2005d4f55d0f5525,0x422292250055525,0x5df3380020277700,0x81e040022022060,0x454515df842480,0x84421b4443f42440,0x28c4f8515df2855f,0x5238552715df1af8,0x250b335553553252,0x5252505f1e525552,0x52250b5235df4e52,0x7700042529555255,0x5445df335002057,0x51e0e2f40002552,0x25255e1f5a0f052e,0xf50f0df523e0e2f0,0xe01e21e022e0fe0d,0x777000425251e028,0x45df5845df500205,0x5db2a2e040052057,0x454454460f500a00,0xf5485df160f11e04,0xdf0b0f16f63f585d,0x20528041e02585,0x44a85df55053e085,0x500044000e2f0205,0xf41bb85df8007000,0x441b441b44af0d,0xb2e545a8000416f,0x504005508545885,0xb5df500654646a60,0x5551e01e4544544f,0x227c5df55545a202,0x7a70550254525225,0x2059c5df50057704,0x2ad5df0b12e04005,0xe23338230f3e0df0,0xf118221221241111,0x3352242245e29e5d,0x11e51551841a1058,0x8588cf5dfdf5df51,0xc16df55508545858,0x8500280ba16df0b1,0xf115600600042995,0x55055e040552626d,0x9950af00050b1411,0x250b115556556252,0x5005700055525552,0x5053e02022566000,0x56556252995ed0df,0x55525552250b1155,0x506f84f06b6986df,0xe02026b525566550,0x9500bd0df052e052,0x6df1155564464429,0x6554254445225a4,0x23321e0406020004,0xb1756df0b077004,0x432f02223b022000,0xd0df8bf0200021e0,0xf0280b110b0b1155,0x11d76dfdcf520032,0x4499fcf0b0b10a0f,0x6df1e05225115566,0x8811066df84440e7,0x17004000421e022,0x4000585df55160f4,0x5086dfa15db01774,0x6df596f55db51a53,0x601450bb76df11d7,0x5db51651515286df,0x151523db61515175,0x52f66dfa1523dba,0x15db710156b86df5,0xdf15076df71064db,0x66df1476df115866,0x62c2980576df1159,0x9f676df115a66df1,0x3b115b66df156b2e,0x15b0f0105c66df18,0x5e66df10105d66df,0x855115a100185017,0x6556259900500552,0x5255252251166006,0x299508f550055005,0x386df11500600605,0xa85df5db2e055205,0x55505fe0df5386df,0x6df5660066556252,0x55250050252248,0x5a5005856b550055,0x55285586df0b55,0xb56600666251005,0xf0df10050055225,0x770042b332b05,0x6b6b02686df11b4f,0x4858522fe7f2e04,0x50b5a86df5000770,0x70042b3352e04580,0x456b050b1150007,0x700421b1b257f52e,0x9a6df8ba6df80007,0x81e040022021b0,0xb118000770042332,0x21e081e042202800,0x6df118d4e009f233,0x5252e0422022c,0x51e04052054c6df5,0x55c6df50066051b,0x50b5001c5df0504,0x525d70df52e0452,0x52058c6df5006065,0x56650055e0400,0x4500500052050b5,0x1b4ad6df848a482e,0x441b9d2e4af0df44,0x776052e02aa5441b,0x2e055205db115006,0x4e0e8f23325df0df,0xe8f22022c6df118d,0xaa5bf0dfef0df4e0,0x1500677605666002,0xaa2043e055205db1,0xdb11570076776042,0x76442aa2441e0408,0x441e2db115100167,0x1df000222aa222,0xe2dbaa5100167764,0x776442aa52e2d8f1,0x61e425db00560066,0x4464674644467644,0x631df36f85001584,0x67997821df231df8,0x4d2f804473f44677,0x83001442aa279974,0x4dd88844873fdb00,0x684646668601df84,0x480b2e4321df8444,0x58f4407557ecf442,0x38f4404471174ecf,0xe488a8a81b1ba4f8,0x888e01df21f880b1,0xfe21df47645d8e5f,0x4df4911df124df37,0x40b41b0b2e41b432,0x44a11df840724df,0x1b0b2e41b4a3f508,0xb40f80d64df401f4,0x81e42af0b0011330,0x84403601df611df8,0xb81e4888aa84aaa,0x67762a688f4df688,0xd11dff21df8731df,0x4df38221df73f21f,0xf94df61b1b38f03b,0x11b1b228aaa8268,0x121df873fdb10515,0xdf1e8c11df021df8,0xdf81b1b8f11dfe01,0xf442383b1443b611,0x4880b8123354f11d,0x9f4441b56f41b44a,0x844a080b45af1e4f,0x11df41b4460f5440,0xe4e31df441b441b0,0x81141a0833440b4,0xf31df42e83cf2e81,0x5f0b0b85af488484,0xaf8931df901df806,4]) (by decide +kernel)
def n30_d6_3 := decStates n30_I wBank 10 192 [0x7ea3044be2e0225f,0x4bf520225f0cc112,0x226f010112f85608,0x100202277020040,0x7c0d044be200225f,0x4be0e0225f154112,0x223f080112f9d408,0x44b044be1c0225f0,0x7e158225d020112f,0x3f97c041fcbf528,0x530191a2d8fe3f07,0x74686e8d0fc06468,0x2987e2bbae5775c7,0x607e01bb05ba9c7f,0x4b6082c65faa07ee,0x6c2b0084d3d844b1,0x182697c0108c4d3,0x404d2f8020009a7d,0x9a5f06c01134f60,0x7c4d2d8ca2696c0d,0x302696c18134962,0x7c182e09eb02be5b,0x401208bf548fcb81,0x68b16c1b004823d,0x45f6307e00a2c5f0,0x2279b60117cd200,0x20115c19008be0c8,0x23f01e298047b06,0x40f14c023d01e298,0x14030047b14c022d,0x23d028030047b0,0x680f018023f00603,0xc011ec0f018023,0x8f60800c011ec00,0x11406008f60080c0,0x30047b01006008d6,0x2f038030047b0100,0x116cc0008b62c004,0x3d89c2b0047b2180,0x7158023f0062b004,0x11f829158023d81,0x23d9d20117c4c158,0x5f408022f8528100,0x23bd540117d1b008,0x5f1bc022b8001180,0x6079a8011f883008,0x46038023f1a80117,0x4011e803038023f0,0x760781c011f80303,0xe008de1481c011,0x45f0880e008f602,0x22f82e01178170,0x2c011f816008be95,0x4022f82c01178000,0x5a011ec31008b633,0x23e85a0116c000,0x7803028023d82805,0x14011dc0f028023,0x8f600814011f400,0x1dc0a008be148140,0x1014011ec0802802,0x8be26014011f82,0x68045f04c022b826,0x8fa01828011ec7,0x117cc2008be00028,0x8be190045d0c80,0x117c0f434023f0c0,0x8f6528045f4340,0x11cc68008be018d0,0x2f85e0115c030bc0,0x11f8d0008be87004,0x3f3b20117c0f7640,0x1118023d81e23004,0x11ec04118023785,0x22f9380117c22118,0x117d0f008bf5580,0x23d01e3d8047b530,0x7a1ec022d81e3d80,0x6018047a04803008,0x23d800018047b03,0x40100c023d820018,0x6011ec4500c023d,0xd615806011ec370,0x1003008f60200601,0x45b06803008e60,0x4022f86c0116cba,0x1fe0117c41008bc2,0x48023b81e090047e,0x1ec29048023d8000,0x481e011ec2204802,0x8f60201e011bc2,0x60000f008fc1101e,0x78047e0400f008f,0x23d122078047e114,0x2c03c023f0520780,0x6011b82b03c023f5,0x23f01e011780403,0x4b03c023f070078,0x1e011e80803c023b,0x4022fb6001178220,0x76008be36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_3 : LevelN true n30_T 6 n30_d6_3 := n30_g6 (decHints n30_P 2770 [0x8848678a31df6006,0x806006a01dfe21df,0x68f0b8c31df801df,0x2da21df4446784af,0x402d48f48356df76,0xdf0e0b1401df4154,0x80b4850444810501,0xf841776174810414,0x485bf1771067411d,0x776442aa2511df84,0x1e41e8db00510016,0xdf775670b8db00b8,0xf10851711df84476,0x468811df801f576d,0x1df4221df4831df6,0xd5f0b4441cf3e442,0x6677646652aa544,0x510225525db77560,0x82aa25410c41df,0xdfdb005100167764,0x70075544941dfa41,0x9031130007709aa9,0x1e01e31e032e91e0,0x99e09001e31e01e9,0x607709aa91e0931e,0xe01e909311300677,0x2e01e35e01e91e35,0x5aaa339e01e91e09,0x1166177756877523,0x523599933113115,0x1166100056b95df0,0x7703aa311153115,0x11e03302e1006776,0x7568aa5225aaa551,0x655685db55566577,0x15002665225aaa55,0x52520055007d4df1,0x677606604aa5005,0xaa31e052050b1150,0x331130067761e03,0x3f0035df8331e033,0x2b311cb311d95dfb,0x1846df510c5df001,0x851df72946733115,0x9c9f7564692df7af,0x621300764406062,0xdf26238041416706,0x31764646fb5df5c6,0x6df117711d86df51,0x61c9f002533311c8,0x2424242e74214776,0x23132178f4770066,0x77421ea6df414001,0x32343224b3230027,0xaf951df402040102,0x17b6dffa6df13143,0x11322333122e1771,0xaf11477440102663,0x2331e731792df417,0x220b33b30b214114,0xb7775b1995df000b,0x5ba51dffb0b44210,0xb43af5b0b5b0b0b,0x68665225aaa5540b,0x445b544556657775,0x1500677606602aa5,0x8046151e0520541,0xb51df45572bf51df,0xdf52b061df804148,0xaaa456556b9f4e51,0xd4df115772665224,0x1500452420055776,0x84aa2455723b8041,0x7475417716776466,0xe1df3a444261df47,0x1361df43112e1df1,0x14114e1df3e1df30,0x1f1df53612df3551,0xf1df5002df52f1df,0x2df154e02df4518,0xf540b115761df116,0xf3f1df315daf461d,0x10b41e15b411f02d,0xf0b4f1df30b2e311,0xf10b19f1df0b102d,0x1861df10b1e1012d,0x1cbcb23313310b1e,0xfe71df522b2b2335,0xccf0ecb472df432d,0x32dfd61df632df22,0xf4dcb55732dfa6f8,0x333fe70dfd61dfa6,0x1f2270f3cb3cb293,0xcb554433932df00d,0x1ba42df04b34344d,0xf023089b003082f2,0xfa71df371df3642d,0xf15677599937771d,0xd42df0056611f42d,0x141e1355b3131411,0x21132b2b3a233511,0x270f3472df3e71df,0x33052df22a2fa332,0x1151370f152dfc3f,0xdf21b04b37cf3c3f,0xdf171df35b308b52,0x80052df8932df572,0x5b380400823030cf,0x1dfb71df6d071df3,0x71df809c23b04b27,0x445433a33c3f1b4f,0xb53f31152df34333,0x2df023b04b331ec1,0x99333971df300875,0xb156072df5252359,0x1510b31151166112,0x3735b99933111511,0x2225f23c71df9993,0x16c1e136c11372df,0xe71df99933735b13,0xf4b4b9c0df472df3,0x311e3f71df33572d,0x772df72333f71df3,0x5271a1df8a1df296,0x525b6f3296872df7,0x2b1df5d1df22b92b,0xb55b1df37295b525,0x276b1df395c25c54,0x2295b52560052905,0x3b1df3b72dfa72df,0xf36b72df82297025,0x7608029800514b1d,0x21b12b1df325b24b,0x6b82df5531131205,0x3df1131e15146615,0x43df381df2021be3,0x23b8481df22b3b1,0xdf12023b08581df2,0x5b900994d2df0f33,0xdf8f91df0091df5b,0x81df900581df8043,0xdf99f5d2df3c2dfe,0xbbeaf33800829981,0xa1df381df335bb6f,0xb81df781dfc81dff,0x53180df3eaf881df,0x81df522ba25143df,0x81df02925243df59,0xbcb05343df0eafa9,0x2332251b0d81df92,0x1df491df35b1132b,0x220b8443df80b207,0x3230b0e2b0b38228,0xdf181dffaf30b0b3,0xa833280df30b961,0x22a1b3791df22b28,0x991df5b122b21b1b,0x428823df21b171df,0x1df2891dfe91df32,0x822681df1bab1b0a,0x1df42b4d91df2822,0xdf4450fc91df22a9,0xf4c91df4a61df281,0xdf343df143df8072,0x73df156f91df3243,0x52359993366110,0x21b2411153115118,0x6891df35b55763df,0x999336610f63df15,0x4113114118005235,0x12023b50dc3df111,0x521b2b73dff54df5,0x551b064df3381df0,0x164df1200821b26b,0x4df480df5200523b,0x21b464df05524b36,0x64df3a1df0452005,0x764df2056b393df5,0xbe64df4b393df552,0xb412b3df48a3df1,0x40b0b880b0b4a3df,0xf0b271df4a1df114,0xb01964df6f8f0bb1,0xc3df059b01270523,0xca1df5ec3df0231f,0xf35209d3df23b503,0x3df02305d54df003,0x464df01c1df5171e,0xf5106e3df0052305,0x2352e3053e3df00b,0x310bf5152e100051,0x5064df764df01115,0x25114364df564df5,0xb1df22b474df2835,0x5b522b8228a0355c,0x852522b822830351,0xdfb6f355296774df,0x15b6005298525781,0x4df5235336615611,0xf3113111351515f7,0x84df52353311881d,0xf1131e1514661568,0x1b894df2421b594d,0x2b8994df15bad242,0x25994df522b283b2,0xf5a029254b5522ba,0x51b592bcb2b5a94d,0x2a3b3371df130232,0x22021b2a1b32023b,0xb34ba94df994df3b,0xdf55c71df5b3359c,0x33c94df525933af4,0x1df1e570f5d94df5,0xb15353535481df9a,0x94df52523599933c,0x981df31e1311511e,0x559f4df559111535,0x4336a4df52533329,0x33381df0b1df1e54,0x553d7f34345ba1df,0xf525a332355af4df,0xf5551b4df5330b4d,0x35581df1b1df5570,0x4df21b2bf4df3535,0x991df31cc1df558c,0x8e94dfcf4dfba1df,0xdf791df35500b4df,0x1df821b025231df4,0x4a1df53491df31dc,0x1df380523b2ef4df,0xf00505296ff4df58,0xb3c81dfec1dfac4d,0x5296105df1da1df5,0x6f5b1d1df1d4df77,0x1b554411a111e51c,0xdf31205df1144eaf,0x52353361561e11b4,0xdf3115661163c4df,0x35b81df311511ec1,0x3556313cb5551115,0x334f4df0052253cb,0x1dfcb535b55f4df5,0xcb355611353555d8,0x5ef4df5af4dfcb53,0x555205df511cf4df,0x51555e81dfcb515b,0xbb6f197299225851,0xdf8d05df87b1df25,0xf7775b98008222b1,0xb5bb6f4433295b1d,0x9253b534341a1df5,0xb94f522ba35b1972,0x54293ba1df324821,0x1cb33594592bcb33,0xf545331bc71df55b,0xb70f55b135cb53c3,0x25df26b55a25df1,0x5285db1df681df7b,0xdf425df125df41f5,0xb26b325df553b225,0xf22b7b535625df23,0xb0b57b081df59a1d,0x2b55125df5259337,0x2b3353570f50b533,0xf52522b970f25332,0xf51b5c60df0bb25d,0x25df5520b555225d,0xdf525a3350ba6f5c,0xb53323552b553325,0x5df36b3353570f50,0xdf533f25df32b9e2,0x3235c25df3535425,0x6b5cbcb51e3d61df,0x70f50b55525541f5,0x5252359a9330b555,0x1166112b156035df,0x2b28353011153115,0x5b122b258535a052,0x571df5]) (by decide +kernel)
def n30_d6_4 := decStates n30_I wBank 10 192 [0x7c84008be3b0045e,0xbe578045e2bc022,0x45f098022f04c01,0x23da9c011794e0,0x6c01000023e85639,0x117c29000023,0x23b8380000477,0x1ec08000023b8400,0x2800011ec2200002,0x8de14820011ec1,0x11dc10008be02020,0x11020011ec080400,0x711c022b88e0117c,0x2fb720117ce3008b,0x117ead008be66004,0x8dedd0045f2980,0x117c3f008be1c002,0x8ba240045f4700,0x38045f474022f890,0xe8022f80e011740,0x79160117cc4008be,0x17eaf008bf570045,0x8bf580045f2d002,0x47b144022f9cc0,0x7808228046f0a445,0x2045008ee228045,0x10045708845008f6,0xdc022f8840117c5,0x59220117c43008be,0xa4023da22148047,0x116c040a40235856,0x8b66e8045b0a40,0x70045b6d4022db68,0x17c022fa280117c5,0x798a0117c93008be,0x17c180089e888045,0x8de020044f31802,0xe004008de2a8080,0x45f02004008ce,0x188022f9000117c4,0x796a0117ce0008be,0x13d5e0089e880045,0x89e678044f03402,0x44f154022f87c0,0x6c02279620113c6c,0xae0115ccd0089e1,0x5c1a008ae1c80457,0xb6380045702c022,0x45b6d8022d89e01,0x23592e0116db70,0x47b088022d80811,0x1011004730e0220,0x741b008b60a8045b,0x260047e0e8022,0x30023f020260047e,0x1f829130023d08a2,0x2098011b82b13002,0x8fc11098011e80,0x70fc064f8b610800,0xfc0e4fcbf588fd3,0x545bacc7f590fd3f,0x25bad07e550fc032,0xd2f8064696c0623,0x4697c01234be001,0x5b2347e3111a5f01,0x22f8065116c4e288,0x5116c5c288b60094,0x736c7e021b65f0cc,0x64be020324fad47,0x495c080101937808,0x13c191f8322f0101,0x5c7e3d0323702019,0xfc5b05c7e2d0020,0x607a2f0303d13801,0xb0d27a1e87c0,0x3c001a4b60b0d25a,0x47e0c0ea5f060752,0x74800fc5f400be3a,0xf14cb40185ec91,0x5b2dbb43e195da2f,0x62c00c5a76c7e033,0x105c063d0de0316,0xb00c7a05c062d0,0xa018f20b00c5a00,0x47b0200a018f6008,0x720980c5b0041301,0x14018f600028031,0x18031ec32018b202,0x62d8180317c000,0x6031e89c018b406,0xf400806031e8000,0x6c0f018b40200603,0x20000c7d0a8062,0x20000c79]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_4 : LevelN true n30_T 6 n30_d6_4 := n30_g6 (decHints n30_P 3759 [0xb55585252255a835,0xe61df50b55525552,0x552023b35350b555,0xdf55b120253b535a,0xf0052255a3b35671,0x50b5552550005593,0x9591360b555f61df,0x55333935b5119729,0x577759b35df00522,0xdf55b355b5443329,0x31a634345b1e5fb1,0xa3335b55b1372335,0x7753645df0052255,0x934345b544332357,0xf88a1dfb45df7602,0xe65df050d5dff15d,0xd16df24b513855df,0xb1fc1dfa91df3055,0x5bad32005f16df21,0x524b7a1df8200281,0xdf025df1fb1df320,0xbf1d3fc91df30675,0x205026df6bfc6df0,0xb55bd91dfcb675df,0x775df008126df6b1,0xd6df1e91df6d1df,0x5df2a5df552125df,0xdf88395df225df39,0xdfb3f2a5df550325,0x1f1d6df83a5df425,0xf21b3a5dfb3f5504,0xb0b24115b20426d,0xb00ab5df0b22,0xdf771dfca1df440b,0x52729112a1df4c1,0x507291691df36005,0xb32a21b60c5df558,0x30a2815bad22b551,0x270520062822b558,0xc5df70580062b85b,0x5df36a1df108023a,0x85e5df80c16df572,0x40052910b14e5df,0xb025231391df3608,0xe315b30b12b82281,0x1df1822823ab1df2,0xfaf319af3e12b19c,0x231119af1ac1df31,0x825df35b17808005,0x853f5df500f16df5,0x515b291df31de5df,0x5925df352e33a1df,0x1306df151852f5df,0xdf3331191df3153e,0x1115113a1df51bc1,0x9b0054a5df008d23,0x29152c1df6c1df10,0x608b5df0055a5df0,0xb5df0056a5df0231,0x786010523b10b10e,0x521b208a030523b2,0x529320ea5dfa030,0x5df7050529608705,0x55a25df2d6df60fa,0x1df34d16df026df0,0xb3f5524b115b168,0xf52080523b326df0,0xdf056b3d6df0326d,0xf0052359993322a5,0x146610005611295d,0x20926df21b2e1531,0x5052915bfa1dfad,0x23b10b160c26df0,0xb1df2030057a5df,0xa58a5df023b10b3,0xb535b11b1df5203,0x6df52509a5df2291,0x746df52572910b74,0x61144395df55510b,0x523599933116c511,0x15311511715b3f52,0x5685252359993311,0x1115311511661171,0x595df52523599933,0x1531151166117156,0x5df0052359993311,0x3115116610705669,0xf525235999331115,0x6611d86df156795d,0x142e15c1df311411,0xb2721b4fb2721b11,0x25df4d6df145b5bf,0x2914147746df5bb,0xb256df00560aa5df,0xb07560ba5df02910,0x220b33b30b210b15,0xb775b1995df000b,0xc6f11447775b5b21,0x47af5b0b5b0b0b5b,0xdf70560052940b0b,0x4511a1154555be46,0xdfc25df353310011,0xb11311411155326,0x423141014d25df31,0xdf314111023141a1,0x72b34101e86dfe25,0x1615bf25df314161,0x146a611161465341,0xadb11e582e511143,0x50b15455871df545,0x41b545a313355255,0x522e500522555315,0x5455971df540a015,0x520da5df023b0b1,0x115775a95df1e510,0x353311545b547a71,0x531f81df31511152,0x1151115855314113,0x1511661465314333,0x5999331411411431,0x100056b95df00523,0x511153115661e166,0x1050005500052255,0x1555a71df50b5a01,0x6156c95df5353315,0x531091df31566116,0x51115115111d1df3,0xdf50b5a51155582e,0x95df553151555b71,0x153115a61166156d,0xb4f2b3bb1df2e311,0x2e17775b1f95df00,0xe122f0c1df333114,0x522553b3b5511141,0x5651777550a5df00,0xcb3550b4545b5445,0x77551a5df0052253,0x534345b544336317,0x52b2b555d6df85,0x5b54455651777558,0x454574545550b454,0x52bcb53cb35544,0x45b544116112a5df,0xf553e86df16b3141,0x1e13371515113a5d,0xb1df1b3c1b4d1df2,0xdf7775b280082b2d,0x4fbd3f896df5bfc1,0xf4d3f40e5b8b1df4,0x82b20b34c30b279,0x6df5b0b7775b5b80,0x40e5b9b1df441129,0x8d23eb1df2e3141,0x10003d1df14b5df0,0xf3c1df3112d1df2e,0x12d1df16c1dfbf0d,0xbfc6df552d6df211,0x5df34d1df0a1df34,0xd6df1d6df553b32,0xb52354b3d6df8552,0x33533cb350d6df54,0x6df55c595c233353,0x533a33551b530b4d,0x53d6df52bcb5331b,0xcb50b5339331d6df,0xdf1b3b8ae6df3535,0x9736d1dfad4b48d6,0x97d1dfaaa9975b1e,0x5b91137731180082,0x14b4b1199931e95b,0x7568005295aaa991,0x5b99911771116617,0x35aaa331e15154b1,0x7111661775620052,0x852a058011123117,0x800535aaa338d1df,0x1158311001116776,0x1617775680053aa3,0x35aaa33113116611,0x13b33e167761b005,0xaaa33611cb156113,0xf311661118005235,0x9d1df31151e1bd1d,0x6800535aaa331135,0x1df3166111617775,0xe1511cd1df3531ad,0x61777061e03aa31,0x37007112e0116610,0x33001031133e03aa,0x5aaa336116110011,0x11001e100200523,0x230401100332530,0x2318045c16df5001,0x30001141ed1df510,0x2e10067761e03aa,0xf63df04111e033,0x4000773066770033,0xaa33611cb1461110,0x771661778005234a,0x4511340011411100,0xe73345172b308045,0x14331e1770031662,0xf1311667711d86df,0x70e1df411100fd1d,0x640083aa31140117,0x1e13110011001677,0x6617774640053aa3,0x1e14114311661677,0xb3441b40b1e1e3f4,0x401dfa02df41b431,0xe141141414802df4,0xf1df11140b151141,0x11112df0b1be1dfd,0x2df0b13e31e10b1,0xb1e10b10b501dfb,0x19ffe1df33fb0df1,0x15f1dfea0df202df,0x511502df14212df4,0xdf136e1df3de1df4,0x30f1df4186f33ee1,0x141455414413f0f5,0x7312df680083aa34,0x31142e155e166177,0xfc02df7f1df3113e,0x3f11af1df7e1dffc,0x1412df152e145e18,0xe1df53111e31142e,0xdf11ef1df1cf1df8,0xe3151e1ce1df1ae1,0xfa0df302df301df1,0x34e1512df116f1df,0x8222de131131e11e,0x282224c82e2703df,0xc12df8e12df82822,0xe22c0efe28222822,0xb80dff12dfd12df8,0x8321e093020961df,0x403222823032224c,0x20300080048022df,0x2b2e22b02fe22cbe,0x22df0b522df0b222,0x1e2333e2a3322233,0xb2222b22232b2b23,0x2df0b722df0b1e22,0xb17f622df0b2242,0x232e231e23222333,0x2322333e23223223,0x330b3232b332232b,0xc4244923df44240b,0x922df4442421b243,0x241e284442822df4,0x2242242e2422e424,0x41e24224222e22df,0x94020a61df4a22df,0x21b2442423c42400,0xb22df4c22df40004,0x5df0012334080400,0xf44fb4214777413e,0x4322df032df4f22d,0x740b1e475f45d0df,0x2f4422df1b711751,0x12aa40b40b475ff,0x4114744664774610,0x4f2f444dcf441b77,0xa24478f5b1270b44,0x7660b775b680052a,0x8f5b5b132df44711,0x84df54a99440b5b7,0x3499500454999425,0x54545332df494953,0xf732df8e22c07fe2,0xa332b570f27f832d,0x532b5536b0b56b25,0x52b55533552b1e52,0x332335231e231e25,0x3223322255232232,0x30b3232b335232b5,0x49aa9741999753,0x3939941e97117998,0x74680049aa9334b4,0xb439997117996697,0x9925e96663393944,0x231e29a1a17e91e1,0x6947999731133311,0x620049aa91194996,0x2213233241171176,0x322333222703df83,0x32df8332121223a3,0x223322822d32df8f,0x2323323322632632,0x3a35e23332332333,0xdf33e32df2333e2a,0x4923df4442444071,0x42421b24a4244424,0x442042df4142df44,0x4242426246224284,0x1212242242e2422e,0xf4242df41e242242,0x30004b2000171d,0x23b223b0180852df,0x52df0082f542df22,0xb3df40342df04fb,0x491fd32df1b011c4,0x12aa41b4979788,0xdf484ed1b0110443,0x52df4e034b020271,0x23233b3800452df3,0xb0b42df3110023b2,0x1df0234c52df40d,0xe12e302fe013e036,0xb22df044df311331,0x844042df9b08121b,0x7942df67762a9797,0xaaa9b29b942df979,0x40310800822842df,0x6006004488cc9b4,0x7e02a3a32e2301fe,0x720371df33b42df,0x62df42644e070794,0x42362df4246466,0x2df0400942df1140,0x30007079307100c4,0x2df562df16003000,0x5540122e10161676,0x31301000c42df004,0x6a62df4163497974,0xe1411073f042e161,0x3232322632632241,0xe2a3a32333e22e32,0x1b47b33152df2333,0xa242a4a497479497,0xb00339b444841d1b,0xf220012c42df34b4,0x4b0088383838c42d,0x7d2822288383834b,0xdf881180081338fd,0x88652]) (by decide +kernel)
def n30_d6_5 := decStates n30_I wBank 10 192 [0x63d83c0000c7b,0x17c1c000063c8100,0x18b60800c5b04006,0x1ec04004063d88e0,0x587e0316c0b00406,0x16c07018b20380c5,0x18a65600c5b12406,0xc53148062d9580,0x2c062f81a0317c52,0xc7b15404018f60,0x58100200c6b07004,0x16ccb018b6ee00c5,0x18b63100c5b10006,0xc5b140062d8880,0x64062d81a0316c57,0x160316c3e018b61,0x40062d8100e00c7b,0xae0314ddd018b63,0x305ead8761e80c5a,0x4582f0022c138001,0x402c16804160bc00,0x3badc76258b05a0,0x5b21876023125e30,0x32f8187597c2d3ac,0x5c0fc213acbc0f1d,0x48fdde1f8caef17e,0x2d1e2f8628f16eb,0x580f5d17435478bc,0x30562f808270ac7,0x38ac5d01003158f6,0x34562f8882b17c0,0x7802749740b158be,0x5783faec7e021d25,0x7c0446cbe002365d,0x47e023be5d011df2,0x46730043108cf75e,0x6046770002d0,0x40008cfa060465f,0x46770040008cea0,0x7810000467707800,0x17c3f08cbe080465,0xcbe038465d01c23,0x465b140232d81a1,0x74232d99a1196c1a,0x467e0840008cec1,0x7c7e30d7c5b0d401,0x23797c001bcaf5,0x6c201bcb6020de57,0x5b3e8d63b12c6f2,0x365f0405b2f80200,0x5b2d8a02d96c0b1,0x482fa023b4d0760d,0x6416c043209e001,0x105c953d3103b08,0x60092a5b05c952d0,0x58963d130cb96,0x60012c5b058962d0,0x5f00c832d084cc16,0x31f092559780820c,0x4c15c5f038ae2f95,0x717ca3038be570fc,0x38f00601c5f04c0,0x200c2f038f4018d0,0x2301c7e00c59038f,0x63d0102301c7e010,0x100c0e3d0000181,0x6071e84200c0e3d0,0x7402006071f89800,0x403038f402006071,0x1c7a06803038f45b,0x7a0181c7a590030,0xc0e3c0100181c7a,0x1c6f01c0e2e86e0,0x38bea001c5f02004,0x1c5f1100e2f8800,0x2c0e2f81a0717d06,0x8071f4c9038be0,0x680e2f0c20717855,0x7a07178b1038bc0,0x780709cbc0384e5d,0xe139700801c273,0x78271f0100384e7c,0x4173d2723e020272,0x2e7c0c4172d00218,0x4fc0982e5f0040a0,0x681305cbc008260b,0x60b9680100c173,0x780b05cbe0202e5f,0x20002e7c0a8172,0x200105cf80002e5e,0x2e5e02c0105cfc2,0x5cf4040020b9f801,0xe00105cf80d8020,0x2060b9784805cb8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_5 : LevelN true n30_T 6 n30_d6_5 := n30_g6 (decHints n30_P 4243 [0x421b142df3c22df3,0xf242df3fb30889b1,0x21b44045008a42d,0x552df04742df040,0x2df6776d42df9797,0x88dc8a2a297978d4,0x88752df9b0040130,0x707940720642df,0x1143e021b24a2a40,0x2df343771df4009b,0xd52df080480f23e3,0xf1c022df526df804,0x711038488f3ff32d,0x41e133a3a333979,0x793971e144011040,0x1e3a283a3a2e3978,0x2df80110081c01e1,0x31113113342df8a5,0xf2e3113e3b12df1e,0x52df831e13e3c32d,0x31133113342df89,0x3ba200070794b072,0x143e02223b2a222a,0x9072e4df90440043,0x9a9a9091e091e079,0x31e0707032e9a24,0x3e4df9002e311300,0x921e94e092e093e0,0x661e31e032e0932e,0xa9011e091e079907,0xe07070111e9a2499,0xe066631133113661,0x19921e94e012e093,0xdf979731135e091e,0x615979776762ae42,0x41df23b80423b767,0x52df334311e52df9,0x7113486f3411334e,0x1199a249a9a1e979,0x6113773114b40804,0x199a2499a1e97976,0x1e13773662402041,0x84080411a3a39797,0x707101130031133,0xe01133a243a3a300,0x97971e1311300033,0x31e108088811a3a3,0x979271e922966300,0x22119a9a221e9399,0xe066377311660202,0x2e011a9a2e907071,0x2df3113311366707,0xbf2adba29797dbe4,0x2df252dfa1fdba2a,0x52df010388080444,0x707005088871dff,0xe0452df23ba2a222,0xdfc52df4e0452df2,0x70720811dba71,0xf2223b2a222a3ba2,0x62df811c34e0552d,0xa297975500971df0,0xdf8652df871f1ca2,0x2df0103952df3542,0x10b71dfd52df8854,0x2dfe52df0a52df01,0x979799660101c106,0x336602022211a9a9,0x9a9a997171e97117,0x117339908084b4b3,0xe091e12e9de06667,0x92c392c339331135,0x2dfa11a1192e1393,0x6e93e6de12e9f236,0x422491e19926e911,0x22294b9231133113,0x66222b26b6551e29,0x2df225520b110b22,0x226b6b222e62dff6,0x3323323223b3226b,0x6b21e13232123321,0x62df0b172df0b212,0x211e2e62df21221c,0x133922393932216b,0x6112b10b61131133,0x62df12d62df550b6,0x10b123e16b22e12f,0x1df20b9393310b1,0xf16162b0b1610b28,0x929251e152e1272d,0x9b32df2b22995992,0xb556b6b91132b925,0x26b116b6b2552b26,0x1e12b511272df666,0x1e132e1939393935,0x66fd1dfee126b26b,0x17e9116e96119696,0x113311344b4b491e,0x91e17e9116e96663,0x39331311331131e2,0x162b4164901df249,0x2e96941e142e1416,0x5e31e4b9306fe96,0x22009900174df4,0xb10042863df01040,0x5df3e44df534df9,0x24848d46dfda6dfc,0x48f6df334443c442,0x24aaa442441b4b84,0x1174466477746542,0xb056b80702844427,0x41146776052aa200,0x42aa40850087007,0x7117446647774650,0x9900074df100b442,0x10653df050002300,0xdfcb6dfb05df1c31,0xf1b4c38232331c46,0x5df389e321b8ff6d,0xdf558316df1811a0,0xdf118131831e17f5,0x9b171772943dff64,0x27271a4df3434df,0x16161405df382e38,0x31e17f5df5581816,0x757505df36186318,0xf1c41717605dfdb2,0x61a063312757905d,0x6186133123210028,0xaa33804027110055,0x576617778611232a,0xaa31e12831331275,0x301e170076776013,0x40064a0600100401,0x6446244294949284,0x4807804027001100,0x1693933148244824,0x2aaa4b241e141116,0x76627775b6100122,0xb15050441e244711,0x462040d72df29070,0x4442400421e0606,0xf2005144df0e72df,0x671717f72df082d,0x513065df665df55,0x755df001bf20a7f,0x6b882df6b782df3e,0x72df05382df2206b,0x72df0f72df282dfe,0x82df41c1ff1f2e0d,0x382df1200382df2,0xdf15757505517170,0x2950c585757402e5,0xc581e35382df067,0x10c31c72df34e155,0x557573e1515382df,0xe625525067582df5,0x82df552b529955b2,0xa1e6255277116654,0x4775745422b1b51b,0x6642331151b6651b,0x6df1411c86df1411,0x32c32c66774113d8,0xcb15111511662c23,0x516b6b771332b2b3,0x4442444249494966,0xdf082df49449244b,0x6df1b4b441b4b782,0x82df96b20b381bce,0x522bcb61115524b8,0x10506b53532b5255,0x7607703aa351141e,0x11e017007611667,0x4004400460606241,0x2df0b46446544244,0x42901080457242a8,0x61a16142a82df546,0x1116464af4314111,0x2df42772e6005414,0x33115466544498,0x413d86df14117766,0x2660e1df141e184f,0x2df99b32df2a32df,0x71e6500672df2523,0xdf9113959290021e,0xbd0df50d82dfc82,0x42f10e82dff82df,0x17013211511092df,0x15b2113671171717,0x92df399661e15b1e,0x16608f292df332b1,0xe11b1111b2113771,0x3772b733432b3661,0x1002e132e1666b6b,0x1e1939390031e62e,0xe10101006f0492df,0x6400972df2499221,0x949002411592df1e,0x692df0504911395,0x2920805b17511401,0x31141164a161165b,0x5b77001311141646,0x633892df5b3661e1,0x71002e132e15b146,0x1e1939390031e61e,0x2221e1010100af04,0x23339333e2803df8,0xdf83a2df83322822,0x2231e233228221a2,0x6e294e3223223223,0xdf2333e23325a2df,0x4c8131181df332a2,0x32333922393933e1,0x124a2df558111332,0x11e3070033211128,0x580001011e312233,0x3df1b244006a2df5,0xb422422291b222a2,0x2df1b8a2df1b2221,0xe2902fe2821b227a,0x9a2df1b9e2ba2df5,0x223c1b244281df1b,0x4224222922291b92,0x552aa2df111b2255,0x70044ba2df24282,0x421b424492424944,0x700ca2df1142e050,0xe242245e0ab3e070,0x381df4ea2df47e01,0xd6f21bea2df926df,0x2b20b8e2a3b22240,0xb2df0b3b2df0b1e2,0xb16fe2a5f0b1e22,0x2a01300b18f3b2df,0x46b2df1b55b2df48,0x610012aa4846a2df,0x6f1b41b011044677,0xdf2a8850800b484f,0xab2df2a4830309b2,0x999bb2df2a888080,0x2000203020209020,0x2df393929292332e,0x4202740781df33cb,0x4df42249942c74df,0xdf9920022fb2df18,0x2df9222c2df33db2,0xb2df2220c2df29fb,0xf299332030881dfe,0x3db2df300233d84d,0x3931c2df3399399f,0x2083318023b139,0x96d2df82943e0eb8,0xdf33800082220222,0x33002080800bb2,0x2297d2df82900803,0xdf8fc2df80322202,0x202003000800ab2,0x9208080008000800,0xa0a02e29ad2df82,0x300029b2df3381e,0x9e6f829200030803,0x80d2df800a0a02e2,0xf99d2df44005b2df,0xa4df090921f08d2d,0xf1d2df4480803341,0xdb2df9ec2df9cb2d,0xd2df08eb2df6c2df,0xaf330e01df38f802,0xe02eaf335c2df7be,0x29292220ab8084,0xe2833bc2df00a0a0,0xae4df6e4df222991,0xce4dfbe4df202020,0xb2df92922cd2df22,0x2221c2df2fb2df2f,0xfb81df6c2df99020,0x81e0399f33dc2d,0xa000393933303030,0x8d1df337c2dfa0,0x307e4df2992c3233,0xc2df333dd2df2320,0x9c2df03023339390,0xa2df1e3999d1df33,0x4df38030309e4dfe,0x4c2df38393933de,0x337b3335c2df0303,0xf29026e0a00a5e03,0x29dd2df39229cd2d,0xc81df331d2df7e03,0x13855d6f13313338,0x334c2df33a8a3a31,0xf5c2df54383312f3,0x2df4840806e1dfc2,0xc2df484080802a7c,0x2ac2df80508582a8,0x802abc2df884080a,0x582acc2df881b080,0x8532afc2df30308,0xf340032a0d2df301,0xee6df233823b2d2d,0xb92291e22f6df222,0xdf42242299aa1e32,0x293e23f6df2220f6,0xdf992b22baa2a2b9,0x231b21e3091df8d2,0x3aaf81df33923932,0x3fe6df22c3233993,0xaa3a39392b332322,0x3111e3899ad1df33,0x13855d6f1b12df38,0xdf3332e2df4e3831,0x2e36bf33e2df3c32,0x2b83331e833a3338,0x32280f2df223882b,0x9e2df8385e2df323,0xf30e2df338fd2df8,0x1e31e2df33231f2d,0x812df712df80a2df,0x2df88a0df8da2df3,0xce2df4e2df38337b,0xdf88e2df8ed2df38,0xe2df30e2df338fd2,0x36e2df1e3c72df3a,0xdf912df333191df3,0xe2df3de2df8338b2,0xdf3337e2df1e3231,0xe231e232223e3191,0x232332e232232332,0x91df33ee2df1e323,0xf388332a12df3332,0xe2df1e323233be2d,0x2999333291df333f,0x2292332e291e2922,0x393929292333e292,0x3322391df332f2df,0x2df833222b81e239,0x233228223f2df84f,0x3232335e21e31e23,0xb2332e21e323232,0x3df2e23b2320b33,0x2df26b3382013df1,0xafa5341e2ac0df5f,0xaaf23324844a2dfa,0x3df1bd32df6f2df,0x8883f2df9f2df23c,0xa2df7f2dfaaf3282,0xb2b3822388c12df1,0x220b0b8823328832,0x23228220303a3302,0x2df8334e23803df8,0x233228226f2df8df,0x4e2a2a1e37227223,0x322322323324e4df,0xf2df2332e21e3232,0x34280411491df33c,0x823232e32dfcf2df,0x1c35a485022df51c,0x3232f32dfdf2df1c,0x833cf3e84f6df883,0xb88f2df823882b2b,0x881e23e82e6df880,0xe8338228883503df,0x226b6b2288ef2df1,0x283287e25f6df823,0x8220b3382223222b,0x283331e22e322282,0x2df8303df823222b,0xf1c222332281e27f,0xdf884f2dfe03df52,0x3332e23a332888f2,0xf8c03df823222b28,0xf322233228228f2d,0x4c8828bf2df3f03d,0xe03df8222881e288,0x280b26b8229f2df8,0x13df30b23233320b,0x3dfaf2df30b320b1,0x32332e231e24e300,0xe323232333e23222,0x28222faf33203df1,0xe21b2282225a2df2,0x3382223222b28331,0x220b]) (by decide +kernel)
def n30_d6_6 := decStates n30_I wBank 10 192 [0x780405cbc4c02e5e,0x47c0582e5e780172,0x360b9680805cbc0b,0x20b1e98d1f5803f0,0x163e05a0b168000b,0x47e030162f8000a0,0x740602c5e0000c05,0x403058b4000060b1,0x3c0402c5f078162f,0x1000163e0540b1,0x3c0002c7e000162f,0x163d0100002c7e0,0x781c000163e02a00,0xbc2102c5e004162,0x2c3e010162f3c20b,0x1e058bcc882c5e0,0x3c0a82c5a020162f,0x5e000942f0544a1,0x141f0084a1780125,0x71f9463f108a32f9,0x3365e0059a2f0c,0x704c4e2f8929816c,0x2d082271680c138b,0x71f42a138be1309c,0x2f8202717c010004,0x33a804138f60689c,0x3a0e5b08004138f,0x1122c12c80e83964,0x98627b0040a0c4f,0x30c4b6098625f004,0x150625b0a8312f82,0xc4f200800189f4,0x189ec000c4b60080,0x60d802189ecdc004,0x10c4f64f802189e,0x25b080010c4f6058,0x312d8361896c010c,0x2189e80b0c4b6020,0x3a2d86a189683500,0x169e410b08be23a,0x3e00018169ec0005,0x25b0302d2d818169,0x7200800169f42a0b,0xb4e600800169,0x169ec000b4b629,0x4e604000169ec1e0,0x70000b4f21000016,0x2a1696c010b4b60,0x4000b4f40205a5b,0x548f96c210b4b41,0x6c0147cb60023e5b,0x1442bd863f0111f2,0x4a2fa563f5107e29,0x47d00413028fa041,0x100a0147d0101402,0xa2e810190147d0,0x145f0000c028ee17,0x40a3c8c00517c0c0,0x740800c0a3d80201,0x51f4010a80a3,0x28ee00800051d401,0x2000028ee0f0000,0x4802051f410028be,0x28fa02002051f44,0x502c01028fa2e802,0x40802051f401028b,0x1028f204002051f4,0x51743f028be0d80,0x7028ba038145f0fc,0x517c0801c0a3e80,0x2338100201477144,0x5f1100a2f8100201,0x22f8160517c0d028,0x517c1e028be1d81,0x1028ba068145d020,0x2e8145d0f80a2e87,0x40e40a2a81605174,0xa0266f0d401028f,0x4cbe0a0265f004,0x18267b118132fa4,0x304cb6018265f004,0x997c0118c133780,0x204cbeb28265f18c,0x267d0a8132b8e,0x32b8020002675004,0x5f0cc0104cde0002,0x61c002099bc0104c,0x104cfa0d802099e,0x20997c3f04cbe1c0,0x404cae198265f12,0x60e0265f02c132f8,0x997c3804cbe098f,0x104cfc0d8265b020,0x2b97c3504cbc1a80,0x50118a2faae3f005,0x2f8083e97c011f4b,0x1220be040fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_6 : LevelN true n30_T 6 n30_d6_6 := n30_g6 (decHints n30_P 3395 [0x2233223232223323,0x8d03df823222b283,0xdf203df31e26b2df,0xb288282d12df2a2,0x332b32b323cf0b82,0x6e20b33903df0b0b,0xb82322231e232828,0xf303df1c8330b222,0x8823288e12df3a2d,0x3df85f2df8ef2df,0xdf5f2df232503df4,0xb882b32b352f113,0x1e2322233323320b,0x332e232232332e23,0x330b330b1e323232,0x3df388332f12df3,0x33903df1e3232335,0x222b224c223330b3,0x2828828282828228,0xb2224e2b28282828,0x13aa30bb5ff03df0,0x30110400467761aa,0x422492442922993e,0x3242242942492332,0x1df3343939494923,0x4442b44249424269,0x2313df4413df4442,0x42243e2442228444,0x42422442444242e2,0xdf4513df41e24224,0xf023df2e233b2891,0x226b822123df533d,0xa11b22298f613df2,0xb21b1bb22dfaa2df,0x9b042df913df21b1,0x44313dfb13df283d,0x22df7a2df1b21b28,0xf4244282281b1b8,0xb204224488444ad5,0x3df1b224200200a1,0x13df1b2221b3e2a2,0xe2821b22913df1bd,0x22022a2a22272271,0xbe13df1b08fe2ab2,0x21b1c22df1991df1,0xb2142dfd13df1b1a,0x3df1b1a2fb181b21,0xb281b21b2242dfe1,0x444011df8441b341,0x88a13df44424442b,0xe8523df881e21e83,0x23df2e8423df8221,0x42a42226b6b22883,0x44424442b4442424,0x44284442a13df43d,0x44413df333df63f3,0xdf433df3288a13df,0x23c41b28c13df513,0x333df44424484244,0x2446b84442b13df4,0x633df813df23e424,0x7e233222223df244,0x23df422242b48228,0x4241e2822282248e,0x22421b421e4ba2df,0xdf44424442b1e424,0x221b244213df4133,0x422242b41b4e21b2,0x4421b441b2241b1b,0x4ad5e4011df48242,0x2422443e244b23df,0x41e242242442e242,0x233ad450f442421e,0x21b2221b2e22df1e,0x41b42b1b4244e21b,0x1b922df8a2df221b,0x63f633df1b21b21b,0x3df8613df8423df8,0x2613df282523df62,0x2df44ad450f1e424,0xdf81b21b2a22df9a,0x713df282523df723,0x91df4b23df442422,0x2443e244c91dfadc,0x4481b21b2421b41b,0xb42b1e4282848242,0x1be91df4433df442,0x42b44456f8441ba4,0x4242a4240b444244,0x424442b444242442,0x2844420b4833df44,0x2b482287e2a32244,0x282248733df42224,0x24421b441b222822,0x40b40b5e456f4824,0x42e2422422443e24,0x42421e41e2422424,0x3df121b0b4933df4,0xa2dfd33dfc33df21,0x800520baaa9b244c,0xb0e9b4401106776,0x68aa528aaa824488,0xf8884009b0110677,0x8a9f888043dff33d,0x331339223a39307f,0xf55866112b186111,0x941121112812543d,0xb4465424429242a4,0x2643df1144466442,0x9220700224428444,0xb00010122922294b,0x613f0b00843df110,0x66747b3df465c3df,0x4df844df0b6d54df,0x722e0670b644df14,0xdf5e02332e2be077,0x7722e01a1df33943,0xe0045dff35df4e07,0x33299521e0145df2,0x56df533a43df7e02,0x865df67294c45df3,0xf556df20001301bf,0x386df76295dfb95d,0x6df46476df6626df,0x3df4466440670b86,0x393933e1781311a4,0x81e12552111e3928,0x6df1136e1b43df55,0x2e3ed2df1e37e131,0x13ae1b43df5581e1,0x21e12e321e37e121,0xdf2332000225e11e,0x552224b1182553,0x883f2dff43df2154,0x6600648b3df76068,0xa3df4a2df06053df,0x12992c43dfe43df6,0xf0b0b88211088100,0x53df88600629456d,0x892829892a96df88,0xf965df0b8d43df88,0x3df453df1320555d,0x53df1e822d72df35,0x8322153df253df84,0x822511181e288383,0x6df8261e28558811,0x292229893e2626b9,0x2805500b11800552,0xdfc43df505582924,0xdf120123000b1153,0x8e43df532292ab6,0x10b28253df053df5,0x84f2df953dfcb6df,0x8322907218d43df5,0xb28353df053df00,0x9223939310700311,0xd43df558111333,0x107703131011028,0x77070041ab6df1,0x453df60601390033,0x210050753df01000,0x893931616310606,0x5b94df551e151108,0x1515558959256065,0xc83011250b555010,0xdf8953df82323e34,0x3323334b83332f43,0x37e91e3282804fe9,0x424929440700421e,0x400a53df11400500,0x295dfe95df72a1df,0x55463df220002286,0xdf1100223234b382,0x313dff53df251e44,0x644144df7606844,0xaa2df0646e53df60,0x4c53dfe53df034df,0x8444110800529924,0x4441a6df4441b448,0x53df444849242949,0xdf663df13221bf0d,0x63df8822e72df263,0x22163df263df8886,0x2511181e28838383,0x2e04222855881182,0x54249242949424,0x63df0440c53df114,0x2429494407004221,0xd53df1140054249,0x413df3da6df28044,0x3df3fb288d53df14,0x41e04228063df51,0x4002029242949442,0x3df00e53df114040,0x3df5400440045026,0xf816315563df54b5,0x9311101116168b6d,0x4554111333922393,0x770424201102800,0x24242000770004,0x663df04006060249,0x10963df00666040,0x804939311161631,0x1e41b3c4441e1411,0x42f53df334442248,0x482406fe9244b844,0x474441b1e37e93e3,0x420b444849242949,0x2429491e46467046,0x44420b1144454249,0x9311161670163128,0x4554111333922393,0x9316163121112812,0xaa541e1411482493,0x7706670766406604,0x44e054054115660,0x5df0052359993350,0x3114661000561129,0xaa332e14151d63df,0x661777568005235a,0x111510b3114661e1,0x775687753aa31114,0x1311661661e16617,0xdf426df2e15772df,0x1b8f58bb3df10173,0x73dfa83df0a3f101,0x3df883df59d3df12,0x373dffc5ae3df27,0xc14df042e020205,0x3df573df1e0714df,0x8089b4773df02f7,0x50b744df10464df,0x302200551873df0,0xdf0011827c4df233,0x55223b223b222083,0x1b28c4df3ea2df00,0xb055df11b0973df5,0xfc73df873df20523,0x83df205fc23b885d,0x80208e73df873df2,0x2088220228280080,0x10884b0f11e02088,0x3b16c6df80551085,0x8b83df5010120002,0x2df693df1802023b,0x35c73df5293df5f,0x220223b018076f0,0x73df50d5df5e0552,0x80cc6df1e5df0034,0xf0222026b493df01,0xe76df1e045f293d,0x41b11447e5df4334,0xd6f8802021b551e0,0x810c0c155794df33,0x3df1f5df11173df8,0x42df973dffd2df59,0x5858b43df683df3,0x2f5df3a1df383df0,0x1b153a1df483df05,0xb1140201e0df0fc2,0xdf383df273df01f0,0xe16df411541b47e1,0x4373df483df4441b,0x576df0505888e1df,0x4d73df0b966df0b0,0xdf18783df0183df0,0x10a16df10fc5e73,0x10b16df1004c16df,0xfc283dfb0ff16df0,0x3df40fc5f16df040,0xff73dfe83df60fd7,0xdfa73df983dfd83d,0xf5023f0f83df0442,0x55523f193df093d,0xe02552051c5df505,0x5a3f5f7f5a83df3,0x1e50022021e096f,0x76f0885df000200,0xf00550022026c6df,0x5542df515fc5e73d,0x2c5df9e05b83df5,0xf5e02e25521e022e,0x5e6df3b5f7f5f83d,0xf4b493df22338833,0x20e3b22dc0df693d,0x3df0010110840122,0x48f2df1ce93df49b,0xf21532343b15a3df,0x6f2df1b4a2df1b3d,0x464945df6881baaf,0x461bbb4df646776a,0x1b1b10012aa4a22,0x1b44ab2df1b44211,0x30881b214a1df1b8,0x43df1bc46df0b223,0xb44a446006d43df5,0xf5010b4445af8441,0x8228ba3dffa3dfaa,0x93dfee8008ba3df0,0x40a04247bfaa3dfe,0x2e48441b44004004,0x62df1001e93df80b,0xdf1b015aa3df0b4c,0xa3df884d43df48f2,0x2dfcb3df01cb6df0,0xd93df884d43df9f,0x4410ea3df1a3df0b,0x3df42b2df1b40148,0x1b06764fb640b484,0x411441a140bd62df,0x850b45af484441b,0x484108fa3dfba3df,0x11044677610012aa,0xdf004010b48441b0,0x1ed1df43e0dfc16,0x3340b4f93dffa3df,0xf011044477180012,0xb31c0b2e48447a3d,0xf43dfcb3df8f2df3,0x6b91baa23223881b,0xb81b3b3321b1b91b,0xa202023b0100b4e1,0x1e0411467761e02a,0x1df0414614e02202,0x108000dd5df00341,0x5527770220223b00,0x101511df014012e0,0x73201c3df5616df6,0x3df06bbc3df00101,0x8c3df7c3df05]) (by decide +kernel)
def n30_d6_7 := decStates n30_I wBank 10 192 [0x285f128142e9103f,0xf2000180a1f4b30,0x1003050f6000060a,0x287d0002a050fa0,0x6802000286d11c00,0x143e802000287,0x21f45a000143e808,0x3e8000a174390001,0x143e83c00028,0xa17c15000143c81,0x1050de080285d040,0x5f02001050de0580,0x42e80e0a17c3f050,0xa1bca4050be0382,0x6040080a19c08010,0x5f110142f8800a17,0x42e8800a1740b050,0xa1f05a050ba3102,0x22f8006117421000,0x19174030c8b20218,0x22e810000647d000,0x19174070c8be0086,0x40c8de020645f01c,0x191b4040c8ba0400,0x21e8721917408010,0x8945f0044a2786,0x50fc4a1780225174,0xfc012ccbe250f44,0x2e2b8001717cb3,0x5c5d070000b8fa0,0x5c5d0b86e170fc00,0x4d0030be170f41c0,0x76230185f64c0c2f,0x403030be00006061,0x90187700c0c2d,0x566030be090185f0,0x1e390185fb100c2f,0x4010000c36854061,0x617c010000c3e,0xc3b83800018770,0x74150000c3d84000,0x200617c1c0000c3,0x7c010309e238185f,0xbf628185f1700c2,0x184f0ac0c2f82a06,0xc2f8380617c040,0x3e0f0185f0307e10,0x5f12c0c2f870061,0xc3f02a0616c0803,0x5f0840c2f042000,0x5f6947eae0fc0057,0x180be300fc00180,0x2f8036317d3b1d81,0x14a5db1c7e0034c,0x10a52f802529740,0x58096417c08294be,0x3c65b7887e01bc45,0x4031a0f2f18fc03,0xd05d010031a0f60,0x42c92f0083417c01,0x7ef20fc26790bc2,0x163716de51b8bf65,0x46e2f024018dc7ab,0x83713c001b8be07,0x44152cbd660dc5b0,0x661f882f31794b1f,0x51fa083f00d042db,0x179c81200c2f3d59,0x600006179cc1200c,0x30bce600806179e,0x21797c000bcae020,0x1a0bcb60205e5700,0x61e85e5b0802f2d8,0x2c9eace1f8961796,0x6000062c9ec1200c,0x5b068592d8002c97,0x22d802cf16c20164,0x7397c08438be0034,0x7001e82fbce3f005,0x7a47e01bd25b7a07,0x78106817c1e340be,0x169017ecf1fbca3,0x3c07118ba03da05d,0x802317c08010463,0x7c0d118be2208c5f,0xaa0208c7d02c462,0x7c0843cbe021385f,0x40051cb7690fed11,0xa1d8028516d471d,0xa68065b03c7b2d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_7 : LevelN true n30_T 6 n30_d6_7 := n30_g6 (decHints n30_P 3515 [0x7702aa992dfa226b,0x4664670766053df0,0xf09c3df2e06b0770,0xdf2e03030100ac3d,0x3df33104f3df0af3,0x111011e01d3dfa9,0xf2cc3df18254df50,0x2d3df20082551c4d,0xe23233b31e2ad3df,0x4df1b0db011003b1,0xf60f1611df031b4d,0xf201ed3df23bf45d,0xb5db5df0d3dfe93d,0xb830080802020003,0x2018220228323,0xe123b3ad5df00882,0x60fe93df4d3df201,0x2023b81103185df0,0x5585df0003b000,0x1002022023233b38,0xdd3df613df388001,0x3df3b75df10d3df1,0x5dfac6dfc85df0dc,0xe3dffd3df4b800d8,0x3df000222024b6b0,0xb80776df0090fdd,0xec3df338855ca5df,0x81088851e0642df,0xe318010231110111,0x9b5df55173df3e11,0x3df3130e2df33318,0xe17d3df11180018d,0xf273df4550b01001,0xb50b113383f7d3d,0xf010b110b0b31331,0xf00b4f56df40576d,0xb5df5106d3df3d3d,0xdf5000beb5df050b,0xb014d3df1010cb5,0xbd3df1d3dfcd3df0,0x1333116d3df5d3df,0xe01e30112e011001,0xf0db5df000201e11,0x332202ad5df0585d,0xd6dfbd6df3b111e0,0xf4bfd3df322883bc,0xd3df22334b4b0e3d,0xb4b20e3bcc3df33e,0x2402343438004404,0x76df000110047770,0x711df04c56df404,0x102050300300101,0x5e11e3235e10001,0x322233b328000505,0xe3df001022e02202,0xf5e3df002e3df114,0xf1ee3df713df380b,0x108010030bf3e3d,0x12e013013222e30,0x1e0f93df554e3df1,0x1e3101231117e3df,0xdf2e31e1855fc3e1,0x9e3df131321e2,0x8e3df01100550111,0xdf10b40576df0111,0xf5e3df0811df04e3,0xe3df373df5547e3d,0x3df0de3df0ae1df8,0x3df15e3dfbe3df4e,0x1e151101012e317e,0x33118e3df5373df5,0x15ce1df1be1df113,0xe0353252055051e0,0x511ce3df5be3df5,0x15e01e11e31e01ee,0x23b8322e0100221e,0x3df82023e0102322,0x123000100a3df89f,0xdfd93df003301010,0xf2df0b2e31100155,0x110df3df00b1313a,0x1a3df0bcf3df0b1,0x3dfb93df5e023320,0x22e01f3dfca0df8f,0x13aa39e032321e0,0x35e045546776012e,0xf3df1e0311301300,0xf3e0100010030f03,0x11e36a1df115f3d,0xf9cfbf3dfc93df10,0x1e313001e1002f3d,0x3003e101010102e1,0x3aa31ff3df1bf2df,0x400467761001011,0x73dfef3df3133011,0x20523b000401e14,0x23b8222e08002208,0x514df82023e0802e,0x805023b00b04df8,0xb4355df304df481e,0xb4813df42024df41,0x3df440f14df04441,0xc04df4e14df400b5,0xe06776042e052aa2,0x1e20220020b110b5,0x14df00500042e0,0x614df114df2e0e4f,0xdf5e01e27a1dfc0f,0xe04df61f414df104,0x504de01e21e022e0,0x914df051e020020,0x500521b1b20e0f,0xdfcdd14df204df45,0x742df00d04df5f04,0x504041b21b245545,0x4dfa13df35454050,0x9b2af24dfc44dfc2,0x5842dfb24df054df,0xaa2df244df251233,0x1b1b134df913df9b,0xdf677660ba45df68,0xdf6942dfe24df944,0x52aa26d92dfdb4,0x9b942df1b1b21108,0xb2df9bd24df334df,0x820e1b889b234dfb,0x2a433084134df9b2,0x234dfc24df154df4,0x3df643df9bd46df4,0x44a49b60060b67d5,0x8d34df221e48441b,0xdfae8354df882208,0xf72dfa34df1e8873,0x4dff34df454df051,0x4dfa13df9b0518d3,0x5b04df844d53dfe4,0x3df734df554df020,0xdf08da6dfa34dfe5,0x844d53dfb13df654,0xc04df754df0304df,0xb018840b50c34df,0xb22444a53dff44df,0x47e8118000b40a09,0x765bfb6873df8488,0xf0b27762772670b6,0xb8b5df77567f50d,0x4410b44a19bd60df,0xf000b0544484441b,0x277207615f0beb5d,0x2aa235f0b9b834df,0x9b44011067768005,0xdfd34df04144889b,0x6b5df7680b804f34,0x240b2e3dff34df01,0xb5df772800821b1b,0xdf634df4405bfb07,0x34434fd44df88b22,0xf654dfa13df9d3b8,0xc3df3874f844f53d,0x33494499baa2833c,0x454df89d754df444,0xf3e9bcc3df8354df,0x3b04044082df554d,0x67761e02aa20202,0xa23e022024119b1e,0x770670766407704a,0xf00040006b4669b0,0xdf864df00510e54d,0xa2063df664df5c13,0x7768003e3df0552a,0xff54df4009b01106,0xdc3df164df55a42d,0x43e3df264df01144,0x1392929e01e622e0,0xa1df11f64df5e091,0x1785464290804578,0x8146274df290809b,0x27778628222aaa85,0x44a02283e2a55a66,0x4424424244284402,0x123044c24df2e42b,0x484e282211233411,0x844382a1e244242b,0x3c21b44380a28210,0x11b2255772aaa1b7,0x5422422244cb4df1,0x74a54774aaa47285,0x24420b11444aa477,0x772aaa374c182844,0x231131121b551b11,0x8a11772aaa371332,0x1331124554aa1777,0x1286161621e31211,0x2233311168631211,0x1b1a4df312551332,0x16230082cb2df282,0x1233321112812616,0x4141100556186133,0x54b94b252e980482,0x993953e959992558,0x2927772b920025e3,0x22b2e23232e24539,0x2ba2002772aa372b,0x854e32a11aaa3777,0x662777862aa1e2aa,0x6b28202282e2a55a,0x192e232113373cb2,0x2b74df930b4e3291,0x3a1e2332922c15df,0x4223434333e244a5,0x23222b22b31e2334,0x54f0b3232e27b533,0x234200843826dfa2,0x344a130b40b1b32b,0x3cb233424441b441,0x336b000b2b22b32c,0x2b2cb2224445b336,0x2947774920042444,0x74df42305df33444,0x74aa472428421e4c,0x444aa47774a5aa47,0x421e4c74df420b11,0x927778930023321b,0x23232e248705df42,0x78a1aa1772aa371e,0x11b6e324554aa377,0xb3115118001b7aa7,0x7aa734db2df31111,0x11411aa1774a8004,0x74a20047aa711143,0x1433311aa111aa17,0x954549aa97445411,0x5944584df4553349,0x25284df249384df4,0x84df553344554994,0x342545249a9a4423,0xdf39292942922953,0x3223342424329484,0x5606262400421b23,0x2784df261b644500,0xfd24df1b552e21b2,0x12851b51b302e74d,0x232926984df0a4df,0x6163411be74df51b,0x311161b631511161,0x15c11df1b33eb2df,0x4400440046060600,0x24df464465442424,0x1085454242684dfe,0x42684df5464290b1,0xf433314111616161,0x542414111646d11d,0xfb2df1b51ba1e625,0x584df5245384df42,0x771151b6651b44,0x4584df425454a1e6,0xc3332df115466544,0xb151115116622332,0x4df284df30c2df3c,0x26f784df13133348,0x1e166007766151e1,0x141e16b41333cb14,0x3771ba20027aa766,0x42e31b2e351aa1aa,0xf239935343232323,0x3933e84df333094d,0xd92df11b22992239,0x4229194df6294df1,0x21136b62b29210b1,0x2df3661e11b1111b,0xf84df333e84df31c,0x8f194df1333094df,0x77111394df11662,0x4df2b3661e11b140,0xe12b666b6b133309,0x9393111616701631,0x3df5581113339223,0x704642211128125a,0x42492429491e4646,0x84442f24df114445,0x45a42494df894df2,0x32aa48842421b033,0x423b114446776300,0x9b0849b1a0b42424,0x620022aa284422b2,0x56443e2444114677,0x650625005aaa5565,0x52225525694df115,0x66776440aa01e52,0xf3d4452250b11560,0xdf1fb50f89b1f86d,0x46776282aa228594,0x2aa42883e2004411,0x1444664777468004,0x6dfc03df0b441b21,0x133be2df3831b509,0xdf5581133406df38,0x8383338333113494,0xf55813313a1a1a33,0x3833a83a3113494d,0x5528423b4de1df45,0x84431b153832341b,0xaf032b42df423b41,0x794df1b21b1a232,0x40046776333aa31b,0xaaa3b233444e3113,0x4b7770b63003220b,0x24443b3b44411466,0x4294944497049494,0xdf114442421b2492,0x16e9666284442034,0x3113422491e17e91,0xe397039393113113,0x1213133392239392,0x8326a3df8b94df81,0x7e9116e966621132,0x2311331131e291e1,0xe325325322322322,0x2552233293355e21,0x521e533d94df2332,0x75aaa5757f4df552,0x84df115650626657,0x5525222b]) (by decide +kernel)
def n30_d6_8 := decStates n30_I wBank 10 192 [0x683600cb6828065b,0x90067a104032,0x48033d0000900672,0x1e804048033d0020,0x6824019e81a04803,0xcf45b024019e83,0x20681200ce404024,0x2d0da019680f00cb,0x20682600cf442006,0x2d3d4019682600cb,0x196c2a00cbef5806,0x3c802000067d0a80,0x33d80200006,0x19ec1a000033d86,0x60f000019ec3d000,0xce604000019e,0x65f0700000cf20d0,0x32d8200196c1000,0x65b068bb00cf6238,0x761a002019ecbb00,0x100cf602002019,0x67902c0100cf60d,0x4b61f8065b0dc010,0x65901c032dbd801,0x4032d8920196c070,0x780192c3000cb66f,0x43400cb61e0065b0,0x1a0197c040dc033d,0x45f00cb6328065b0,0x760c0065b0600325,0x40400cf602056019,0x67b0680400cf63b,0x38020067b154040,0x10033d9d4020067b,0x1cc0801003358400,0x58800196c1a01003,0x16c6200cb6a08065,0xcb6220065b2d403,0x67b0e4032d81a0,0xcb63c0065b06878,0x65b0f8032d8ee0,0x1c032d0d80196c0b,0x84019684200cbcb,0x6cec00cb4218065a,0x23f2e8764f0eed31,0x1b0ec361fa0a3f53,0x6000412f0082097c,0x2f0082097801104b,0x97ad4104bcf6882,0x520bc00b5e5e0204,0x59643b000b22d800,0x1fe5f31c760098e5,0x48ea00800091f404,0x7800048ee008000,0x245f02000048ee,0x1c122f87e0917c1,0x40080919c07048ba,0x34122f8880917c0,0x70c2091780b048be,0x178b1048bc0d0245,0x68bc225aa5f0f412,0x200797cda1f0a06,0x780003cbc0201e5f,0x4b40081e5e0400f2,0x1e5e0100f2f05207,0x803cbc078f8610,0x292fb503f0880f2d,0x23697c041b4be023,0x81b4be1d8da5f03,0x62f8ec3e004762f0,0x4217c0b6c4be025a,0x72bc7c041085f010,0x2f0081317c04b5cb,0x317800098ac0004c,0x98b42e04c5a0042,0x504c5e010262f066,0x20262f5b0131781,0xc67d0040018cda,0x18cde080c65f0040,0x49780b18cbe05802,0x55662da923e0014,0x581a3917c1b594b6,0xfed91f808158e47,0x11172f8008b976da,0xbf6e0fc04b6cbe0,0x545f02c2a2f8aa15,0x41e0a8be150fc1c0,0x1e040545f0e02a2f,0x45b02c2a2b83c151,0x2a2d82a1516c8c0a,0x36e8fc550a8ba0d8,0x6f0fd351f8909a97,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_8 : LevelN true n30_T 6 n30_d6_8 := n30_g6 (decHints n30_P 4896 [0x332e1531116cb516,0x1561168005235aaa,0x1510a4df352c2df3,0x1ff4df1f42df3151,0xaa371e15151774df,0x166161168005775a,0x21e09777353c2df3,0x3e2a0a0939392929,0x30202022332c74df,0x42902b6f331a4df0,0x4a442244249a15df,0x1e40fd4df04a004a,0xf4242234df334445,0x45a4df422a4df443,0xdf224042224ba1df,0x4aaba446e2422815,0x2242422040224a40,0x134df44a4df4243f,0x15df2902e23a4df2,0xe4df246e29b15df9,0x1e4df01e24ee4df0,0xa4df22245541e320,0xb4df2332223a4df2,0x4aa4df49ea4df948,0x244433a3a44fe4df,0x34543355f44f11df,0x94952455443ba4df,0x2e84df544384df45,0xdf99255225522e92,0x33533da4df533aa4,0x4df284df1e322c23,0x2334992233393948,0x391e39953342331e,0x3222323334332239,0xf39393e35a3a3423,0x7b37b33ea2df0f4d,0xa4df38a4df55a4df,0x533ba4df34232339,0x4df2529292929333,0x23329991e2393938,0x3fa4df2332225522,0x5323232723722353,0x5a22020221e32532,0xf233225522332a33,0x2257257255331b4d,0xa222525255255225,0xe2552e2a255a22a2,0x72556cf54b4df2,0xe022522e52202057,0x202503e2a255a221,0x2255c5f57b4df020,0x4df5584df5559595,0x50252a1e925222f8,0x33ab4df59b4df990,0xdf5952921e097775,0xe02094df39329584,0x50222332a995a221,0x115338b4df030202,0x3233a3a339e17117,0x171177e11e21e11e,0xe1a333a33030339e,0x46e26df65e125521,0x644677642a4d45df,0x61b6f26df1bcc4df,0xb2a1ba21beb4df1b,0xb0e1b81b4481ba21,0x84dfa65df82d5df9,0x26b6b12c42df3226,0x5df86c4df8c42df2,0x2e74dffb4df1e83d,0xdf2a4df288383832,0x18225111822823a4,0x51f1b22422855881,0x6df0265201b23c1b,0xdf52424b2291b603,0x29784df6136df362,0x36df28954df111b2,0x11b4a4dfd13df312,0x13df31436df2889b,0x28f54df1b25a4dfe,0xf21b22262651f622,0x2554b05e24b2194d,0x4df00334dfeb4df2,0xb557c6df1b5002fb,0xd04df51b00554421,0x86536df652c4df55,0x42df2a884dfc95df,0xc4df68d42df6776d,0x8a2f74df3c4df86d,0x25586a4df88a282a,0xc3df8559b101b011,0x2626636df1b2600e,0x50024224200a2a1e,0xa1df1b009b111b00,0x22298c5df6036dfc,0x263c826225550628,0x25583e2a020a8a4e,0xf2855004df118066,0x32284d5df811562d,0x31c36df121160332,0x5d4df0521b3cf2df,0x25d5df6d36df821b,0xf5585eb4df322329,0x4c4df28fb4dfdb3d,0x1cdf2df1c5e36df1,0xd5df6002181b5832,0x332e15d5df216164,0x5511133230303223,0x61632e1225c4df00,0x38333a283a3a3111,0x111b501b1137a4df,0x64c81631111b1b01,0x3a020a3a31e12111,0x1b551b1113323233,0x6df8163111280661,0xa283a3a32e161604,0x38a4df34c2df82e3,0x3df5580111055211,0x8e14f5df1133e197,0x39a4df332e2df1e3,0x5e1973df5581e11e,0x26346df916df2600,0x2a222a3ba2002226,0x1b111b000101223b,0x263c1b26001b1b00,0xa2002b26df221b22,0x626242242a222a1b,0xb0025c4df0550655,0x2662df22f92df111,0xdf21b2036df21b2e,0xa3ca722294df2136,0xf5565623c1e2a727,0x11bc4df066226c4d,0xdf212001000d92df,0x221a36df21221736,0x23223223b3231e02,0x9c4df020201023b3,0xb92df051dffc4df,0x6df1164c836df160,0x223a3a300123e1b3,0xb01026161311332a,0xdf11ec4df001b551,0x812121762df31da1,0x22e1984df1d36df1,0x11332a727a3a7231,0x6162121b551b616,0x1d2df146df6246df,0x251df01b121df043,0x74df8c6df1ec4df0,0x76df6a84df486df8,0xe42df0ba66df0b6a,0x15116cb516777676,0x80535a2533a3002e,0x26771577611616b0,0x96df221b22263c1b,0x2242a2221ba20025,0x2df111b770065624,0xb6df21200177713,0xe022215b6df21221,0x3b323223223b3231,0x4df0d4df02020102,0x1677f22dfa51df3d,0x16b6df1164c1b6df,0x332a2233a300123e,0xb551b01026161311,0x6dfc6f112d4df771,0xb221df04eb6df6fb,0x1412d4df7261df71,0x4df1b11b61161b1b,0x2d2df5138b4df3aa,0x5a41df37b4df801b,0x31138b4df4466441,0x133ba4df435c2df3,0x5ee1df11b1e11b51,0xb11b6161146df311,0x9b4df336c2df3111,0xe1511021dfeb4df3,0x438c2df311161631,0x81b0801b34a3a3a2,0xf311161631e103e1,0x10801b34a3a39c2d,0x111616001116611,0x50233243a3a30,0x111616773e10011,0x61770801b34a3a30,0xc2df316161131e16,0x50858a3a3a25335a,0xdfdbe42df1102e10,0x4dfdd4df674dfed4,0xdfb84df6bd4df608,0xfcc2dfdbc84df8d4,0xf0c4dfa2a2dbca4d,0x50151880801ba73d,0x2520056561e5001e,0x225005a5a5a25255,0xdb54d4df00150505,0xfa4df394df1b6511,0x16315115613ab4df,0x3da4dfdc2df31116,0x6114c4df0808a3a3,0x6dfa62df31155161,0xc2df3111b11b1124,0x10808a7a73ea4dfe,0x5262622001661616,0xc4df22a2a23b2005,0x55515100010122,0xfc2df1c5656551c5,0x515558a5a5a25255,0x11255d4df5550101,0xa332b00111616770,0x751616116b0808a3,0x933e9a00a0092e07,0xe4df3e032e077799,0x44421e36e03e4df2,0xfe6df440f6df4202,0x40047077043e0aa2,0xf420020202000400,0xf21f6df1f4df5e4d,0x6e4df4c74df4ba2d,0x4df2184df42ae4df,0x4a08a04d84df27e,0x8e4df41e08080080,0x1df49e4df4c33df4,0xf2e06e22e022e0fa,0xa3e01e4df3e0fd4d,0x4dffe4df1e0a1e0a,0x9990090b1df77f0f,0x9001e935e9a99a,0xe31e977703030504,0x331e036e10017771,0x1010102023e11e32,0x2df1e39e1711172e,0xb1e11e32f4df333d,0x7e11bce0df3f4df1,0x2233555332005777,0x21e3cb3532231e0,0xa75335f4df030205,0x6a757aa546657a,0x6b552552250b1156,0x7568005235aaa335,0x510b311461166177,0x800575aaa3714111,0x616116a175775aa1,0x2df131314d2df316,0x872df105df1351f4,0xcb3cb3751e151511,0x4df5005df57532df,0xcbd74df115551157,0x4dfcb35d2dfcbcb3,0xbf4df3113cb3539f,0xdf11df4dfb73df55,0x42841511205dffc3,0xf42980929441a4df,0x4240242426f6d,0x434df33400204777,0x1e233390008041e0,0x2027770003220220,0x300081e048905df4,0xdf4428441a4df000,0x90321df480404943,0x42e243345b433797,0x7972290202224442,0xc1e3833805df2278,0x232c323332822c32,0x3347379723933030,0xfb8332fb333dd1df,0x97903030405df383,0x201e2a3e35b33347,0xf420277700032202,0x300080048b05d,0x424024242a424,0xf4c05df400204777,0x1b222e080400534d,0x1e23c1b2e26223c,0x5df1b0021b422420,0x2801b20634df1be0,0xc3e21e07e2002777,0x5df1b02020202e23,0x4c822008b1df1bf0,0x2224c83222323613,0xdf8332282304c033,0x33028007a3df8215,0x22332e230027770,0x2021e34c3232231e,0xb1df33115df03020,0x97421df04423b419,0x222a4df38e75df33,0x3002282303832283,0x82223a4df2228328,0xdf32e28882888222,0x5a4df3288421b4a4,0x4df87a5df3034282,0xf86e5df843b4846a,0xf5df8801c4427a4d,0x84948a4df2a8d6f6,0x3318d6f5f5df8358,0xf333e2df33113331,0x615df33351e39a4d,0x4114646df3433883,0x41e34333ba4df333,0xdf3b13b3530f1df3,0x15df2aca4df0bb66,0xe32235a58715df25,0x94442aa1e3592592,0x9454aa5a4949542e,0x23922aa233322339,0x2c32332233aa5339,0xa39392b322322399,0x9525535a99533aa3,0x9595925525252a99,0x99192df52b559525,0xe291e2533d15df33,0x2229233299925291,0x9529233222552229,0x3d15df2b393292b5,0x94df88a5dfa03253,0xf0b4df3232932dfe,0x1b4df4aa1341052d,0xdf2231b3232152df,0xb3553e232227b8d6,0xb330b2223222b26,0x25df222f15df2552,0xdf625df327b267f0,0x355632dfc94df474,0x50b330b235232b2b,0xf425df225df0b0b5,0x337e23b3b2297f87,0xdf550b23222b20b3,0x223322f15df228a3,0x31e231e2c90df0b2,0x2552322323323352,0x5330b1e353532332,0xb337b2732dfd94df,0x40df0b236f20b0b1,0x5df3555332b32b37,0x5521e352252253c2,0xb1e32b5535253552,0x335231e231e25330,0x2332255232232332,0x2df35330b1e35353,0xf5025df7b3323383,0x323233925df3825d,0xb333533c25df351e,0xb552b522bcb251e2,0xb52b2b52b2bcb2bc,0x2e50b6b6b0b6b556,0xa35d90df50b2b52b,0x3a11a677620023a,0x1e323332b4df3330,0x3283b4dfa0833322,0x88a182284b4dfa28,0x4df81a281285b4df,0x322285558012826b,0x825222b285287e2a,0xe282228229a3df55,0x52252e255251e254,0xf50b2522e52e2552,0x55a23ba23b35e90d,0x7b4dfa23b3335df5,0x5553b112535df23b,0x22e0535df0435df,0x50b02fe02e25521e,0x7323431a613158cf,0x929448b4df1a1131,0x240292428c424793,0x3400204777000442,0xdf0e2f42e0834df3,0x35df4022e0400735,0x229d6df24fb1df4a,0xe2f01e21e022e04,0x734df4935df423e,0x221e022e0835df4e,0x2201e2ef6df1e6df,0x5542027770003220,0xe0835df735df2e04,0x2920020022002031,0x20092332995491e,0x9329777030205040,0x2920025334892df3,0x233299529b32df3e,0x3022025022002009,0xf777982df5952902,0x8c448b4df533245d,0x4a43df43345df93,0x74797249a0f405bf,0x433454334245df44,0x50252521e9422522,0x2b57579725959590,0x533545df5345df99,0x23332332c32c3322,0x9332c303022232c3,0xfb33359347379723,0xa35df3fb974df932,0x3030e35df3d35df5,0x3347379723933530,0x3220832832233353,0x282228132e283238,0x8132341123332288,0x3420b1303223881c,0xb4412424423242a4,0x2934df1144411442,0x3131e11e34428444,0xc424de142245e11e,0x74df04040242b423,0x1274df4ca6df4001,0xf01010312b134c13,0x61e041bb6df1074d,0xa5a58060f64df060,0x665777060505a252,0x4425a2a505006556,0x51e4011060066776,0x7005040074a07540,0x304080605061e047,0x777062e01a253a3a,0x2023b14006116661,0xa6df733df1c124df,0x23b8c73df424df55,0xba242a4a4724df50,0xb444664777468441,0x4df16a6df833df39,0x64df102380d3dfb6,0x8e64df1fb933df3d,0x4841b441b444e3df,0xf848a64dfc64df2e,0xdf524df8e8440d3d,0xb88c73df80b8624,0xb41b7f6df41b424f,0x444644f9f8441b42,0x41b42b423c41b40b,0x4df444144e31df84,0x844832b424c434e4,0xb444c63df44f31df,0xe4000441b2421e40,0xa40b4324df224df1,0x4777465442a242a4,0x22238329b7744466,0x211222b281283e23,0x28281e2e34df1182,0x242442a242a4a422,0x49baa44466477746,0x1ba242a4a444284,0xb664006647770604,9]) (by decide +kernel)
def n30_d6_9 := decStates n30_I wBank 10 192 [0x749d000be3a0005f,0x2001b45c004003,0xfa19802001f433,0x6c01000fa0a8020,0x8007d0ac01000fa,0x3e816008007d0100,0x4003e83800800,0x8007d004002e84,0x3e870008007d078,0x8004003e8960080,0x2001d41e00400368,0x7210002001d40b00,0x401000f20a802001,0x38001743f000ba0d,0x51d000ba240005d4,0x3c038007d01c002e,0x4002f810038007d0,0x7a0016c51000be24,0x4e1000be29000572,0x3e180005b0c0002f,0x7b0a4002ddbe001,0x40198007b0543300,0x40039896198007b0,0x5b178002d84019,0x4002f8ca0017da30,0x720017d5d000bea1,0x4180009e490005f1,0x380200077060002f,0x4002b81002000770,0x420017c40000ae65,0x450000be220005f1,0x3e068005f15c002f,0x5f0e4002f8b4001,0x2fbdc0017c1a00,0x17c0b000be1f0,0x3b000be380005f1b,0x6618005fb80002f8,0x5f204002f9bc0017,0x2f87a0017ee1000,0x17dc3000be5b00,0xbe720005f078,0x2800057110002b81,0x7068002b8ae0015c,0xf038001dc0b000a,0xae04038001dc,0x1dc1e080003b8e,0x2db480016c08080,0x16c22000b62780,0x2d82a3c8007b528,0x1ec15000b64600,0x60402a001ec1e054,0x5d0e8002e8360016,0x2e91600174c4000,0x17443000ba5380,0x2000ba068005d314,0x1f0007d0e4002e8b,0x5000ba1f0005d070,0xe0005d02c002e8a,0x5000f20f038001f4,0x30bde5fb887e0e02,0xfc507c0bef78fc,0x114102f80208175f,0x58520817c5c040be,0x17c33040be148205,0x40bf718205f08810,0x205f010102f8560,0x102f8380817c44,0xbe1c0205f0407e1,0x205b020102f89608,0x58f1f83808174220,0x741f87458174b01f,0x111cbe4e8fee41f8,0x1c88e5f010472b80,0x396c0811cbe238fc,0x176e61fdca3f4f04,0x4cc2edce3f004e3,0x345d97c08330be0,0x3f748fee81f9763f,0x23f1c1f12f809751,0x4298be0094c5d7c,0x6038027d020a62f8,0x24004be038025d02,0x6f98025f7c8012f9,0x5f370012f91e0096,0x12f8a40095c52004,0x96c34004be5480,0x4004f64d0025f0d0,0x5b0805c004f60d8b,0x1379ba0096c29004,0x1b0cc01358161980,0x6009ec200cc01358,0x1278bc0096c200c,0x19c004be328]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_9 : LevelN true n30_T 6 n30_d6_9 := n30_g6 (decHints n30_P 3589 [0x6b11f12262df429b,0x5027b5df624b8502,0xf13182df255df020,0x24b3234b3208085d,0x65df111e2e62df2e,0x65df002a55df2222,0x3df955df2b55df03,0xd55dfc55df01e2aa,0x87d5df1f62df8302,0xe55dfa82dfb65df1,0xf00663df0c3e6df2,0x7f165df0049fa55d,0xfb55df00453df13c,0x2021132365df0002,0xf1e13f60df365df0,0xffd6df1c285df596,0x5095df604df5ef2d,0x14df521b3bba3df5,0xf05218735df34500,0x838389f565dfc55d,0x88511181e21e83,0xf3221e08551e8118,0x34df11ed5df1423d,0x3df0b10123fe3dfd,0xdf164df13202133f,0x3df88811225e8ef3,0xf3df2e8d34df828,0x23e822282dfc65df,0x2e8704df88858882,0x5df004d3df8ba3df,0x6b7c6b6d6df59f95,0xdf2200835df0206b,0x65df02263df05175,0x3df0353df0a34dfc,0xd55dfe55df2e07c,0x6df9e84e6df881e,0xd5df800663df8886,0xdf1e088f85df2e8e,0xf7e8384c83ebff65,0xf88118008881d06d,0xf1e088095df8453d,0x441b3434302f075d,0x44084113e41a101b,0x56664e2929894408,0x825522211006286,0x51115e2322383200,0xf1182211222b2812,0x432208255222e34d,0x4770477702408343,0x8382e08041e01100,0x81553e83523df883,0x18fc81188606df0c,0xdf08855888f34df1,0xdf623df3382df175,0xdf308f34df181706,0xb0264df1806df723,0xf2011f16df421b23,0xe6df4200080bb16d,0x126df1521b823dfa,0x42949402008763df,0xf1b2442449923df,0x44df33400700841,0x2429494044b80440,0x6641e06000402249,0x1bf0400144df114,0xb1600b114292041e,0x3c26544423c02080,0x1b1b21b6b020221b,0x281b1ba23df1b23c,0x81b42815df42401b,0xb236df1b22622dbf,0x3df821b1b2244df1,0x92836b2423251f2d,0x5df6551e2922294b,0xb226622896df277,0x2855df2552220b11,0x42a6df46b1b24b22,0x2904a75dfa55df62,0xc55df5263a6df26b,0x64a6df6b29c82df4,0xe24b492df4e54df7,0x2875df05002026b2,0xd55dfe55df1e02,0x242949400d82df02,0x4664404065424429,0x5df4442344df1144,0x44292429494442f5,0x1144466447406542,0x2b344284442444df,0x51414b56df61721b,0x2b8f6df400065df0,0x805449b416863df7,0x9f6df1e04062023b,0xf6124963df721b2b,0xb4200165df0b656d,0x5df622a6df521b24,0x23b43402875df026,0x7700042423b02324,0x1e00b1856df42047,0x40002004000365df,0x141721b234375df0,0x365df80b11451,0x6df114df04575df2,0x117a6dfb23df38e5,0x9497f1df5e3df0b1,0x6660644654244294,0x4002465df0440110,0x401a1044842441b4,0x3d3df804404111,0x23df30250212b223,0x9505893df18a6dfc,0x2df25055265b1b22,0xdfdb450706029248,0x104a63df9a6dfd23,0x804d73df0bc66df0,0x5023b8040002023b,0x1b5262b0429041e0,0x6df42023b232b232,0x800bc76df0b1f7,0xdf5aa6dfe23df1c8,0x172b308e73df5804,0xb292565df0b12114,0x1ba6dff23df3526f,0x72b3040104544df1,0x172b30889b614141,0x8665df854df61414,0xf114644df1602940,0x744df1102308d54d,0x2b234080464df114,0x2df290889ba14141,0x8a54df11462c236,0xb54dfa1412b2326b,0x710146ca6df29408,0x141da6df3d30889b,0x4df7106fb290889b,0x464df1fb50f308c5,0x93df88855221e808,0xb3e29294b91e0119,0x1122662975df6554,0xf0022765df055022,0x293b92292df2482d,0x6621e06052202922,0xe0844df11c45df00,0xe24b2000865df051,0x226626b655400204,0xdf0022944dfd45df,0x21e86b21b0022a65,0x80b8904df888552,0xdf004d3df8e73df0,0x2e24b80614df8514,0xb0b22662a75df655,0x935df002b65df000,0xf020175dfc65df41,0x342020175df1a35d,0x41b40232b41b34,0x44df114006047770,0x41b343400080400a,0x477700041b40232b,0x400b44df1140010,0x340c1df4000d65df,0x46b40232b42bcb4,0x1400f63df0477700,0xe65df041e00b1,0x242423c4244675df,0x4006047770004240,0x80400c44df4f86df,0xf46b1b2baf6df000,0xf96df963df242a6d,0x4a75dff65dfd44df,0x42b41bbf6df41b40,0x60477700041b402,0x804000b46a6df40,0x40242b423c41b400,0xf4da6df400604042,0xf6df00080400e44d,0x44df44116f333dfc,0xf1433dfdf6df088e,0x32b424c43408664d,0x3df0477700042402,0x8041e00b11400b6,0xf2202322233b322e,0x1baf001023e0ff0d,0x3b91e08050054df1,0x66206052202929,0x343431e080050011,0x840110040042402,0x2e04777004054400,0x2445004000c75df4,0xb424400fd4df0224,0x154df40042e0421,0x2949490d75df400,0x204011000466406,0x13dfad6df0f75df4,0x515df252df0c4dff,0x3df363dfb85dff5f,0x485df0585dfa3fd7,0x5582dfa85dfb34df,0x23df2bd6df21e50,0x2352df1c4df533df,0x3df0ac6df0c85df2,0x254dff45df2e046,0x23dfcd6df560f050,0x5d85df52452df51,0x14df560f5185df7e,0xc4df223dfdd6df09,0x3dfe85df22552df2,0xdf304df985df0056,0x244003e5c34df785,0x400b4040042e0224,0xf5323dfed6df096f,0x5e73df5f85df652d,0x5df55a04df5404df,0x400400544096f528,0x33df096f04a14df0,0x785dfe14dfbc6df6,0x44907df41b0985df,0x6dff14df04000402,0x2a4a40e85df044bc,0x7066477060408a24,0x3000840009b11407,0x2a22a8a26b255022,0xb11401106776553e,0x5506265b81e28559,0x2777865522a2a225,0x2855229b00406606,0xe81080851a04e833,0x651520f0b0b88551,0x5b68aa5df68256df,0x928ba5df65b5b667,0xf655372dfe94df92,0xb110b211265b746d,0xb0b55a72df9a5df0,0x72df80a0df395df0,0x2dfd95df0b060060,0xf6785517761771b8,0x95df576170df895d,0xda5df40014170df9,0xdf5804df05550188,0x95df527720678b35,0x765588a2a27a0dfa,0xb8559b004011067,0xd54df778670b89b0,0x8464df10011e3df8,0x4f4df32b32b6e3df,0x40150577155932df,0x3a5df0b0b1e50b00,0x504df00752df5fbf,0x2a2a450b55a04df5,0x664777060770240,0x41c1df41e09b1140,0x6042e02402a42a4a,0x9b114006647770,0x2c1df40000b5df04,0xe8f2202322233b32,0x4df11baf001023e0,0xe00b5df00e8f0005,0xa9ba23c1df1b5df1,0x9b222462df3e2a22,0x7651d0df000229b2,0x211f29baa4011067,0x2a41e22b5df3b5df,0x647770606602402a,0x2a2a21e09b114006,0x627777b5df656622,0x82df2e29b7740660,0x8511421b392df26,0x441b04cb5df20810,0x440411401a10442,0x2a2a42e05050b400,0x664777061e0240,0xb11fb0b41e09b114,0x2421b40b409b5df9,0xf4fb4006041e0240,0x3a34c1df41e0f44d,0x61777461131a243a,0x243a3a3111447746,0x770661777060101a,0x2333000140001e10,0x812616161331233,0x4111e05561862111,0xb621b1e2a222a1ba,0x220224aa46627771,0x12082251114e2823,0xb1fb50f1e2552821,0x506262b229282a11,0x6553e2a20a8a0255,0x20b1180660627778,0x5e3a223a3a328552,0x3113055066377786,0x808a282a8a23355,0x4400466466877706,0x5550626fb2980060,0x77865522a222a8a2,0x5522011006606627,0x717072208883028,0x1e05587700100080,0xf080602fb8001044,0xc06df1c403df6e6d,0xdf82e308fa3df585,0x181e1331381e3503,0xfa3df5581e1d06df,0x3df3118111081818,0xb010011416df1160,0x62381026b53aaf21,0x3df839393201014,0x3381f2e311e397,0x3000b3df8526df87,0x7504290303304b83,0x2920b01555df4564,0x101bf84554604554,0x13092239393200b1,0x6611e06455401130,0x3df110012e01bf00,0x76bce6df21000d6,0x332329f001755df5,0x110184c16562df,0x3803df824c832221,0xdf122df082384c83,0xe36df861e1228915,0xf814d5df221b3df8,0x1c2bc5df2112083d,0x381026b420e4df32,0xdf2291618d96df12,0x1692df9c3df76e96,0x1113313392239393,0xb3df550b66110106,0xb1121112855df122,0x1331339223939310,0x3df5586611710611,0x72df11211128123b,0x1955df0ba56df1,0x1026b1e23024b1,0xb55df0200010777,0x1e23024bb51df002,0xf00777001002026b,0xdfc55df002008c3d,0x901e82df021e0d55,0x5df0ac3df76726b2,0x22393931f82df1e5,0x1dc5df6111331339,0x112455466117b6df,0xdf11121112f55df1,0x20b206b300b0b5c1,0x4077700b7700120b,0xb1e0065df00b004,0x56653df72b1bc9f0,0x8018441]) (by decide +kernel)
def n30_d6_10 := decStates n30_I wBank 10 192 [0x7c5f004be4d8025f,0x4be0c0024f388012,0x3c380100137be800,0x1960097c08010013,0x7c80004be200025f,0x4be5a8025f188012,0x25f110012f8c200,0x4012fb940097c500,0x1a0093c9f004be2b,0x5f5004be1c8025f0,0x3ee28025f068012f,0x26f02c012f8ba009,0x3e360024f0e00b00,0x24f0ec01278e0009,0x12b83c0093cc300,0x60096c4f004b62b8,0x42004b6110025b25,0x96c1b26c013db,0x18004d60a8025b23,0x25b02c1b004f60d8,0x1a04036009ec1b00,0x25d0e8012e874009,0x12e9cc00974b400,0x60097437004ba228,0x40004ba630025d10,0x22e8025d188012e8,0x3802c013e8aa0097,0x7758fc3806c013c8,0x4587e5fbb47f760f,0x7bb83f2f8bc1f96c,0x2f8081f97c2b0fcb,0x78fc200fcbe0e07e,0x17eef1f89e1f96c3,0x20ba020905f0111c,0x905d200482e8082,0x7ef01ea7a2416461,0x25fbc87f788fdec1,0x72f8580397c0447,0x39bc0401cbe158,0x72f8160397c0801,0x6038fc2001cbe0e0,0x80b0073d8580396,0x21580e5d0b0072e8,0x801007368080397,0x20e00e5d02c072e8,0x3964071e8400397,0x31e8101600e790b0,0x21885f0103a2fde,0x20fc0422cbe520fc,0x1685f7c87f7a8fef,0x124f7cc7f7b0fc08,0x481124be248fc041,0x7ee60925b020492f,0x2297c08144be288,0x372b07e0408a5f01,0x315c8f1d97a3b2b0,0x15ef71fbec3f149f,0x48b6100a45b01052,0xa45308052298962,0x705f2a47ed90fc4b,0xe12d8085397c04b,0x422fa063fbe47e10,0x42116c08108be6c8,0x4c17de11fdf43f50,0x74cc7ee31305b324,0xec301f9be3fbec7,0x683f0f07e1e0bc30,0x65b010372f8683b0,0x7c1f87a1b96c1a0d,0x4bf4be4d0fd511fd,0x40865f010432f80,0x30345c2f9d4b116c,0x2d8441496c61bf8b,0x19ec0d3a0be02052,0x1f8082f16c200103,0x59ca5f034e52fb80,0x17eff1f8083293c3,0x647e0c1f24f02114,0x4bf800be5f6ec7e7,0x7eae8fc931f8102f,0x6710fc044e0bed98,0xa97c921f8086297,0x78]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_10 : LevelN true n30_T 6 n30_d6_10 := n30_g6 (decHints n30_P 4453 [0xdf6514753df72b1b,0x5142721b39f04f46,0xdf12320084156df1,0x2223b3b322061d96,0x700012223b202303,0x40ba56df40020277,0x32021e0365df0100,0xd56df00020106102,0x5514903df385f3df,0x46429af1df7e3df4,0x3df30465df45050,0x8084166df050414a,0xdf453b414236d3df,0x76df410231084266,0xb3100084366df45f,0x3234466df4524172,0x83b5544b3df512b2,0x19b6dfb03df31010,0x32290805045b3df5,0x5df05046b3df565b,0x572bff6df0210876,0x5df6029018465154,0xc3df5547b3df55c4,0xf322910b08865df5,0xf05748b3df56ab6d,0x223e800b2108965d,0x5adb085586df52e8,0x3b11080b0183df80,0x8015149b3df5502,0x384a535852b21c8,0x5585d45df62b0329,0xb2108a65dfeb3df,0x84750586bb6df291,0xf1c0018002023b08,0x184585cb6dfc03d,0x206b300b0b9f3df8,0xf07770550b770012,0xfb290000b000565d,0x65df4c3df75050b6,0x551811133183008b,0x11301306b3110018,0x665df0044177700,0x184418111331832e,0x9393111001283df8,0x1e06011301309223,0x6c3df55c45df661,0x5df0001000865df0,0x3013032b6b2e31cc,0x86df410177700011,0xd65df1e04b4f8,0x2b88007df8880001,0x177700088802808,0xb000800080045546,0x23032b0b2bcb0b32,0x420277700016b0b0,0x1000e65df00455,0x22023032224c8320,0x96df46017770003,0x7df000300080048,0x753df18d96df42b1,0x7df81b839f4196df,0x88802801b2b8820,0x485a6df460177700,0x3c81b20008000800,0x82202801b2b82,0xe048aa6df4101777,0xdf0b4b2000800081,0xb26b04b2b0b2307,0x42020000b026b0b2,0x5df00b0040b2b6df,0xdf407dfb9f002007,0x8320884885f4fe03,0x10122023032b824c,0x80048cb6df460,0xff3df1f03df30001,0x1e022e03223b3208,0xfc5df823e0103232,0x3222e39e0ca3df8,0xaf1013e013113013,0xf00ab3df8d3c6dfb,0xc5df2e0111e00b5d,0x302223b26c1df11e,0x800055200acf2202,0x113013023001000,0xb001008005566106,0x552000b22023023,0x130223330010080,0xdf1e055661060113,0xb2100010111e01d5,0xb001e4df02302223,0x22e04b2df223b223,0x1230010003300044,0x1000550166106300,0xdf311e06d5df1000,0x6f1fd5df11e31ff2,0xd3dfda3df8d5df07,0xe31003df31103e16,0x93dfcd5df10e5df2,0xe13e0ea3df9d5dfd,0x3df103df25e6df21,0x2233852df7c4df01,0x53df0cc6df01e5df,0x221e0bb3df055df5,0x1e03001e23b20111,0x13df10010000b442,0x9d5dfcf3dfdc6df1,0xf0130030b30cd5df,0xdf3df00b000bdc6d,0xa283a3a30100e5df,0x5546617706010130,0x3a3a310080007704,0x67761113313233a2,0x3a31121b01104554,0x46177786113133a,0x3934e14412066040,0x1455461161131339,0xf6717c1df111443e,0xf413e5df17613e5d,0x84088e5df400d76d,0x3df7780673c35df4,0x133a3a30c3df845c,0x4011040046776113,0x4177111313e3114,0x3a31e14411011040,0x77706010130a283a,0x80007704554661,0xb80080412f2df31,0x3df328280824143,0x128281ae5df2e312,0xe31239af1e19af3e,0x3233123be13e2124,0xb5e13e2121e32233,0x23223222325e12b2,0x2e21113113323232,0x11ae5df22114e211,0x1e3131e11e3ac1df,0x20a3a0de142245e1,0x777861113313233a,0xe128120660455461,0x1133133a223a3a31,0x1104554661777861,0x133a223a3a311280,0x55066177786113,0x50441e12811066,0xf2e180c161712b38,0xe5df18167291be5d,0xf76df414ee2df31b,0x73df8006df810b08,0xe2df37d3df383df1,0x8e3df483df54514f,0xb6df0f2df1ccf1df,0x5023bfc15580585d,0xd35df29fc5893df0,0x175df10c27720673,0x31ce5df1c3df5585,0x8611311e3a283a3a,0xe101100550661777,0x7df8381e1fc5581,0x61e188383832b885,0x10c8011008db6df0,0x118683df8216df81,0x3360dfee5df8d3df,0xf39e3df11011f2df,0xe18111e313314e2d,0x8f5df1e10c10c183,0x32e19f5df10c0c55,0x16610c62e315e2df,0xc558f5df1110c811,0x2df32e19f5df10c0,0xdf81f06df15e316e,0xdfbf5df173df8ff5,0x1e157e17d3df1383,0x16df11e317e2df35,0x2e18e3df483df510,0x6df15ef1df1df1df,0x5df952df58e2df7e,0xc55585116df35333,0xdf5bf5df5551515f,0x9e2df8e6df511ef5,0xdf353435dfa52df5,0x51515793df005216,0xae2df3511ef5df55,0xf10c2e3e35df5331,0x1113c3df5585175d,0x2e1106df153e1515,0xe3131e13be2df1e3,0xc558111316df3e11,0xe2df89e6df38de1f,0xf0c3415df315df3c,0x33c8f3615df3b12d,0x3df8116df8111311,0xc506df8d3df11868,0x6dfa06df0cd51df0,0xf06df0c460df1190,0x333de2df3bc1df11,0x6df019e3df11311,0x16df0c11e06df1b,0x321e3111bc1df111,0x211123e11e3131e1,0xdf014f0bafde1255,0x11df0df40db04ec5,0x3a3331031f046af0,0xfb75df101011131a,0x1777516df611883d,0x1df0110110055066,0x2a3ba214046f0453,0x7060070702202a22,0x3ba21e0411466277,0x77063e02202a222a,0x21b1b1e043346627,0x221b222a24a1ba22,0x104aa46776220101,0xa716df300f5df501,0x1301a223a3a31b01,0x5466177706006060,0x16131a3a3141e045,0x6047746177746146,0x2441b0b1b1e14106,0x410b04a100b40440,0x2202a222a3ba23e,0xe04114662777063e,0xdf30001000123441,0xb411fb01f5df3b2,0x2b0b2607df0b4b24,0xbfb46023e022024b,0x2abe6dfa2441e045,0x52df8c4dfa20b2df,0xdf55501012f5df1b,0x77226df69d3df0d5,0x110011066743df7,0xf2f5df511b2df344,0x4e16df011fbae3d,0x5326df40104631df,0xf010f16df103f5df,0x4df09a49a9a9326d,0x31e0707032e9002e,0xe031130066977060,0x921e91e01e390092,0x931e92e03e4df090,0x91e01e396e036e0,0x9939e96999699009,0x9993030330804090,0x96990091e31e9000,0x80909988f39e9699,0x92e3003e90303080,0x4611037f043193,0x3a31141e14146610,0x116617746787431a,0x703301a3a32e1414,0x1006617706010070,0x939331e10010001e,0x1611616114037f04,0x4141106160406411,0x7700f35df0295945,0x10511466542e61e0,0x1661e07703939333,0x2e01e1f63df04001,0xdf02095941e06604,0x6669e091132e0045,0x193932e011e05114,0x3df2e01e1de0301e,0x702202a2a2666e6,0x6627706000c75df7,0xa5a2200020001551,0x6577060050707005,0x1045050077065566,0x5716041df0127680,0x771300145df0313,0x10001e610100141e,0x40b1b41ba2424a41,0x4466477746a48a4a,0xe4df42a2424a49b4,0x746a2a421b421e44,0xdf449baa44466477,0x6df0821b8e4df133,0xb9e4df50f9b1410c,0x41b4e33df1fb0821,0x4400015df0242b42,0xf4006043e02b1b42,0xa2a400d33df40c6d,0x4777063e021b2402,0xa40b4009b1140066,0x2a2221b222a2221b,0x224aa46627771b6a,0x45851c6df03d03df,0x820232b822c83230,0x81c6df46033e02b2,0xf33a2833a3331e04,0xa1313347f333de4d,0x550663777863a1,0x3b202a2223ba2011,0x114662777063e022,0x402a42a4a4441e04,0xd5df040064060602,0xb11400647770601,0xa47a3ca722200400,0x242422662df42422,0xa222d5df551e2656,0xb0660a271b773ca,0x6b26b21b26b20b11,0xc1b7226d2df23c22,0x15df221bd22df723,0x81b21b23c1b221ba,0x2dbf87c6df21b282,0x1bad3df2823d5df8,0x36dfd26df22036df,0x6df1be92df940df3,0x3b321e0cc1df1b43,0x2ee032321e020322,0xe0c92df0b936df0b,0x11301a223a3a3021,0x461777061e060603,0x10b0211e01000455,0x3131a27a3a7230b1,0x1616113321762df1,0x54a178774caa1122,0x16b16b1061600245,0x237d2df24c32122e,0x5df23222df724c37,0x1283211234c323b1,0xdfa26df211828281,0x6dfa92df151dff36,0xc36df2211736df83,0x41731df0dc1df11,0xdf1e26010b0351df,0x664b00204b4e2cd2,0xf228c5df2d0f5252,0x36df2221b225d5d,0x2a36dfb36df2223c,0x311ec1df146df662,0x322c2333dd2df233,0x111211d4f2660013,0x114c1211122b26df,0x3a43a3a366bd1df1,0x3006776033e01e30,0x2a22a3ba23300311,0xd75df1e02223b20,0x6df1e03553677600,0xdf22a25a1ca20b44,0x12221c221c22ee4,0x5a677622e75df201,0xfa8030423b0110a5,0x141df030423bfe4d,0xf23b0f4df646df3a,0x101c1446df306f5d,0x10332b1311646df0,0xe611792df4141010,0x123670bd66df0602,0x5529393925333533,0x93931336e1751112,0x75155b250b72df01,0x4166161161771715,0x821df20b939331e1,0xf51e152e161610b2,0xbe66df7606386d,0xdf476245df272df6,0x1df2493933111092,0x2541e142e1616492,0x557676226465a2a5,0x57711760065986df,0x4576751575557576,0x1744744754ecf455,0x5a3a33111441174a,0x1611157167576080,0x5b07f5df14766761,0x32423b43440d4df4,0xd5f448f04040b0b,0x5b4440b472417471,0x42a4a441b4440b44,0x74674766486464a2,0xa402445b4440b444,0x640606024a242a4,0x746707606d5df040,0x5df5b11400200400,0x8f5df5b1427fb08f,0x5b1d4df5b1427fb0,0x665685bb45dfa2a2,0x1df5b5b7676746df,0x5b7447117b7f5b85,0x22a2a202445b77,0x7267076006060,0xb110b70666072002,0x13a223a3a301300,0x1000f75df610606,0x5421000107167076,0x931df040b10045,0x161a3a3313378046,0xd96df76112085df6,0x55722e1e96df7167,0xf0460a31df006607,0xa222a4ba2227441d,0x76227d5df2556562,0xf23a6df72672a6df,0x20c7117066024a6d,0x76721656df727]) (by decide +kernel)
def n30_d6_11 := decStates n30_I wBank 10 178 [0x7c640609e020304f,0x47e040304f190182,0x3e0218c5f7d07f80,0x1597dbc1f8160d9,0xb0acbe068565f11,0x6700085f650042f8,0x5f184042fa200217,0x42f8a00217c44010,0x217cb7010befb80,0x1010be2b8085f7e0,0x2c8085fc08042f87,0x7068042f8ee0217d,0x2fbf20217f03010b,0x21bc55010be47008,0x2f8160217c081540,0x213c70010be0e008,0x109e408084f30c0,0x20084f078042796c,0x15c042b8100213ce,0x38340215c39010ae,0x2c042b8102a8087,0x6008670201c010ee,0x3f07e38008570201,0x7d401fe083f7707e,0x402f8882017f051,0x7e309005f1007e0e,0x1fa823fc1c7f830,0x4247e700fc621fe1,0x7f0b1fe143f4407f,0x3f6b47e5f8fc441,0x3f4187e5ba0c5fc3,0x117de01fe1a3f7dc,0x17df81fa243f15d1,0x34be0e01a5f0e40d,0x1a3fc380d2f8400,0x7c38034be1d81a5f,0x49e0401a5f12c0d2,0x7ee98fc5a1f81006,0x60419e4f6f87e1c8,0x1fe203fc3c7eea0f,0x78f03f068782fbea,0x7ef68ff111f8ee3,0x3e1f0fc0b0f8bf89,0x45f0203e278101f1,0x5f1747e470fc1c23,0x2cbe058fc08154,0x1d8385f12c0b2f87,0x48ff131f83c0e17c,0x206c278e03617cc,0x7f161fe2a3fc507e,0x457448ae320fddd1,0x36020445b0104f2d,0x25b0108c2d810111,0x152d83c0a96c0405,0x60d96c0406cb6040,0x80b0b6040365b02,0x60d0565b1402b2d8,0x3d0f42b2d99a1596,0x50103a2ee303dc5c,0x2e8c21d174800e8b,0x616810130bc02270,0x130b4110985e0a44,0x8545e7242a2f044,0x4003e06a151782,0x1f835004003e042,0x4042001f81e0840,0x1000f410042001d8,0x7e07021000f80a84,0x61a8027e06c35004,0x13d0401a8027e02,0x65c1f0072f0361a8,0x212f396249787c01,0x61a97815084b40a8,0x1b0d4b40586a5e06,0x45f0304ec64652f0,0x17c0c17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_11 : LevelN true n30_T 6 n30_d6_11 := n30_g6 (decHints n30_P 3389 [0x432340b0b42d4df,0x74710b40d5f448f4,0xb745b7474447241,0x7dffb3d4df11444,0xf375df3232522df7,0xf5dfaf5dfbe5df8b,0xb95ffb0fb3df0109,0x720d17fb71951dff,0x7df0b5b4440b40b,0xb95f17fb01722df8,0xdf33171170b0b450,0x5df1be5df3113622,0x1711fb1fb010109f,0x3a33115b14447211,0x144767616616141a,0x1417111774477411,0x60060600013a3a30,0x5542100010716707,0x60c31df076067704,0xcf7171147161df04,0xa56df76715f46df2,0xb7616162e1a3a331,0xfb7557111fb7167f,0x5056df7614711177,0x741956df757256df,0x1370df0b731f70b6,0x56df71715156df67,0xb30b862df470dfa,0x41615b1410141a41,0x15df410141a1410b,0x61cbf0417115b63d,0xf1a83df185df51e1,0x11b1455b0df215bc,0x165111b11b643116,0xf15a02df48041501,0x5741df1b83df285d,0x758f431151546f15,0x3e10033314114117,0x3141141133314114,0xe143e14e56df8433,0x3331411411663141,0x3114902df141e145,0xe21df0c45df9393,0xf4d4df1115110606,0x3df185df0022c52d,0x311552b0df0b00be,0xf3345df33318d2df,0x6f21dfd45df1eb6d,0xb11151e11b11b61,0x52df5d4df51b02df,0x3dfbf5df8800f0bd,0x1df0b550bd56dfb8,0xb51c02df51155584,0x5445535dfe52df50,0x1555802df5c41df5,0x331e15116668f0b3,0x176769bf40804a3a,0xa9a99141e147771e,0x11176764b4080499,0x760504a3a331e177,0x4a3a331e17711176,0xe100111767684080,0x1176760804a3a331,0xa3318840101e1661,0x11767611840804a3,0x41223962df111001,0x4020433a3a3311a1,0x804a3a338e176762,0x804a3a336e176760,0xa301e16611176760,0x16611e076761e0a3,0x76013e033a3a301e,0x508a3a334e11e076,0xe100101107676110,0x76763e033a3a301,0x80815ba3a334e11e,0x67115b15b7676160,0xa3a33301e166176,0xe31233e10076765e,0x767611050252a3a1,0x76050858a3a336e1,0xa3a253311002e176,0x761605085475dfa3,0x1771714111411576,0x760804a2a446d4df,0xa2a4425444717176,0x4471714476760101,0x804a2a2dbdb55154,0x881e501017676880,0x1017676a8a4a2a2,0x5e0a5a25205500db,0x22511db50b007676,0x5a25a5a252555225,0xadb557576765655a,0x3a3315115161615a,0x6161767610b0804a,0x1a3a331155111611,0x6116161767678741,0xdf60ff83df166111,0x150a3f551500bce3,0xb445df92f0b46f00,0x2c3df9c5dfa85dfd,0xdbdb670b17715076,0x880804a3f60fa2a2,0xb0502e501017676,0xfdf5df093df57688,0xdf5741df50b1ce3d,0x783df555715dff52,0x1e5cf5df58193df5,0x2025641df55510b1,0xe0585df00a2a2220,0xe0ad5df2e0585df2,0x6b511db1e076761,0x767600707004a2a2,0x5a25205566db0707,0xb0076764e052e05a,0x4a5a25205511db50,0x7676007070741e0,0x13e3511db5c56df0,0x222a2a22231b351,0x3e51512276762202,0x760505051ba5a23b,0x23b3b511250b5576,0xe515176760303a2a,0x76030352a5a25223,0x45df5113b50b5576,0x3a33151156111b65,0x6161767610b0808a,0xdf13119d2df31551,0x81fb6dfa7a734a62,0x111b7a7a1a1b1080,0x3343312316616161,0xa7a1a05023a7a757,0x54225221aa111757,0x5aa5a2524a7a7574,0xa3015110b5557a7a,0x51616176761e0a3,0x2051550b0ef5df0,0x76764e096f22a2a2,0xef5df0055515100,0x1e52062df5bcf51,0x450b0df551155050,0xa2a2162dfcd4df10,0x5501017676010144,0x22a2a202020110,0xf1e076f000885df0,0x515100767600076,0xf76df510006df1e,0x1515558a5a21c501,0x11050b5576765010,0xdf05366dfd56df10,0x25466df761500f76,0xd76df1b76df0577,0xf1c76df0e56df501,0x22a2a202010f76d,0x5551510076763e,0x501015158a5a21c5,0x561011050b557676,0x106df1ce5df31711,0xa3a3311415117711,0x1476761641040814,0x3a30176674161611,0x161767601707000a,0x5052a5a22570076,0x9711750b55767605,0x7676050854ba9a99,0xfa5a2fb571173399,0x767650101515575d,0x317141775540b455,0xe21df0c45df9393,0x1e151106061cc5df,0x1e7f4066f044e315,0x5f4df41e141e1717,0x710231df0432b344,0x1333411454114474,0xdf1de5df5675df31,0x1471751101010306,0x441b1b441b111511,0x44474740f9f48040,0x4421b441b440b45b,0x474740e31df48040,0x5df447a6df45b44,0xc6df1b21b2c22dfe,0xdd3df8ed5df816fb,0xdf080606df706df8,0x6df560dff96dfdd3,0xf445b0fb0447272a,0x6df81b21b2fbf05d,0xee3df080606df80,0x3f47a6df47270efb,0x344115df44d3f5bd,0x740f31df48040432,0x6df41145b4114474,0x22df215df374df9c,0x93df8095df832320,0xf010d06dfc06df82,0x96dff4fdc6df293d,0xdf717d96dfe51df1,0x1100b0b882cf2b6,0x10d06df18311333,0x5b1114717fb1fb01,0x6df1811311333111,0x4717fb1fb0101031,0xb1e299221115b111,0x696df496df2e2664,0x222896df796df222,0x1166223b6df4b6df,0x266477274242e277,0x223cc96df2221b2e,0xf66225b6df6b6df2,0x61333111d1dfeb6d,0x7b6df14111444126,0xc2c3332366774111,0x596df12667713322,0xf1114c12c1112c2c,0x1e31e012e066cd1d,0x12e01e102fe01e1,0x2e102fe01e11e31e,0x5df0241df0baf2e3,0x1011ec5dfef0df1b,0x2d1df2e12d1df110,0x101122202024e31,0x23b62df1311237e1,0x20222111e322333,0x9336e102b0103e12,0x411140616040693,0x8a841e14110931df,0x331b95c5c9551e8a,0xfe90b8559b331b1b,0xe35e91e34b554b04,0x55c5c535c5c3a3a6,0x99393391e3535353,0x3cb5c3cb53cb3cb3,0x6df55c5c52e353cb,0x30b330b393df55fc,0x4845330b5c335553,0x499447f6df44921b,0x33df1b48441b9b44,0x4449944bf6df449a,0x1b441bed3df8449b,0xb9b33df1b1b81b44,0x1b991b1b207df6b1,0x1e8333881e1b9b0e,0x33884e6df3e6df83,0x4df454df833883b8,0x83b888ed6df2e835,0x4b4b782df6d6df3e,0x383b1e8333883338,0xe83b888fd6df3e83,0xdf3d4b4b882df7c3,0xf50f3b889b343cf6,0x4b43b8864df3df6d,0x4554df4449944924,0x4b44b4b6d6df244b,0xdf8444b1e49d6df4,0xdf4449442b1b4af0,0xdf84448654df4cf6,0xf4424441b441bfd3,0xf4024df3b2e4907d,0x3bdd6df8441b754d,0x3df33b4b4b93832,0x81b88953df407dfc,0xbc3df86b896b23b3,0x30b4b30e6df3b87c,0x8407df89332b8833,0x493df8334b8cb3df,0x9238334b0b2e8338,0x81c1b9933507df38,0x93df88e6df89e31b,0xe6df333be2df8e35,0x593df87e6df83339,0xf4b0b93e23213fe3,0x1b331b994b4b607d,0x4481b1b2220e3b22,0xc4b3e6df4494984b,0xb3e424a4a3c1b443,0x339f6df499444b44,0xf4b44b44881b1b84,0xe6df84af0df8907d,0x43c3c0e3df4b84b4,0xc43c1b1b3c41b3c4,0x4af6df1e41b3c1b3,0x6d1df4df6df444cf,0x3a3a2e39393384b3,0xb34b2e36b36b3833,0x93b34b1bf51df6b1,0x3693df8fd6df8393,0x1c693df23236e6df,0x86b96b91c1ca2a2e,0xb883382333b0b0b8,0x4c4b3384b84b8334,0xc334c34c34c4c34c,0x1df6b107df34c334,0xb4b33307df0b6b06,0x930b583b50b330b4,0x92352e351e392c53,0x23b32c2c33535933,0x2c323b23b2333b33,0x32c3333b32c4b32c,0xdf0b2222c4b32c2c,0x33b33b032df0b707,0x92c2c392333b9393,0x1b23234b3e32c1e3,0xb2e32c1b0b807df,0xb33]) (by decide +kernel)
def n30_d6 : List (List Nat) := (((n30_d6_0 ++ (n30_d6_1 ++ n30_d6_2)) ++ (n30_d6_3 ++ (n30_d6_4 ++ n30_d6_5))) ++ ((n30_d6_6 ++ (n30_d6_7 ++ n30_d6_8)) ++ (n30_d6_9 ++ (n30_d6_10 ++ n30_d6_11))))
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := (LevelN_append (LevelN_append (LevelN_append n30_l6_0 (LevelN_append n30_l6_1 n30_l6_2)) (LevelN_append n30_l6_3 (LevelN_append n30_l6_4 n30_l6_5))) (LevelN_append (LevelN_append n30_l6_6 (LevelN_append n30_l6_7 n30_l6_8)) (LevelN_append n30_l6_9 (LevelN_append n30_l6_10 n30_l6_11))))
def n30_x6 := toC16 n30_d6
set_option maxHeartbeats 0 in
theorem n30_len6 : 2290 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n30_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 2290) (nx := n30_x6) hs n30_cfg n30_l6 n30_len6 rfl
def n30_d7_0 := decStates n30_I wBank 10 192 [0x4e3f014e72fe343f,0x78e8ff1c1fe363f3,0xf97c1d07c9f8f0f,0x607cbc0103e5f014,0x703e5e0181f2d00,0x718c1f2f0240f978,0x2f8020f93c0007cb,0x797c4807cba0083e,0x7cbe4003e5f0101,0x10a5f0e81f2e8c2,0x17c240749e428fc0,0x74be0283a5f0a01d,0x3a5f0181d2d8040,0x381d2f8460e97c56,0x280e93c0a074be0,0x7c14074ba0a03a5f,0x4be0183a5b1181d2,0x3a5f18c1d278240e,0x41d2e8020e97c000,0x560e97c330749e00,0x440074be0203a5f0,0x3e0e03a5f1101d2f,0xe93c1d1f8400e9,0x2090be028485f0e,0x6118485b018242d8,0x4f000242f8b61216,0x42f8021217c01090,0x2a0bc2b090b60204,0x497c28024be2a0fc,0x24be010124f0140,0x30125b008092b804,0x8c092f8ac0497c0,0x78140497c0e024be,0x16c46024be0a0125,0x24be090125f00c09,0x125f004092f8000,0x78092d9160497c3f,0x80497c2b024be2,0x7c1c024be0201257,0x9278123f080092,0x384497c4f024b604,0x28c17ca01f9123f0,0x5f5607e012325f01,0x5338be508fc02284,0x1f804ad17cce1f80,0x285057014282fab4,0x38282f0041417c0,0x38001417c120a0bc,0x17c010a0be000505,0x20be678505f01028,0x1145f020282f9621,0x7c0556cbe450fc04,0x4be0104a5f014252,0x1a0297c251f80212,0x406014be0100a5f1,0x3e2b00a5f018052d,0x25f08c052b846029,0x52f81c0297c5b01,0x40295c0a014be270,0x14014be0500a5d02,0x60180a5f118052f8,0x57048052f8060296,0x52f8da0297c12014,0x297c72014be3180,0x1014be0000a5d000,0x7400a5f170052f80,0x7394052f8660297c,0x2f8080297c2b014b,0x297c1c014be0680a,0xec052f80a3f0800,0x78960297c38014be,0x15c1c014ae0400a5,0x447e020225f08005,0x42697c0258cbe0,0x6c23134b60309a5b,0x4be0009a5f16c4d2,0x1a5b0104d2f80226,0x5161f808af97c2b1,0x3e030045b018022f,0x45f08c022f8ac011,0x22f81c0117c5b00,0x117c0a008be270,0x3008be230045f05,0x6090045f00c022d8,0x3c022f01e0117]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_0 : LevelN true n30_T 7 n30_d7_0 := n30_g7 (decHints n30_P 10735 [0x11014f8df01e1311,0x1161717161a08df2,0x3131e1321e31117b,0x55de125525e11e32,0x53f1df8525856c,0x35d12df5622df555,0xcd5111e515518583,0x111555855588561f,0x8dfdf7df1131a1a,0x9a8df11617171617,0xe11e3131e11e3111,0xf000300de10d5585,0x8df000607070602b,0x2e01005a8df0007a,0x104fe01e11e31e01,0x61e030a0a0001e,0x3a8df0066007077,0x1e11e31e012e010,0x18b21133e19e016e,0x18a8df1116171716,0x1321e3111f98df11,0xfe11e25e11e3131e,0x11015f8df01e1300,0x11717711611f7df2,0x31e11e3111bb1166,0xfe142245e11e31,0x10111311a101a1a,0x1e35e121e1a1ace1,0x11e3231ac132e132,0xe81df2152e11e21e,0x2c81df52121342df,0x2f1df220532df01e,0xb282b02df5525005,0x22122125d222aaae,0xb1e2dd3e2a8f11bc,0x92df14e25deb222e,0x83dfb43df1131bbd,0x2e1743df643df11f,0x1faaa3311273df15,0x11d1740df22bc239,0xd1311ec31cc3e12b,0xe1cc1ed13113b1f6,0xe163e1667e161664,0x923aaa923393aaa1,0x2112121e193e1393,0xe12b1112b4e1211e,0x100f21361dc3df3a,0x2aaa71f1f6f180f2,0x3f3107f133232323,0x2ac117ddc2dd2fdf,0x9a4df22236d11a1f,0x3323222322232223,0x33ea223484df2323,0x23232265f2e231e2,0x322333e232231cf2,0x223ec3310f1e3232,0x22322322238a6df2,0x23996df223233323,0xaaa31e233e2aaa22,0xe2322390f2232322,0x332f1e3232322335,0x1e3aaabe11eab1f3,0x1e1aaa1e3233e132,0xdf214122de1211e2,0x6df42121477df5e6,0x6df220947df0223e,0xb242c17df42002df,0x2fd3e2a222aaba21,0x26b125dab222ab1e,0x98f1142f2211222b,0x31e252fe4f225d22,0x10d7df02213b1e2,0xba32212121112122,0x2133222332a322a8,0x18b3232217d22323,0xf8940df82126b21e,0x1211e252f2122181,0x1d7df0113b3b1312,0x11b7df110018b210,0x3a223a3a311ea7df,0x121332dc13113233,0xf42f1e12b16b1e13,0x2e12e4f1288fbcb2,0x11311ed11f4f1e12,0xf111fe7df8e12bf2,0x32e1321e3111ee7d,0x1132e11e323180f1,0x113ee1211e211121,0xe7df116f8dfb08df,0x7b178df2e1de7dfc,0x1110f31141478df1,0x2fa3a3a20b3a1f13,0xf4f24d242f131133,0xf21131cc2e1cc4e1,0xf2e1ee7df2117f8d,0xe1e98df1117be98d,0xa3a22371f1311232,0xe12e2131133223a3,0x18f8df21131e1aa7,0x1e98df7e1fe7df21,0xf13112311bbe98df,0x1a3a3a22333223f6,0x2e12b2b6e12e2131,0x101118b2113111aa,0xf8df1118f8df2e10,0xf132e1321e31117,0xe22e132e11e32310,0xf244ab1b44de1211,0x4bf6df847c448c6d,0x4017df440f37df04,0x3434237df4b17df4,0x1841b441b3f8f41b,0xf4111e411447bf44,0x144f2f84448c1fa7,0x119c6df311a1aa1e,0x611717711618e7df,0xe11e3111d98df116,0x148f1f45e11e3131,0x123e100707703fe,0xe100010138e17071,0x1e313001130036,0x24f0101102021002,0x253131061df23131,0x53933923233aaa33,0x31001200232331b3,0x3222e32332331133,0x1372df8815133323,0x50058828826c5818,0xf902df85622df588,0x100188233200a02d,0x7cf180df81118800,0x59f008820f1e21e8,0xdf1220002f00849f,0x10b13131fa3dfe92,0x7f2e311173df152e,0x2cf18008470df3b,0x11331195f2e1094f,0x37011195f11139f1,0x8b1e3a1a33170919,0xcf3df331ef3df331,0x3103032e0111000,0x3ac131114e300333,0x70311331e0330808,0x131917706616617,0x41524df166177706,0x2e0370df300331e0,0x130121001100202,0x544df01773e0182e,0x6776013191770101,0x14e03030004151,0x1301d70df10011,0x8b0324f100013e01,0x4df32e033aa3a233,0x84e03000d74df3e7,0x303003000100080,0xe038021e3230034f,0xdf1e2f55df085f2,0xd135df41e041f046,0xf01084e020300040,0xf49f59f0002202e1,0x5df0f60df3e0460d,0xdf12e02d0313189,0xfe022e0c60df1d6,0xdf019e032321e020,0x85df12e013131995,0x4e0303000085df11,0x310770df0280df,0x860df1e03113013,0xb60df4e02d10002f,0x95df665df1139f11,0x60f3e1001e1311a,0xdf0e60df2e03031e,0x1e313001112d1960,0x3132e101010102e1,0x233aaa33223aa1aa,0x6df3716df3900923,0xb23b21001331e061,0x2e30033b32111333,0xe162e16133300382,0xb11636df311a1aa1,0x66df111a66df1118,0x3334f1e3be132e16,0x8281e1311e3270df,0xa6df23133e122e12,0x339233aa3243131b,0x2323343696df39,0xdf3331133310012,0x32332222e321e327,0x132e12333a1a313e,0x1133113030331113,0x213311e311e315e3,0x814121b1b231311e,0xf887c48181b67df8,0xfd17df8420021f6d,0x3200b17df488537d,0x81e2883360df8238,0x18800118044f0818,0x88af05cf170df811,0x1312200860df0080,0xa7df12b7df110013,0x312e3ebf82e3000d,0x3f8111079f08113,0xf862f81e10004cf8,0x131e12d10110460d,0x1118d7df6e1a8b2e,0x11e3131e13c7f1e3,0x870df811105f3e13,0x203fe12d1560df8,0xe130032e17070100,0x31300111f50df132,0x5e102023e010011e,0x66101319101157f0,0x8df1a68df0167707,0xe0133003010041e6,0xdf2100013e0120f4,0x10033f10029f0e70,0x78df2e10b1313101,0x1141578df14a8df2,0xb60df11080813e31,0x5f1e195f1e101011,0x8d7dfda7df131319,0x1119a8dfb98df2e1,0x80813e33e1b98df,0xe101011c60df1188,0xe12b7df13131e103,0x98dfb98df1b98df7,0x1108088813e3111d,0x1104e101011d60df,0xdf55f1f2e062f1e2,0x4d8df0480dfc98,0x8af0002230020202,0x1072f086e062f1e0,0x1661777060131910,0xdf01770770101415,0x30069f0301000e8,0xf12e011e015e0133,0x1100d7f10010057,0x70618b1131a1a111,0xf1119a8df1116170,0x300113003000d98d,0x8081e01e1311e31,0x11011010111e011,0xa0101e12e0105e1,0xbfe0301e31e012e,0xf55656872df55656,0x2df2e520052525ea,0x299500802df55572,0xf115006657775625,0x522500552522535,0x3df51a5f00527f50,0x3df1c43df131310b,0x5999331151511154,0x1777560a0df00523,0x1b5f113f31151166,0xa2e676611151e151,0x6662666066696a66,0x766bf3df666ff3df,0x992e795e7977666,0x1023020291e13e90,0xe6b44df766311303,0xe72e6e34df3e62b2,0x9f2e766677727723,0x23f9113959290028,0xc0f54f027f50f7f,0xdf7665116cf024f1,0x6f44df3e632e6154,0x66615e717713e72e,0xf0c5f1e193939003,0x6461e21e101010a5,0x42626677df6e6df2,0x220a47df0221e6df,0xdfe17df2422cf6df,0xb9200a17df422637,0x78cf6551e2922294,0x7f11c90df0066277,0xdfe90df20550228,0x2f7f23f00222d9,0x1e01000231321c5f,0x23224b3221212212,0x1323212002133030,0xf97f21707715f01e,0xf220020077f17fe0,0xc0f010212020d90d,0xdf11120010003131,0x3939300ca7df13b7,0x2f61131133133922,0x7f55c90df6617779,0x1e102e90df12006,0xf11fbf10021154f1,0x7df1c08df13131b5,0x16a8df378df111be,0xf9393311141678df,0xfbf018f0c90df1cb,0xe16cf170b7676161,0x6622e622e651e153,0x900272e60f8df667,0x666911392921e727,0x7a0df70210220202,0xbf2e78a0dfacf3e7,0x99f001313113f11c,0x25b0df1e5f11e7,0xe732321e70b0df73,0xa1111e709cf0bcf1,0x7678b160601131a1,0xdf111aa8df11162e,0x31e7173003777698,0x2b0df1e732e1311e,0x110099f10ea0df0,0xfa0df2e1abf19e70,0x97af3233aa3bb1b3,0xf34331b329332b33,0x33313311bf0f1bc2,0xf1b333433f5f3311,0xdfdc0dfa9f35336b,0x80082882b72dff81,0x82f0032df0ac0df5,0x2f55e3fa2fff1df5,0x5f144144001df33c,0xcf411df11c8f40f2,0x25f46bfd1ffb0dfc,0xfd2f9c0df53f4a4f,0xfce0df74f47f55a2,0xaf131315b3dff92d,0xdf1128f11ed0df10,0xaf35d63df30f43e0,0xdf563f504fdcf31,0xf111b0f1443f41bd,0x1b4f33fcf138d322,0x14413a9f535d0df4,0xdf0a2df141414554,0xdf1d43df131316b3,0x563df111fc111443,0xf0df3d9f2e3110b1,0x1601df12f4afc8ff,0x31143e1d11df155f,0xdf47f26f84f3113e,0x145e164f1106f1d0,0x8b3df1a2df2e130f,0x1e0df0be9f2e3ee1,0x30f1e1c4f1108f0b,0x37ee131131e11e31,0x331773391114df93,0xe3df301033133a1a,0x116e3111331bb33d,0xfb0dfe2f431e17e3,0x713b4f3313331134,0x13191771e12417,0x2e31141661777168,0xe11e41411ef0df34,0x1661771141e14132,0x34df001319177166,0x1e3114166177716a,0x145e14301df421f4,0x143e141d2f4313cf,0x3131ca4df83001,0x398003233aaa33,0x1333a0f33bb32930,0xf31134f0f5af4133,0xf5f333fe0df2e3a0,0x855df4400138d1e3,0x44241b4004141,0x44a25df925df4,0xf41b33493f444244,0x1df41111e4144140,0x4a4f4441b901dfa0,0xd0df4448bf9bf53f,0x3131c95df765df11,0x11a75df0010111,0x43e11e3110b12110,0x1331d4f412f511df,0x64f2e1d4f8bfdbf3,0x32231313b3b31311,0x29302b03980033aa,0x41331333a0f33bb3,0xf3331134c2f611df,0xdf11161322f2e3a0,0x31a1a111661e1976,0xbb11d46df1112111,0x3fe0df1e39e132e1,0xf0df1b1e11e3e8f3,0x1311fcf6e11bccfd,0x33aaa33243aa1aa3,0x332b339296df3232,0xdf438f434334329,0xdf341111e31331af,0x433341e3e8f33bf0,0x41b45d0df3433d1f,0x44001a77df441412,0x6df840b47df0447c,0x7df440047df044bf,0xf41b34343bf444f0,0xf4419c41b441b311,0x16f41111e411442a,0x401df444501dfd0f,0xdf1313184f2e4dbf,0x81010111d08dff87,0x2a7df1105c7df011,0x9f0f0df2e3110b1,0xf1801df1e1331333,0xc8fa11df41e1f11d,0x1119bf401df1d4f4,0xf13131106f1e1d4f,0x3e11e7df11101e7d,0xdf12e7df1119e7df,0xf43e1313e3115e7,0xd0df1e1441e149c4,0x1e7df001e131311e,0x118e7df1e7df1,0x313e311e08df1211,0xe149c40f43e14411,0x2111311191e10af3,0xdf1171112e7df111,0xe3131e11e3111158,0xe1482fe01df45e11,0xdf001319113e0dfe,0x771e1661777164e7,0x311141968df41771,0x2e4111441e14112e,0x13131144e1011df1,0xdf1115e7df1e08df,0x8df11158df1115e8,0x445f911df46e31d8,0x19d145e14a2f01f4,0x111abbde130f1411,0xf45e11e3131e11e3,0x3b2130fae14b8f56,0xdf56e7df00f1f23b,0x1f25e01df000c11,0x8df2d8df811df4bf,0x3d8fe2fdf0df553d,0x44425f4501df3f0f,0x6f5501f25f9c4141,0x1319112f11711df2,0x1661777167e7df00,0x9f433111fd8df414,0x473f9c0df4142e31,0xe143e1414111e7f4,0x7df101011131a1a5,0x116611717711618e,0x1e3131e11e3111bb,0x19dee149c40f45e1,0xe11e3a111d88dfee,0xce145545e11e3131,0x10111311131e19d,0xe8df1161119e7df1,0x11e3131e11e31115,0xe14ac0dfc11df45e,0x5540f5e01e2128fe,0x200fc8df036f4bf,0xf9e0421df0223002,0x1113e036f550121d,0x618b11e01131a1a,0x1119a8df11161707,0x31300113003000bb,0x321df1e01e1311e,0x1010010010121df,0x11221df2e1011011,0xd7df11e01131a1a1,0xb1616111614e767e,0x1e31e7173003777b,0x5bf0821df12e71e1,0x2e7170110921df10,0x80065037f2e13e71,0xf1df001e1df200eb,0x2df0912df0250000,0xdf05770004258581,0x205ecf548f500a21,0x37b3556112e04005,0x43df5c23dfb23df5,0x11a83df55243df5e,0x31df355c73df0b51,0x75168f0052b2b532,0x4145b5441166f157,0x60707061e02001,0xe0bd8df0001000eb,0x4fe02e25521e022,0xb3556c555f0f514f,0xdf5823df723df537,0xdf155683df551653,0x3df0b5183df55463,0x5522553b3b55a7,0x55831df731df5,0xe5531df50b555255,0x6df200a0aa1e00b2,0x660070770061e07b,0xe0fc8df001c8df00,0xdf2e02e25521e022,0xa55512f50bde0631,0xb555005fe1df2525,0xb25412df5a12df53,0x5f31df4e5252255e,0x55255522522e31df,0x3b25657575653e25,0x53e24c8df2151225,0x5252252e255251e2,0x2f5f9f2522e52e25,0xdf5d13df7b5a335c,0x83df551043df5f43,0xf0b5333363df1557,0xf52522537b35973d,0x53323552b553441d,0xa6df22235357b50b,0x5772563220502258,0x3232bb2233366237,0x23223e3532323323,0xb1e353532332255,0x5a5a005a5a255533,0xe1df250632df0552,0x2df5b12df1e5005f,0x955925225aaa5531,0x522522951df33555,0xdf2e52531f525252,0x5aeba5556bf5641,0x5522050225222a5,0x22a5aeb252525505,0xdf5841df2e5231f2,0x251e251e253e2741,0x3a5a25525251e252,0xf5053df57b5a3a11,0x3df155331551f33d,0xaaa55973df0b51d7,0x552b5593af525225,0xb5a41df7b1b53329,0xf35355b41df53357,0xa00fe23c4df1e2a9,0x2aaa222684df22aa,0x41df08fe2a51df8e,0x51eaa41dff5f46fc,0xdf25aaa254425252,0xa1e4224224225b96,0x42552454452424aa,0x44545445451e41e2,0x1b2200220023b1b2,0x2a222a1ba21b21b2,0x22b21b955422242e,0x52f41df331b22292,0x1b2e2051df231f52,0xb2e2b41df1b351df,0xa4e2020222020223,0x22231fee2a222aab,0xdf1b251df1b2226b,0x257e2151df2e2e41,0x2225118df097df22,0x202d7df022087df8,0xb112331001187df2,0x328b23a222a8ba20,0xb26b933228b33222,0xdf2221b551b29222,0x22233222151df051,0x14411b14f1bf9f44,0xc41df1b1b110b2e3,0xf21b4334a2a21b1b,0x92b9641df1b2941d,0x253851df3555331b,0x235322512e32233e,0x9295e2a2a21b333e,0xb96df321e5a3a1b2,0x31132353313311e2,0x2a3a3e323323bb32,0x532b339323923322,0x5218df53533a3a1b,0x51111e31331287df,0xa113a1a2353c8df3,0xa3a22e353346f3a3,0x3c9f378f5351dfa3,0x3851df3539392323,0xaf1b041df4433353,0xb41b31a3314411b6,0xb41bf51df1b1b110,0x4bb433242d51df41,0xb32b51df21b1b0b4,0xb331bb9f1b331b32,0x3727263220203e21,0xa3a322bb2a2a3136,0x2232323322232bb2,0x323bb323223e51df,0x232332e23223bb33,0x5700b9f331b1e323,0x500055ee1df25252,0x52995212df5c12df,0x15006650261df052,0x5005525225161df1,0x1df255eb85515500,0x32df055ce1df85ed,0xc22df55cf1df5501,0x5c3f858585f02df5,0xb55181dfe71df4e,0x2e58555885c71df,0x23df423df537b355,0x5883df551833df55,0xb5383df55263df15,0x55881df855873df0,0x771df5271df171df,0x555571df855681df,0x555871df555481df,0x3820b2e5461df50b,0x887c881b6df2838b,0x1806c7df081e57df,0xdf0b8db7df8d97df,0x1df88981df8887b7,0x81dfa71df856e876,0x81df588861df5885,0xdf80b8d61df70f82,0x82517f0b880b8961,0x2371df8a5aa781df,0xb67df571df82b6df,0x1df57577381df565,0xb6d8df281df56697,0xf51e89b8dfc71df0,0x71df5cafdaf8f61d,0xb71df58bc80b8550,0xa6fa61df55c3f858,0x81df2e50b8f71df8,0x756655c8f50b0b50,0x7564429956607707,0x5f82df1150066577,0xdf240732df045252,0xf5e12df500055ee1,0x54004525225e02d,0xdf556c55091df550,0x23df3350501158a3,0x73df11e515513d53,0x5eb855873df0b51e,0x832df055dd1df25,0x232df055ce1df85,0xdf5e3f5558f1df55,0x291df555391df191,0x905904b77047f3e5,0x770662042aa2770,0xf3df11daf0066277,0x4b04b00056e0505,0x2eb22020faf024b,0x20002000200041e,0x8a822709894b7002,0xf8000ab691df822a,0xf891df383991dfca,0x4b3e0ebfaf2104d,0x82220024b04b04b0,0x91df88dd2eb82822,0x1df0808491df1e06,0x91dffb0dfa91df79,0x9927706656627701,0x1180066277706042,0x1df200eb200624df,0x20202200253e07d,0x50081e041e022022,0x1500677604299520,0x5054e05050d34df1,0xd91df404b5520550,0x5d2f5e91df5055e0,0xd91df0254b5020,0x91df50a1df560006,0x21e06b00fe022e0f,0xf770027f9e04b24b,0x2992770105103a1d,0x800b110b00677604,0x6b509f1df054e020,0xf1e0091df3e04220,0x82aa8a222ab08a5,0x56e020084df3384e,0xbf02020080808000,0x81e082822282000,0x65052995c05df050,0xad4df11500677076,0x500822df53e02020,0xf1df0f12df05f1df,0x50053e051e052056,0x41e21a5df0fb1df,0xdf0d435dfa61df4e,0x22df084e02020235,0x1e20220024f1df00,0xfa1df000c6f42e0,0x3b1df0b1df2e059f,0xf00c1df0291dfa4f,0xf82e0c6f01e22a5d,0xe022e01b1df82b1d,0x49f5e01e21e0200f,0x5df1c1dfca1df2e0,0x5005251b54a5df51,0x1df57b1dfa6f5000,0xf41e02020735df5b,0xb1df08b1df086fc6,0x45491df00da1df54,0x50504041b21b2455,0x1df553f49b1df540,0xb1df2332bc5df04c,0x200b110b3e051f0d,0x2080de1df054e020,0x2f3e0db1df2202,0xaa81e2aa5aa82250,0xf33800900928222a,0xb52250052200816d,0x23b23b23b3b253,0x55665008220082e2,0x5665a31df55b76df,0x577566525225aaa5,0x856df1150066577,0xc1df250932df0550,0xc1df555b22df2e56,0x200cc1df5122df5a,0x5225552525faf020,0xb56b5056b5055005,0x1df5426df5656b56,0xdf2a5aaeb8256593,0x5abd3f8236df2fc1,0x1513d1dff61df522,0xebfaf2b66df2d1df,0x555c1df256d1df25,0x1df59c1df555d1df,0xbf2eb22bc1df54d,0x255ec1dfdc1df222,0xf2225d3f88282eb8,0xcf51d1df2828da1d,0x449442aa23b23b5c,0x5796df33071df229,0x22df282500520025,0x5252dc1df529af22,0x228d1df422eb2252,0x1fcd1df9d1df1e24,0x2a2a2223b2391dfd,0x8bd1df82e28d1df2,0x202220202e2ad1df,0xe2eb4e2ec1df9e20,0x4e28eb252225a28c,0x255ea6df8fa6df8,0x8280025222500520,0x25252fc1df522282,0x3e1df2252e282825,0x2e1df2aa1e233533,0x2220b110b2212212,0x27c1df5525005200,0x4e22e1df22eb2e28,0x6657707706652995,0xf115006657770605,0x51e052055005cc6d,0xe052e05050005000,0xf8000200221b1b22,0x2eb882027df8927d,0x2881b81b888a1df8,0xa1df580332df0852,0x3c1df8322df8000b,0xf8c6f4083f505445,0x51b500db1df88e1d,0xf83f55445aabeb88,0xdf56e1dfc3f5657d,0xb32df1b4f47df4e1,0xdf44d3f547a1df1b,0x431f558d1df45691,0x1df441b5d1b2e1df,0x6b1dfc6f4b6f44be,0xdf442c1df47e1df4,0x544545d91df44ae1,0xe7df886c85233254,0x11f6df887c881158,0xb811c7df18800100,0x1df82eb8827b7df0,0x2df085881e22e86a,0x2df5889a1df58043,0xbb1dfab1df85c2,0x81f1df0fa1df008,0x7760004429952200,0x55225b48df115006,0x5540040205522,0x5504a1df5422df5,0x570025299557f1df,0xf11500a21df05066,0x20552255225f48d,0x1e0822df3e500525,0xdf502a1df5522df5,0x529955af1df05bf1,0x58f55258df556652,0x250b115006776665,0xf50552255ad52eb5,0x50050c91df52a32d,0x1df555e22df2e522,0xdf005ef1df50001a,0xdf0504254b505df1,0x8df5006050770261,0x52500505358df545,0x5000550055e043e0,0x6620429920505000,0xe58df0102df67707,0x20f68df11b71df00,0xf1e043e022200202,0x2df20022e020,0x202df302df1e050,0xf33f9f09cfea0df0,0xf612df144144da6d,0xbf502df3d8df288d,0x91df1d1df0b110b4,0x8641df9d1df82827,0x540b1df502df4080,0xa2fe91df602df050,0xdf5a2f702df5559c,0xe1dfea6dfdbdbe31,0x161dff47df027df4,0x2dff48dfecf358df,0xb8dfd12df6b8df92,0x5ab8dfc71df0b51a,0xf891df2d1df61fcd,0x1df8282741dfad1d,0xb1df1b1df922df4e,0x91dfa22df8808085,0x22e509c5e3f0505f,0x8df51e0657df0525,0x22552056b8df59d,0x6b1df2e083f5020,0x12df525f5502df5e,0x60429950121df05,0x7077066500665777,0x52057b8df1156657,0xeb0800fd1df024b5,0xf1df2e0ae1df4000,0x53e050cb1df1e00,0xdf59c0df5602df05,0x22a5a82505bf0712,0x65707065ab86f8,0x2df151d12df6c50,0xb00eb520029b8dff,0x81e082828255225e,0x508086b1df1e086f,0x59c5e3f050500500,0xe1dffa6df33f31df,0x148f458df1927df6,0xe71df59d8dfd22df,0x2dfab8df115181df,0xd1df9b8dfab8dff0,0x841dfbd1df991df3,0xdfd22df6e1df8282,0xdf0808887b1df2b1,0x3f5505050a1dff22,0x8e1df23325559c0e,0xfbb8df11f71df4e0,0x220202fb8df0012d,0xdf2e08e1df002002,0x8500c02df7e01f1,0xaf1df77706042992,0xcb8df11081df0066,0x2df770770d81df05,0x22206b0c8df011,0xf2e07f1df4e04008,0x5500d02df1e0df1d,0x5513bf50b6df3350,0x8dfdb8df51111e51,0xdf551150106c55eb,0x25cd1dfa91df51c8,0x9b1df53b1df55855,0xeb1df50503f1df58,0xc1e5702df5050555,0xeb3e083f0252559,0x2e0922df5d22df5a,0x7fe01e21e022e02,0xe0600ae1df0254b5,0x22df1e0606bf1df1,0xa22df5f22df5668,0xe00e1df022e06b2e,0xf1df04fe04b24b22,0xca6df33041df5e0e,0x388dff62df144144,0xf0b110b4e3f4bf10,0xdfc52df052df952d,0x48b51df8e52dfa42,0x2dff62df162df484,0xdf0b0b44452df435,0x2df642df172df462,0x2df742df45fb8fd4,0xfb8fc62dfb62df84,0x2df828a8a828742d,0xdf787862df687c16,0xfeb80072df186662,0x72df6c8d98dfd62d,0xf89b8dfe62df1804,0x52df8152df88a52d,0x42df942df8d52dfb,0xdf8941df8f52df8b,0x2df962df884d8062,0xdf8252dfc42df877,0xdf552df8072df262,0xf8472df362df8652,0xdf562df852df752d,0x2dfe42df542df272,0xff42df18f572df76,0x42df45f672dfa62d,0x23df3117b3117518,0xf11e33df1153df12,0x3df11483df51163d,0x2df5252359993377,0x5116611882df1578,0x6167576161115311,0xdf1253df13131757,0x1f73df1115111d33,0x523599933773df11,0x166177756d82df00,0x1151e1982df31141,0x696a6a6667661114,0x6636667662666066,0x92e795e797766636,0x3020491e13e9009,0xe6254df766311301,0x66044df6673e62b2,0xe766677727722e76,0x1395949002092df2,0x14010a82df050491,0xe632e6654df76651,0x717712e766616673,0xe19393900366615e,0x1e101010091df041,0x4440020004242,0x2442924294944242,0xf114006647774654,0x2c82df044024b82d,0xdf16163131424004,0x7df81616418df197,0x7df2103d7df011d7,0x22393931e10011f7,0x7e82df6111331339,0x2df1200455466177,0x1a82df00101102c8,0x4111414131311121,0x4939332e141fd8df,0x47676160542df041,0x2e641e141e141117,0x8df6676676622e62,0x941e72790026662f,0x1020204666911392,0xf392df3e7192df70,0x1982df1142e7292d,0x4141741114141313,0x42df2414939332e1,0x141492df41161646,0x524a5a42541e141e,0x762e767ab46060eb,0x8df41514692df577,0x41e7a92df72002ba,0x41e73b23b242552,0xe7029f0b92df0050,0x5b99399377554547,0xaf239a2dfaaa3377,0xb775b6638e3df00d,0xb35b113411663775,0xf1331133535b3335,0x335b5b3111338a2d,0x375b13141e35b35b,0xf5b93414df94b2df,0xa3aa7b327b775a2d,0x1df1e3df2aa2df7b,0x531df0ea2dfcaf46,0xdf3339e3dfca2df0,0x7b8a2df3bbd6f0b2,0x7b2e35b35b35b35b,0xd37b3337b37b37b3,0x91df1b2dfba2df36,0x2df33da2df6a2df1,0xb4f333d6f0b2df7a,0x5b22522eb2df7753,0xb2df94b99b2df277,0x2df7775b68008227,0x37b35b5b4411668b,0x5b11c03dfb03df5b,0xf0b115b663df550e,0x415b2df5b15b6b2d,0x52b259bd9551e141,0x166577756934df00,0x5555b55b5335b441,0xb2df335b55115b11,0x775141455b51515f,0xb93933775b661661,0x5b6d44df000b2b30,0x5b13131411661777,0x33e151115b1115b1,0xd2df00511142e15b,0xdf382df85fc4df81,0x7c2dfaaa7b2003c2,0xf000ac2df9800822,0xfbb9c2df33298c2d,0xdf15b5b1337b4c2d,0xb110ba53df551c2,0x5c2df7b7b334c2df,0x7ba41df0e7b6c2df,0x1566138d39c2dfec,0x3661082df15f05df,0x69d4df0052359993,0x1313115116617775,0xdf511083df51e15b,0x515b2df1132e1953,0x15df7e2df1115111,0x3b1bed2df2ec5df8,0xfa61df5227d2df1b,0xd2df2025df0050a6,0xcd2df22ad2df000d,0xf2df331c2df4493f,0x3d8d2df15b5b1559,0x6a2df6d2df0b110b,0xd2df5291df58d2df,0xdf4cd2df45d2df9,0xb52c5df0b0b0051d,0xb33b30b2000b6c0,0x675df0b0000b0b22,0x1210b0000b1775df,0xb1117f2df330e0b1,0xb5183df50b0b15b5,0x30b0bc33dfb33df0,0x3e2df7a2df2e2df3,0xf10b139f10b5d2df,0x53b3baf2df225164,0xaa7b2222f2df3b3b,0x2df98008223f2dfa,0xf33294f2df02b06f,0x1337b4c2dfbb5f2d,0xe2df550f2df15b5b,0x34c2df7b30b110bf,0x61322f35f2df7b7b,0x1c31df15d76df156,0x6df005235aaa3366,0x1166177577566134,0xce2df1b53df13115,0xe2df511283df51e1,0xdf13135c2df31e1e,0xb2df503df13518a2,0xf561e151e1515116,0xf5e76df626dfa03d,0xa7b32566df2df1d5,0x136df2ff2df7ba3a,0xdf252303dff61df5,0x703df111446df103,0x17b8a2df3bb603df,0x3df51be2df1403df,0xb37b1e1de2df5180,0xef2df7b36c2df7b7,0x55003df31137b353,0xe2df11203df6d2df,0xcf111603df703df2,0xe03dfaaa7b23331f,0xf9196df22071df22,0x329013df42b4113d,0xfc53df0f2df55443,0x315b5b1ae2df1c2d,0xbef2df57b7b110b3,0xf03dfb1f7b355357,0x335d0df3434391df,0x1df7b357b37b225a,0xb413df30a6df2217,0x13df3323213df0e2,0x3df2f2df551a6df3,0xf2df9e2df3c2dfd5,0x5b2a2df5bdf2df1b,0xb110b3157b15a2df,0xb7b7c2df7b3f2df7,0x9a2df7b7bff2df57,0xb7b55e03df5aa2df,0xcf3313df7b91f7b0,0x3df271df5a0e7b3d,0x53a6df613df25271,0xb5aa6df2b123df52,0xdf55a6df2913df52,0xfc13df0b9a6df023,0xdf813df1f2df6a6d,0xdfcf2df58e2df2c2,0xdf54a2df3a2dfa13,0xb91f7b0b7b55e03,0x13df57b2dfb13df5,0xfe13df0b7d2df555,0xb0b5f13df2e50bb7,0xfd9f023df5c13df0,0xe9f04]) (by decide +kernel)
def n30_d7_1 := decStates n30_I wBank 10 192 [0x7c72008be318045f,0xbe080045f000022,0x45f114022f80201,0x4022d8520117c5c0,0x440117c33008be14,0x4040089e158045f0,0x3e0e0045f010022f,0x117c021f840011,0x8008be258045f0e,0x4110045b020022b8,0x4697c8d1f8980117,0x3138062d9443f0e0,0x2d0280316c0a018b,0x316c72018b60180c,0x18b60000c5f7e80,0x80c5b004062f800,0x170062dace0316c0,0x58080317c33018b6,0x16d55018b67600c5,0x18b6fd80c5b01006,0xc5b558062d8380,0x78581f8100316c38,0x4003acbf8f8fc581,0x36270ac5b0051e2f,0x45f000562f8062b1,0x562f8082b17c0115,0x2fa363f3a47e040,0x1197c0308cb6022c,0x108cbe0004657000,0x40465f010232f80,0x597c0316cb6378fc,0x16cbe008b65f0005,0x647e418fcc81f808,0x60717846038bcc,0x7c00038be0181c5a,0xbe2101c5f0040e2,0x1c5f0100e2f93007,0xe2fac80717cb70,0x3c0b8fc0105cbe04,0xb17c171f0020b9,0x3e000162f02c3f00,0x70004e2fe403f058,0x2d8082717c01138b,0x97c4b138b61009c,0xc476008625b0043,0x58001696c000b4be,0x1943f010ca2f85a3,0x7c03028b60a0145d,0xbe00014570000a2,0x145f0040a2e80205,0x40a1f8080517c490,0x3a040145f2040a2f,0x63f004132f838051,0x5f00c142d8fa3f04,0x42f8000a17400050,0xa17c010509e2382,0x1050be020285f004,0x2e8100a17c141f87,0x78643f3087e1c028,0x645d0c87a040645,0x7c0c1f8000617c08,0x23fc8c7f910ff211,0x3f1a07e018d05b29,0x31b87e090dc5f744,0x164b6178fc030bcb,0x107e870fc591f806,0xbe680fc00340bf9,0x2317d201f80290,0x404118be0088c5f0,0xf1f9383f020462f,0x32d0240197b251fa,0x196c0000cbe0900,0x100cb6008065f000,0x20065f0dc032d80,0x3010032d8560196c,0x2d8380196c1a00cb,0x196c3d00cb610006,0xcb6258065b0e00,0x47f938ff261f810,0x1612f9fe3f1047c2,0x5847e02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_1 : LevelN true n30_T 7 n30_d7_1 := n30_g7 (decHints n30_P 11781 [0xa33230baa3aa3235,0x15c6df220b230baa,0x1130b1131332b30b,0x53330b133130b30b,0x331310b30b3115e3,0x50056612359993,0x1661777568005661,0x51115b1311331151,0x115111d23df1e151,0x3df1bab1b093df21,0x7df353df2a6df251,0xf050c3f85a18df30,0x47df0433df28631d,0x3dfa07df2f23df01,0x3df30f2df443bf33,0xdffc2dfec2df7b79,0xdfba2df003df30d2,0x533df155b41dff03,0xf13d2df5bd83df5b,0x110be6f8d2df4d2d,0xdf8d2df55133df0b,0xfb2df50f3e2dfe23,0xf441df84f4333df4,0x613df8af8df8193d,0xf653df3a6df0a6df,0x57df571df850f57d,0x82df831df731df5f,0xf67df467dfa33df7,0x7df167df633df68f,0x33dfe67df933df26,0xc2df32f2df767df7,0xb155ca2df103df3d,0xb110be6f153d15b5,0x33df733df0b0b550,0x38b30b208fbd0df9,0xb0b6c854a6df20b,0xb87c80b005618df,0x1e57df80b04d7df0,0x97df10b07c7df00b,0xc2df7b0b30e0b11c,0x203df333cc2df0bb,0x5b0b111ed0bda2df,0xb2d2df10b5be83df,0xd2df0b5383df50b0,0xfe23df0b0b0e2dff,0xf0b0b11343df9d2d,0xb293df2106f10bb5,0x771df522713df0e3,0x3dff57df005681df,0x3df2b67dff57df83,0x53df22453df00085,0xc18df553dfd18df7,0x3df33c2df38f2df,0x5b10b0b1e5ea2df3,0xb110be6f513d15b,0xdf63f753df553df,0x7df005235999331e,0x6177756658df1506,0x63df131133114116,0xe152e151e1db2df9,0x5252359993311141,0x8df15661715167df,0x11331151166f15d4,0x11cb2dfa63df1133,0x5151e18b2dff53df,0x32511151e15152e1,0x3df93bf8df9393df,0xdf55a6df2913df21,0x633df252453df871,0xd48dfa83df5267df,0xe48df063df0b1117,0x2df138c2df34f2df,0x3013df13b2df33df,0xb2dfe53df1311335,0xbad2df55f23df1b,0x3df0b1e151510b11,0x35999331b0f11106,0x5775661367df0052,0x5116617775666177,0x3112b2df137b1311,0xe10b1ab2dfc63df1,0x10c2df511483df52,0xf8df35511152e151,0x5467df0052b2b53c,0xd48df15775882df1,0xb3555b5b54411611,0x5e55b5b555b5b535,0x145b11555115b55b,0x13df93b9493df214,0x6667df00b71df22b,0xf5b566f53df7775b,0x863df775775b692d,0x503df4411d58df5b,0xd23df35b3d03df5b,0xb982df0e5b1115b1,0xb5b5b55763df13f5,0xbfa0df15b1b63df0,0xdf5593df1b514145,0xf5553df5c13df313,0x3df54983df45733d,0xf073df5abb7b0b06,0x9c2df1b5f2dfd88d,0xb45d6f44603df51b,0x3df45445455441b1,0xf7e45544742dfe6,0x6df0b3bb30b0b9d3,0xbc18df0b6a6df1a,0xb46e8df40b1767df,0xf703df111e48df10,0xc1b0b3b9f30b0b2d,0xb842dfb73df0b1bc,0x5b10b95ff63df0b0,0x73df1511145455b1,0x22553b3b5530f140,0x77df967df500055,0x16c1e525500055,0xf54bf59a8df55005,0x33df353623df1b2d,0x6f3e51515e6f5551,0x21df151a73df0b52,0xf0052b2598c95552,0x611166577756a67d,0x35b5446657757716,0x5353a23df5923df3,0x55143df550f55b7b,0x4115b1e51511e2df,0x7f151c73df0b5141,0x3df7ba3aa7b32553,0x653df6c58a6df2d1,0x561b67df833df050,0x6163df17577a83df,0x37bbbd63df0b1116,0x3537b17b337b137b,0x6f553d15b5b13113,0xb1e151510b110be,0xdf2e319d111d63df,0x67df00f71df23e13,0x3df2e1000b83df1c,0x314a8df1473df1f6,0xe10b111343df3113,0x11373df111f63df2,0x2b3f13df93933115,0x75b6d67df00081df,0xf1673df141166177,0x3df15b3113316a8d,0x43e15b14e2df1184,0x2e311511573df111,0xdf5d18df59a6df35,0x151e17e8df151e67,0x33df3113e31d88df,0xdf1943dfcd2df553,0x6e2df15e2df11a43,0x39d2e1073df155e1,0xdf5753df5023df2e,0x73df1e1a3f11933,0xfe131e11e3a17b11,0xdfcb693dfcb2b510,0x123df413dfcb5df8,0x3df481df5aa6df2b,0x5f67dfa33df05085,0xfa3f56d48df163df,0x6e8df983df0b7e8d,0xf5cbac2dfcb6f2df,0xdf55a2df5b5b903d,0x5cb1dcb0bcb55113,0xd2df55433df55b5b,0x2e50b2cfb83df0bd,0xa3f5983df0b5b55b,0xd13df7bc4f43f55f,0x3df881df58a6df7b,0xf8df193df3b53b29,0xdfcf8df693df593a,0x9393df3231df5df8,0xb593df0b333bf8df,0xb37b337b337b37bb,0x9b2df493df3e3537,0x30bed2df55093df3,0x93df0b1e353530b3,0x22a3a32531af3335,0x61ab4a3df1e0eb5,0xdf1e17b500061707,0x3a3df13002bb6a3,0x11332532212a3df0,0xdf005004a3df1e03,0x1010010010105a3,0x17e01e351e16a3df,0x3013a8df07a3df1e,0xdf117e0100030033,0x24a3a325013e07a3,0x7957df41e0d81df5,0x7b57776ca3df4e76,0x3df73002bbb46161,0x2e7311335341e7aa,0x10ba3df05049a3df,0x7da3df4e7ca3df70,0x2e71e67651e141e,0xa6a66677712e7977,0x4df004df1e676696,0x64f3df3f3df1e680,0x1e12e91e03666366,0xe070007031135e09,0xab2e020a0ace021,0x241e00f3df000300,0x91df3e02223b2242,0x4d3df41e03d3df04,0x21e07000706a2df4,0xd3df200a0aa00fe0,0xe3df000204df3e0d,0xb33323232e08b00a,0xdf37e07d3df03233,0xf77aaa7a2df338d3,0x61e7776df5e7376d,0xed3df666904df7e,0xe3df010fd3df0faf,0x77671e68a2df110,0xe91e0a606a6668e7,0x666066676691e12,0x7731136e06660666,0xa0608e707770779,0x777935e91e090a00,0xe090009000900090,0x940707201e31e034,0xb0400046e0940707,0xdf02a242a4a44b04,0x664042ab24020ed3,0xdf11400664770770,0x403e3df043e0bd3,0xed3df20202000400,0x28df407df9470ab,0x43e09471c3df70,0x2aaba1b244b04b04,0x2a42d3df1d3df2,0xfd2ab1b24221b242,0xdf4000eb691df81b,0xad3df3435e3df2e3,0x1df87e3df00cd3df,0x3df0804e3df80069,0x10ba2df46e3df47d,0x3000930707930707,0x4b1003030003000,0x330a223a3a34b30,0x30121313030fd3df,0xf3df466377077066,0x3e3df3e04daf6,0xf302300230030301,0xf297df93708bfd3d,0x937bb3df70128d,0x4b304b3030303003,0xdffc3df22a8ba322,0x33232330302a30d3,0xdf81e37ddc238b32,0xaf8404dfce3df2e3,0xf80006d3df5d3dfc,0x33003d3df0804e3d,0x7da2df33be3df003,0x7707703e7376df97,0xa092e09077792e79,0x32e0777935e9a060,0x1e02f3df1f3df3e0,0x3000d72dfc72df,0x6761e76661e30030,0x66900977712e7977,0x66691e12e9a696a6,0x7660103020466260,0x7666311336663666,0x977712e79776761e,0xc3df696a6a666900,0x26066691e12e9a6d,0xf666031023020266,0x3766ec3df666604d,0x3974733343411311,0x3311334349397479,0x243a3a31330e3df1,0x60942df04344311a,0x3434374763674763,0x6df977411334111e,0x7792e7977793e777,0x7e9a999a96990097,0x4b04004b9009993,0xe399939997770303,0x793e797793e79772,0xf999a9a969900977,0x999f3f37e9a9dc3d,0x4b304b04b004b900,0xf999704df9990330,0xb0e3df2e3777bc3d,0x434937493743434b,0xabba3243bb3bb2e3,0x4a3e51dfd51df21b,0xdf43a1f3bb3331b3,0xdfa42df07f3df2e3,0x791df8f3df404b42,0x3338d3df33be3df4,0x9f3df37bd6f0b2df,0x77977d6f0b2df333,0x900992e797796e79,0x4b04931e9a969a7e,0x7703030099004b90,0x200993999391e37,0x201e27e0700076e,0xdf002223b22a000a,0xdf8f3df0eb9e07e3,0x4df01b2dfe2f504,0x5e79771770030003,0x114e900997793e79,0x161a1a199907f191,0x3104b304b04ba96,0xdf931130091004b9,0x777893df99191af3,0xe33e070007ae0100,0x3e0a000a03031e12,0xe0df3df031134e03,0x16e31110302a3df2,0x1e16e39371917331,0xdf6e3dfa331a1333,0x1134d3dfa91df504,0x101fe3df3ee3df33,0x39f3df39d3df3033,0x92966633137b1e31,0x966aa96a1e699090,0x979a1a1799929992,0xc3df694e69929992,0x1e1399929992966d,0x663311231e21e699,0x292311366632e62b,0x1392926dc3df1e69,0xdf2ad2b04df1e691,0x2f50df11c04dfd04,0x6014df2e6f04df66,0x662b2df11e04df66,0xa96a1e6990909296,0x1e13979a9a97966a,0x2e9296693e6923e9,0x6631131e21e691e1,0xb00311366632e62b,0x640786df200ab1,0x240547df000d6df,0xf41b4217df0a27df,0x42401b42b42814d,0xdf400514df047700,0xe080400614df4714,0x610686df2008b32,0x4b7df0ec7df0010,0xf14df8322204a7df,0x7000122083032b82,0x48e14df4d14df087,0x5df6760001000800,0x776665d4df24e70d,0x676622e677712e72,0x5e0911392921e07e,0x76765b2df11124df,0x66726df277a7aa1e,0x7771777277727776,0x291e028e60667662,0x2020291134b9292,0x6b2df11324df01,0x46707086df200ab2,0x2400243e06467076,0x40292424b4942020,0x1140066477706042,0xb32e08043e0224df,0x7626707186df2008,0x21002022e061670,0x23092224b892220,0x4df4662777060122,0x4000100083e04872,0x286dff76df43bb34,0x2447472447474411,0x2944324df0b112e4,0xf4804041124df419,0x145b41176760c42d,0xb11586df3fb2e341,0x171e1758df55fb1f,0x9113312127171117,0x1010424df1811fb1,0x221115b111476760,0x2914df28e622a9a9,0x2721100702258f22,0x91139292621e6900,0xdf20c91df22023e6,0x1924df5e62010824,0xe622a9a922ab2df1,0xa24df272eb200708,0x621e6990902221e1,0x24df23e691139292,0xdf7e60111022020c,0x41b334db2df11d24,0x611442d6df4c28df,0x3441b558df0b4111,0x174710d42df0431b,0x5b4110b444492df4,0x27a77a2e76764114,0x17776666b7772777,0xdf3e6766956df777,0x2666144df2e6f34,0xb9113bd9592b291e,0x11b0106b06b506b1,0x707646707201b051,0xdf000c47df000646,0xdf0b27df040000d6,0x1b92b42bd494117,0x6647770604421b4,0x1df4000434df1140,0x23f043e0534df0d9,0x22e0fb2df4834df4,0xce060006507df600,0xb2e046b2244df1b4,0xd91df01b21b21e06,0x4df46234df1e0600,0x634df2e0334df473,0xf070720300f7f5e0,0xdf80707b28df697d,0x2c7df10014e0ec6,0xd344df923a7df0b0,0x12206b3092b6b2b,0x455466134df77706,0x1e0634df534df000,0xf54f000a82df1e01,0xdf4d28df41b334c0,0x16717646747441d6,0xf0b41888df144116,0xf0433929441b558d,0x67476e91df40e42d,0x454116cf44141764,0x4e155fb5fb1e3411,0x4df911331658df15,0x10c34df1b34df583,0x761671761e151010,0x25a9a92411151114,0xfc6df50405914df4,0x1e1747e6944df666,0x46ec3df1e6929275,0x644df41e69113959,0x211744df41a1df55,0xa44df3e6944df666,0xc2df511844df4666,0x177717a7a7776760,0x72e6177717771777,0x366612e6054df3e6,0x6b1e139392b391e0,0x201b01e1010106b0,0x44e0140707140707,0x6b92b4234942040,0x1400664777060424,0x41e0c44df04000b1,0x6167071010c5f1e0,0x10001000616707,0x2b0b333932101010,0x6177706011301309,0x44df0040be44df46,0x131310001001000c,0x6747616747111414,0x4939333e14111461,0x4761674760f42df0,0x11a1a13141e144e1,0x1666110101a24df1,0x3666717b111714e6,0x61e19393631e6939,0xe124a1df2354df1e,0x11e613e6554df661,0x61e02001e1454df,0x1000ab0060707,0xf54df022e0938df,0x2223b224223b242e,0xc2df4064df404fe0,0x60707061e02001,0x438df0000b8df0,0x332321e02032e08b,0xb330b04fe03233b3,0xb223e0aaa9e04ea0,0xdf02fe02223b2e23,0x4c2dfa0fd64dfc64,0x71e0aaa007077000,0x27e0476df4e07700,0x39229584df29aaa0,0x20002ee0329784df,0x3274df0020002000,0x270726df205c2df3,0xf0474dff54df0aaa,0x674df0576df074d,0xdf20974df02174df,0x2a64df2574df2964,0xe64dfb64df2774df,0xf034f0f64df00bf0,0xdffe0df874df374d,0x86e0eb80206c2,0x200a222a8a280804,0x82228200e64df020,0x4df338002023e082,0x33021e08080086,0x2800010008082e03,0x4df020300a222a8a,0x23e03222822800f6,0x764df8184df820,0xeb800021e030008,0x8a202008081e084e,0x8200074df02a222a,0x2024e0a0a028222,0x3002000664df3380,0x2e030008082e0130,0x74df02a222a8a203,0xe0a0a02228228001,0x364df8284df82024,0x144133bbc64df1e0,0xf0fa8df778df8040,0x878df4f28df4806a,0x3c64df0b110b414f,0xb374df274dfbbbb3,0xa2f51df2abba2bbb,0xdf0810fbbc41dfbb,0x152df052df80384,0x4df7b9c2df330909,0x89e0209c2df33b7,0x4df0202008080ab8,0xa222a8a1e2820047,0xf74df5e0a0a00028,0x33e08084e030833,0x674df0303008b3,0xa233a3a321e323,0xdf33c74df3e0a0a0,0x331333d64df00b93,0x113238df55064df1,0x38df380101130303,0x33874df2e3d64df8,0x38a233a3a33346f3,0xdf090903030a74df,0xa33223337b333b74,0x954df128b2203031,0x282821bb3df020,0x8b838b8322282121,0x94df228b2328b232,0x2282822fc3df2226,0x3222b28333822282,0x822394df8994df82,0x22a2a33133e23322,0x26377227266238b2,0x2038df2221b8df22,0x28b233228b2a3a30,0x2323794df2232332,0x3228b322230d3df2,0x32238b3238b3238b,0x4df1e323232332e2,0x2a8b8b8bc2df3389,0x754df2d94df228b2,0x2822828229b3df22,0x4df6b22ebfc7f882,0x4df22b8ba4df2b1a,0xdfa94df8194df209,0xdf761df88a4dfe94,0x94df84e2594df494,0x2a4df22294df282b,0x6b226b26b222c7f8,0xf0df0a4df0b0b22,0xdf23a4df228b220b,0xa4df22ab3df22854,0x5a4df28b24a4df27,0xf26a1df2c94df1e2,0x22b22b22ebf2f94d,0xfaa4df6a4df2b22b,0x2a1b244cc2df09,0x1c3df020d54df222,0x1b21b242221b0022,0xf3e2ab42ab1b2242,0x24221d3df4244b4d,0x221b1b21b242221b,0xb6b4df1b3e22b21b,0xa6e2821b221b4df1,0x262772272661e2a2,0xf2121222ab2a2a20,0xf2e25b4df8e2538d,0x22ab222ab2e22d3d,0xf1b02fe2ab222ab2,0xbab1bec2df1b7b4d,0xb3df44b54df2e2aa,0x81b21b24221b242f,0x4df4248a1df7a1df,0x4df42b47c4df2bdb,0xb4df4224fa4df2ea,0xff8f45c4dfbb4df8,0xf2224423b4df2b4d,0x4df8247a1df8eb4d,0x446b440b4df2829b,0x2df4cb4df442426b,0xc3df22c54df2e2fc,0xc4df20c4df2ab220,0x2ab4df1e21c4df24,0x60df2fb4df28a1df,0xdf2b22b22b22b223,0xd2df11f6c4df2c4,0x6a1e670a0a070666,0x9000900066aa0,0xe96603e63e090001,0xe066606691e19921,0x7df0202031135e65,0xff17df3e0e58df31,0x7df0507df400737d,0x22293b92607df0c2,0x662777060522029,0x3e04d4df117d4df0,0x3020021e08d4df05,0x3e0a68df9a7df030,0x97df004c7df5b7df,0x9310001000597df4,0x601130130922393,0x4df557d4df661777,0x10008d4df3e03d,0x1611413131210001,0x16164b8df978df16,0x8dfa78df11328df4,0x9332e1528df411e8,0x7d4df1124df1193,0x167bd4df760252df,0x651e152e1cd4df76,0xf628df4e67662b2e,0xe28df2e6766828d,0xe76d4df72795921e,0x1e01e7073e091132,0x711e7511cd4df666,0xf728df4e676632e6,0x931e076612e6928d,0x7075e01e7371e193,0x6669a3df2e71e11e,0xdf11120017003131,0x12111e0397df16b7,0x1313313392239393,0x8fe4df0ae4df661e,0x4df554e4dfd14df0,0x1026e4df1221002e,0x11134df1de4df101,0xf313954df1121112,0xdffe4dfae4df126d,0xf1be4df121217ec7,0xdf93221211219e4d,0xf094df223f4df2f4,0x323233233293194d,0xf5e4df8111321123,0xf861df81f4dfce4d,0x4df82223e4df1e4d,0x2111210e4df2827e,0x6226df2e60b110b2,0xdf9113929292929e,0x1ee4df29a1df28e4,0x422d2df110f4df21,0x441e044400270042,0x4294944242507df4,0xf046645424244292,0x11400514df04405d,0x4df044024428f4df,0xdf404105df4042bf,0x424d54df24242234,0x547df405df4f16df,0xdf44105df4442427,0x5df91b244242df4,0x4dfea4df22705df6,0xb24221b241e294fa,0x224ba1dfb6f81b21,0xdf141ff4dfaf4df4,0x8205df229f4df7f4,0xdf282cf4df824b6f,0x63d2df4005df46f4,0x929292be6026df2e,0xa1df2ef4df911392,0x1505df211305df2b,0x88df41b3344d2df1,0x877df447c4414413,0x421b441b518df0b4,0x4452df4352df0404,0x440b40b444040,0x60707061e020a0a,0x2e0618df00a77df0,0x2fe01e242241e02,0xb3f1e00b4015df4,0xce0100051f6e033e,0x41f3e0c35df835df,0x215df5e05e21e020,0x2605d2df8bf315df,0xa2f54df20062202,0x1220ab1e2022aa0,0x7e2002000156df21,0xf22203e23b3e21e0,0x1b2020915df2da1d,0x20206d2df1ba15df,0xd27df2e0657df00,0x242423b424207df,0x42e06b1df044224,0x1e0715df4535df42,0x5df42e0c15dfc6f4,0xab0022e08d2df4f1,0x22e04223b24ae0a,0xdf423e0c6f01e21e,0x15df2e0615df4e15,0x8dfcb7df02036e0d,0xb3b220b01084e04d,0x460df22022002e23,0x61df335df42023e0,0xd15dfc15df4e04a,0x3e0460df00fa1df0,0xfa35df325df23032,0x15dfc15df1e0ad7d,0xf101625df01f6dfd,0x4df2d35df3b2125d,0xd3df00915df23b29,0x3b223b223b23b223,0xdf0e4df20825df02,0x1dfb35df425dfb15,0x202000115dfa6f96,0x25df225df0220220,0x20209d2df9bf7,0x207df2e01718df,0x23b3b22000718df0,0xe041f125df02202e,0x26e0125df4b1df5,0x34441e04e6f93f42,0x4404014414bf41b3,0x11e47c44010d98df,0x1b518df0b41988df,0x4552df0404421b44,0xdf40b1df440652df,0xf4440404215df225,0x44035dff25df4e6,0x707061e020a0a00,0x18df0001000ab006,0x1e242241e022e06,0xf49e041f06b1df7e,0x7df4e02030e6f493,0x718df0718df3e0d2,0x1df0003e202618df,0xf625df2e0625df8b,0xe6f493f4448e041,0x155c16df33064df0,0x5df3bff15df1fbfb,0xdfe25df818df1101,0x3dfa15dfa18dfb18,0xdf5f15df1b21b24d,0xdf725df9b1df53b1,0x5dfd25dfb25df315,0x2020415df00d0c2,0xd2df4035dff25df4,0xdf7e044cd2dfe6fc,0x541e022e0a000657,0x6b1dfae01e21e045,0x321e0935df054540,0xf6d8dfdb7df1bf23,0x1841f0115df01175,0xb045df0b11088100,0x394dfd55dfc55df1,0xfaaf1b594df494df,0x45df5d3df245dfaa,0x45df4cf560df81f5,0x4df4b55df4055df7,0xdf483e4df2e4df1e,0xfd61df70f81bf945,0xfa45df8f35dfe35d,0xff45df115df8b45d,0xdfe35df560df155d,0x4a1b240b0b77fd45,0xdf040755df1421ba,0x647474648e7df255,0x1a55df047c945df4,0x45df618df355df14,0xf345df1b764df1b1,0x1b41b6d3df44445d,0xf1b88f1b645df41b,0x45df43d4df44845d,0xbb1dfab1df755dfc,0x35df4cf955dfbaf4,0xf4467f4455df1e4f,0xffd2df4a55df555d,0x61e720a0a0000e2d,0xab0060661e062e7,0x271e0f08df000100,0xb1df3e03e75e21e7,0xdf5e71e0165df00c,0x1e2dfe7f365df265,0x22a0a32061202260,0xdf220c66df220110,0x2202010008b22546,0x2bf03021e12121,0xdf231133b3232233,0xdf12110222020965,0xf020202e2df11a65,0x27df4e0fb8df127d,0x232223b3b3280402,0x23e0db1df2202200,0x1df3e00b110b0020,0xd65dfe65df1e0db,0x75df202000860df0,0xdf2e0057df585df0,0xdf631df0157df175,0x6dfd65dfe65dfc65,0x4df22bf96f33b21f,0x3df00965df233b0b,0xb23b23b223b2227d,0x6f4df20575df023,0xf2f1375dfb65df00,0x202002002865df1,0x2dfdbf475dff65df,0xc8df977df020203e,0x77df1e0977df6e01,0xc65df22022032327,0x110b002027e051f0,0x960df4e0c65df0b,0xe0a8b0022e00b0b0,0xe02022e02223b22a,0x75df823e02d01e21,0xd65df2e0e35df88,0x8b7df2e01002036e,0x32223b3b32777df0,0x2022e01011e20230,0xdff35df0b285df0b,0xdf0b1e02d12e0e65,0x16df330b0bd4f975,0xdf0b0b040144111b,0xf0b47c40b00b09b8,0xdf40b0bf88dfb78d,0xdfa65df330b0b877,0x2df00b00b32328d3,0xff65df0852df0b75,0x1011b60df10b215d,0x5df1e75df0b0b110,0x77df9e020200b1f7,0x7df0a77df977df09,0x75df32322202208b,0xf5e051f175df2e01,0xb110e0b5e0e60d,0x707061e020a0a00,0x77df0001c8df0006,0x321e02032e08b00a,0x17e051f2e0311332,0xf3e11e30b110b5e0,0x975dfb77df55015d,0x3133d08df1d75df1,0xdf315df475df3113,0x75df1b75df111975,0x1e75df010101010c,0x1be01110b11f75df,0x1e11e31e010a000,0x485df01e19e032e,0x761e720a0a1e012e,0xdf0002c8df00062e,0x32e08b0606000177,0x3e7311332321e727,0xdf5e7015e0785df0,0xa0a0004e2df11885,0xf00060707061e020,0x1000ab0001c8d,0x2321e02032e0208b,0xa85df6e031133,0xc85df000eb1df,0x5e2df11f85df7e01,0xe13bf5593f3e11e3,0x11e3df7df1d85df1,0xf55b85df1e131133,0x5df1d85df1e1415d,0x95df0101e1010e8,0x20301115e2df111,0x10a85df0395df2e,0x3df00985df1c85df,0x101013113323219d,0x36e2df11195df010,0x85df55415df1e11e,0x1708df1e85df2e1b,0x132e132e11e3131e,0x3e1295df1011108e,0xdf21b1b21e16e2df,0xf8e61df1237df3c5,0x2851f0865df0c3,0xb5a5df4443d3bf02,0x1b4df9c5df8c5df9,0xa5df9b3b4df2b4df,0xe41dfba5dfad3df8,0xfda5df3c1df2c1df,0xdf7c5dfdb5df6b5d,0x4df8f4df7f4df614,0xf0b4715df615df9f,0xc1fa7f43c5df0b5d,0xf2c1df7b5df4b5df,0x81b5df2b5df8615d,0x4334df5b5df865df,0x26a5dfa9ba9b20b4,0x5df00b04c5df6c0b,0x7cb5df60bb67df8b,0xc5df00b6ea5df70b,0xa77df9b5df7b0b16,0x9b7a5df7c0b5df0b,0xa5df9a5df9b864df,0xf9bcd3dfbd3df9ba,0xb0b9bf41df9bca5d,0xeb5dffa5df9b98f9,0xf3b5df4d4df224df,0xb715df3c1df0c5d,0xf170df4c5dfab5df,0xdf1c5dfbb5df0b5c,0xf5c5df0b434dfb82,0x6c5dffb5df0b0b87,0x20a0a0000bd0f16f,0x10008e672e070,0x594601e61e03d6df,0x147e67e01e691139,0x72e07010a0a00051,0xe0666100010005e6,0x1e61e19393601e61,0x3a3a3131e17e67e0,0x323336373736321e,0x6fe3a31303a3233,0xe2a2a22200fe31e2,0x2eb202a262727263,0xbfe212123d5df2a,0x9e25d5df2e24d5df,0xfaf0df7d5df6d5df,0x2a9aa2972626ae2d,0x9d5df2666726df22,0xe176f222931df222,0x9228e62666266221,0x4b929229964df1e2,0xdf225c1df1e29113,0xdf11ed5df2211dd5,0xe67722a9a0070be2,0x2ad5df2aa2e626a1,0x1cd5df222a31df22,0x621e69020001e21e,0x21e6266691139292,0xfd5df206c1df220,0x2df110e5df5e6201,0xf30302e3a3a313ce,0x663373773363d16d,0x8fe3a31313a3233,0xb2102fe347c1df24,0x9242b42b94e2aaa7,0x332233e244a7b3a2,0x27e5df2223432243,0x22442e27b2327b32,0x6df28e5df2a3a7b3,0x5df02023d5df0b8a,0xbe5df2b63016df5e,0x3a3666e5df372b77,0x37b33231e2a0e7b1,0xf237b323323237b3,0x9af29e5df3223390,0xb1e32b32b32330b2,0x67bbf0df33ae5df0,0xa9777c3df26bf5df,0x259d5df1b25aabd9,0x5df1b666c06df522,0x6bd66526df51e10f,0x6df5df2e6bf5df4e,0xf229a64df2bd9266,0x3bd92594f5df3f5d,0xc1df555f5df1b911,0xf5df1b2116f5df29,0x5a9a974de2df5117,0x6df50405ad5df47,0x66aa2e6cf5df6a6d,0xc76df51e11f5df46,0x9259246bd1e69292,0xf558f5df41e69113,0x6662119f5df4ac1d,0x666ef5df3e6cf5df,0x16ee2df511af5df4,0x11176f111a1a1716,0x1d5f1110f5df1112,0x3e6306df3e632e61,0xf39b64df33936661,0x6df1e1313939006d,0x1a176e12bc1df210,0x6110101cd5df171a,0x111f5df1aa2e616a,0x6939366611c31df1,0x1e61e1319393631e,0x61e12cc1df2206df,0x1e11e613e6406df6,0xb0402a422a4a1b04,0x3b422464747464a3,0xb2e2e16df3b1413b,0x1b24221b2423b443,0x43b3b23b424421b2,0xdf442421e423b23b,0x2a3a302fe2df4706,0xb73b63a3b0203a32,0xe3b5c8df0e3b6373,0xb3332331e2116df0,0x323323323233b333,0x333b3b23b23b3223,0x330b1e34b34b323b,0xdf24a44ab4df240b,0xdf440247df0444d5,0xdf4e27df43b44606,0x424424242ab42a06,0x6df44424442b4442,0x442844425a5df4e0,0x724642223c4df222,0x412243b246624747,0x2422443e2b06df21,0x41e242242442e242,0x2df4f06df442421e,0x1333a33f94df220f,0x2506df1208c7df02,0x3b3b2806df29b7df,0x3331e23332228b83,0xf8216df823222b28,0xdf3e23322822045d,0x62372772261e39a4,0x6df2227c8df2226,0x233233323323b229,0x2332e23223e32323,0x2000b330b1e32323,0x222a4a222a8a24,0x23b23b4223b3b242,0x2e2002a222a8a23b,0x3380029202b08928,0x221e02808207a5df,0x1333a3a113a8a2,0x3b213b1223b23b21,0xe23003a222a8a23b,0x6df829202b089331,0x3302800145df891,0x2144133bbc64df22,0x41df23bc78df3b24,0xf9fd78df43b43b20,0x3c64dfbb30b110b4,0x2a16df08a2a2bbbb,0x9090a52df952df8,0x33516df7b5f2df33,0x331333d64df5f2df,0x113706df55f06df1,0x33b33b1131132323,0xdf38a3a1e3d64df3,0x16df090923030416,0x20a20003337b3335,0x3707063a33002bf0,0x3a3223b2223b2226,0x23330003023b2a,0x3b323223dd3df020,0x2202021e03b33323,0x16df030303030230,0x1e0a20007f2df33b,0xa2a22262707062a2,0x1e023b21212223b2,0x1e01e23b4e200222,0x202020202022022,0x9f2df1bc16df1b02,0x6a1e6a97070a9666,0x1399929992966aa9,0x96693e691e09991e,0x30202621e691e12e,0x1366632e62b66010,0xa292974297272931,0x392429a96df259aa,0x29204024329c96df,0x2334aaa297724724,0x3242552429242429,0xb3292b4292b42923,0x36df2253342b3292,0x36dfc26df2e27225,0x6df24f5df3f5df20,0x2676df22006df2d2,0x2e26df2aaa2f54df,0x2926df826df7e5df,0xa26df2ec1dfdc1df,0x26dfb26df2270df2,0xf264600ef2dfe8ff,0xdf42626b38df707d,0x327df24222002ad5,0xdf28f5df422837df,0x22aaba2206df2f27,0x422ed3df020200a2,0x771b776b66255422,0xa5df11836df00662,0x22a36df05501e29,0x6b26b26b1b026b6b,0xfc36df62abed3df2,0x62c38df807df356d,0x2e29d5df1b6d54df,0x5df1b2146dfd36df,0x22106df2e36df25f,0x4df4b4df22aaba1b,0x2e64df2ab22a1b5b,0x221b926df826df22,0xebd3f81b21b2ab1b,0x1f36df936df1b222,0xf22aa5df8a5df11b,0xb36df822d3f8246d,0xb046df1b965df282,0x97df161600003df1,0xcd5df81616f38df7,0xfd5df2105d7df011,0x119f5df1ab7df111,0x3a223a3a3121112,0x3321fd3df0303303,0xf661778776b661e1,0x22100345df55836d,0xb16b101102a36df1,0xbfd3df3121112116,0x7df656df846df618,0x86954df61048df89,0xd5df21c46df2176f,0x1216f5df1a46df1d,0x94df22a8ba322121,0x28b8b332a3794df6,0x323a26df233f64df,0x36df81113211238b,0x61df8176dfb46df9,0xf8222445df245dff,0x1121915df282b36d,0x6203df11946df221,0x248df6626623e606,0x22666348df2e6,0x70a0a0229974df02,0x691133b92922a970,0x6df206d1df220266,0xf220256df22010c4,0x6df556df2220482d,0x56df20bbf1211045,0x148df131403df117,0x78df1616110e5df1,0x1f5df41616ac8dfe,0xf411098dff78df11,0x313274df31e1af5d,0xdf134a3a310e3df1,0xf0836df1324dfd56,0x67266df76160b52d,0x11b1366df171b761,0x6622e676651e153e,0x3f8df2e61f8df667,0xa3e7a72791e02666,0x266691133b92922,0xf777a56df7010202,0x56dfc56df1e7a92d,0x56df770b0df11e7b,0xbb0e3df3503df11d,0xdf61ed5df1756df1,0xf5df1b61f66dfe56,0xf1b1566dff56df10,0xdfbbbb3bb1e17f5d,0x1ba321ba321b3374,0xb3113bb31b3b26df,0x52df2066df936df1,0x166df1b21bd52dfc,0xdf11946df1b1d1df,0x603df703df111a65,0x703df111466df17b,0x248df668c66603df,0x6bf5df66bf5df6e6,0x74df28c92306df2e,0x59036dfc26df2295,0x536df436df228c92,0x6df9113a8ca975a9,0xf25d1df55146dfd3,0x31df525746df646d,0xdf666211a46df229,0x803df511566dff56,0x5f51e1e66dfd66df,0x2062e5220205000d,0x52221e0225252560,0x20a0336df2223b25,0x2025246df3e2a2a2,0x166df2eb50202220,0x210076df25df0df5,0xf5df5e6066766201,0x1e02406df2e6766c,0x36df7278c9592b29,0xb6b9113a7a777a75,0x6b22e76b706b506,0xdf7511366df66601,0x4df366771777276,0xdf5df5e6348df669,0x774df339316613e6,0x2e1313939d26df39,0x1df2e36dfa171a13,0x122e1e46df2e124d,0x6f93df2e1766df2e,0x601067e100100066,0x32e11e32331e0311,0x111210202a110a0,0x11010866df3e1201,0xe60667661113a3df,0xe0376612e6ef5df5,0xa7371e139392b391,0xb7010106b06ba777,0xe7966df71e122e76,0x6ae1311666aa3df2,0x33874df1e3116111,0x6df132e11e3f26df,0x5046dfa1a111a173,0xf1f46df2e1a15df5,0xf1985df122e1056d,0x17771e17b3e1466d,0x11a3e7aa17211e01,0x612f5df111bc8df1,0x4e71791e0361a1a1,0x2021e73e1393923,0x1e1712e711e70101,0xe7aa27221e025777,0x13132565a5a969a3,0x4e72791e02ff5df2,0x221e79393bd95922,0x22e721e703020250,0x2a0a0697775331b7,0xc8df222a3e7aa276,0x2131322de5df222c,0xf727291e022fe5df,0xb9224b9225e7726d,0x222e74b9234b9234,0x3f76df5e70302020,0x726df72002b03df3,0x2ce5df2386df21e7,0xdf2e7ee5df2486df,0xf07d1df0086df5d4,0xdf5e70370df0186d,0x3dfef0df586df286,0xa27a96060a2777c0,0x23b2223b222a3e7a,0x72791e023b213132,0x72793933b929224e,0xe721e7030202021e,0x4d03df33c86df722,0x418d5df4748df41b,0xae5df0b4333a3314,0x40b1b3242bb4341b,0xb43343434e52df2,0x3220402242224334,0x327b223336374746,0xbb33323432332332,0x3233242243443323,0xb3341e3434]) (by decide +kernel)
def n30_d7_2 := decStates n30_I wBank 10 191 [0x7c00048ae000245f,0xbe020245f004122,0x1e3f020122f96c09,0x6368ff281f81e3e0,0x2f84c3e0987e420f,0x197c0118c9e000c6,0x4a47e020c65f0046,0x7f2b1fbd43fca87f,0x400598bef58ff2c1,0x3e000e45f005652f,0x45b010722f802391,0x3f45c7f968fc2b1c,0x10a8be000545f7e8,0x2f8543f0102a2f80,0x17c01000ba00800,0xbe198005f1700,0x20005f0ac002f82a,0x80002f8380017c0,0xbe0f0005f0007e,0x5f12c002f8700,0x2b8380015c08,0x380017415000b61,0x7e718fc471f8203f,0x62e0025f2987e660,0x5f0cc012f8660093,0x12f8560097c1b004,0x97c0b004be0200,0x70047e100025f070,0x2f8960097c38004b,0x96c380049e04002,0xfc7e1c0025d06c0,0x7c481e8903f4707e,0x40801cbe038fd1d1,0x3a1f81003974071e,0x72d07e458fcc41f8,0xfc451f8923f3987,0x4e3f1486e290fd67,0x6210ff2e1f9c23f2,0x1f8863f0dc7e4c0f,0x20b85f011622fe5e,0x12c5c2d8402e16c0,0x10332fba43f0a476,0x961996c200ccb60,0x7e8a0fc651f8bc3b,0x71faaa3f3b07f980,0x607e0c0bcc51f8b,0x2cbe020565f3187e,0x85f154042f8101,0x42f9d40217c1c,0xbe1c0085f0107e1,0x84f020042f89602,0x4cb1f8100215c080,0x5f1887e400fc401f,0x71847e5a8fc38188,0xfdfb1f8a03f1107,0x6e3fcc87eaf0ff31,0x61c8fc0d1f8ae3f2,0x1f8343f5647e678f,0x78381f17df91fbdc,0x7e058fc551f87c3,0x7e360fc08070be0e,0x6588fc08080be380,0x1faac3f3347e1d8f,0x787eb20fcc31fe66,0x43d1fe683f2047e6,0x3f0787f9a8fcb61f,0x30fc081f9c83f0e0,0x443b13c762b8df3,0x3c1d0f41b1d82a3b,0xd4012f042001]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_2 : LevelN true n30_T 7 n30_d7_2 := n30_g7 (decHints n30_P 11971 [0x44a4a004a4a24424,0x44d5df240d47df0,0x49e5df4037df1e40,0x44826df42a242a4a,0x2b4492421b424242,0x42ca5df334442944,0xe42d86df48d1df42,0x4222f03df4096df2,0x2040224a404aaba4,0xaba2424244040442,0xe244926df4e2a422,0x6b4428d1df1e2ab2,0x2ba5df4f86df4244,0x24242e2e86df2244,0x4648df997df22242,0xd7df0223d5df8222,0x23310015d5df2206,0x233a222a8ba20b11,0x8b2328b322a26df2,0x429242b46b933222,0xdf2224071df896df,0x22233222e86dfd86,0x16d5df4848df41b4,0x3a3a113a4a244144,0x5df0b41a88df1443,0xa4a444b26df41bae,0xf2432f1b3443a242,0x349499d1df44f52d,0x23243596df347b43,0x231132343313311e,0xe321e3e26df337b3,0x233222a233a3a322,0xf35337ba3a343939,0xdf064df948dff06d,0x37b31133313317d5,0x1e351e3f26df337b,0xd1df096dfa233a3a,0x3233496df3396dfc,0x7b33596df3439392,0x26623220203e2333,0xa3137b2a26377227,0x32223227b2a3a322,0xdf22323136df2232,0x37b3227b322231e3,0x2e232237b3237b32,0x31a6df1e32323233,0x3df22326df2e27b3,0x27b27b27a6df228c,0xdf22a6df1e28e5df,0x2470df24a6df2dd1,0xa6df2b22b22b22b2,0xd13dfff0df9a6df6,0x6a1e699090929666,0x139a97979a966aa9,0x921e96693e63e91e,0x3422466626691e19,0x311332e62b2e6311,0x6272726222a2a3e2,0x2121222a202eb2a2,0x4e2236df6e24e5df,0xa6df05fe2eb2e2eb,0x323df001df0b6dfd,0x707062a21e0a2000,0x21222a2223b2a262,0x336df1e21e023b21,0x2223b2e23b2e200,0x20202020220221e,0x8f6b6df5b6df0202,0x221e022777623dfd,0xa96962a2a3e7aa27,0xe0223e5df2131322,0x225e7536df727291,0x9238c9238c9228c9,0x30202202222e78c,0x339b6df1e722e727,0x7536df72002923df,0xc6df28c20c6df21e,0xf6d4df2e72e5df21,0xffd1df0bb6dfab6d,0x7069f0cb6df00e1d,0x1e7eb6df2e7db6df,0x3df19f2c6dffb6df,0x223907df324222a2,0x7df4200220023432,0xa222aaba21b24242,0x6b122e1df22ab2e2,0x20b110b2231222b2,0x6df4c6df222e1df2,0x2a8ba322231e23c,0x23332333020332a3,0x332a3228ba323232,0x22e3232323323332,0x45df86c6df82326b,0x231e23c6df232235,0xa3a003a3a2231123,0x3232100133303032,0x21312e3a223a3a1e,0xf0b31332b30b1113,0x6df32645df0b7c6d,0x330b1e323131324c,0x43133130b30b110b,0xb3334a3a20b3a3a2,0x3113a20b3a3a5e30,0x313130b2062df20b,0x231110b131330b11,0x7733736631330303,0x31e1a333a3a32361,0x2e32311e31321e3a,0x131131e2133131e1,0x92966631131e1313,0x966aa96a1e699090,0x9a97171a99929992,0x691e12e96693e61e,0xe63311231e266626,0x23111311332e62b2,0x236173736133a3a3,0x23a30111a3332333,0x11333636df1311e3,0xe2133131e13321e3,0x31131e1313131131,0x707061a31e0a3000,0x31e1a33323332361,0x12e313003131e03a,0x3102302021e031e,0x3777311301010101,0x23a3e7aa37331e02,0x3a96161a3332333,0x133939234e73791e,0x70103020232e791e,0x311131131e732e73,0x3617373613303032,0xe3a31e1a3a32333a,0xe311333736df1311,0x31e2133131e13321,0x2431131e13131311,0x2949441d4df42ab4,0x24df247002442924,0x37df4000ef4df44c,0xac6df04542d5df41,0x40da5df114006640,0x4df138b131002804,0x331339223939310d,0x4df11824df217001,0x1d5df1bb7df1ee,0x586610bc6df08110,0x1101102800745df5,0x2202922298922002,0x41e0707626707646,0x7060502020002000,0xfa5df1180066277,0x939310010008053e,0x7076161301309223,0x101011e0707616,0x8661777060100010,0x100083e0845df55,0x1141939331133100,0x406160088df0616,0xdc6df1e141188df1,0xe151176760808111,0x21e7271e0601e651,0x5df7667669113929,0x75e03e602e60660d,0x10d23df11dc6df7e,0xe31e7171e0a000a0,0x1062e761e71e11,0x3e7601000600010,0xa0201e17e71e012e,0x5521e76b71e0a000,0x6062e761e782828,0x1000ec6df060eb00,0xe75e00d6df03e700,0x605301df51d6df5,0x91e7971e090a060a,0x607a7aa7761e75e,0x7001000900090009,0x41e35e71e033e04e,0x1b449c4df42ab41b,0xb48b4df41bff8df4,0x4262df841441b441,0x4905df440447df04,0x44843b5df4c45df4,0x44af4df444ed6df4,0xf0b44bd6df8d6df4,0x44b65df844480b5d,0x1b83ac4df828b832,0x81ba94df88009df8,0xdf081362df886c5e,0x8baf8a05df180ac7,0xfd6df41e8ab5df0b,0x6df85e4df4e4df84,0x8945df488cd6df5d,0xf0b880b8b15df80b,0x3bc4df41bbb43497,0x1a62df441b1b441b,0x4b05df1448e8df44,0xb5df0b4555df4404,0xdf480e6df44d6dff,0xb24440b40b5e4162,0x8c4df21baef8dfa1,0x6df1b81b8a4cc4df,0x1b2e3df44936df83,0x81b42f1b0b41b1b4,0x6df464372df162df,0xf466805df47477dd,0xb5df0b855df945d,0xdf47d4df4482c5df,0xe40b89d6df8486d6,0xad6df44c90df40b1,0x3fb4df828b8320b4,0x81bc94df82ab81b2,0xdf7df887c841e23e,0xc7df081886c88114,0xdf18800305df180b,0x8288ab5df0b813c7,0x848e4df280847df0,0x5df488937df627df,0x8d4df8ce6df800c4,0x5dfc15df08fe6df0,0xfe65df083f6df0d1,0x109df3882200d65d,0x9df88389b4df88b,0x6dfa36df8b94df82,0xdf84e3df3e3df8b3,0xdf051df8e86dfd86,0xf83c6df4c6df8151,0x7dfff6df88852fe4,0xdf8c3f818708dfe8,0xdfbf4df89f6dfae6,0x41fd15dfc15dfcf4,0xdf1816f6df2f6df8,0xdfbe6df81b5df2b5,0xf87e4df6e4df8af6,0xf8557df7f6dfee6d,0x65dfb45dfa45dfc3,0xdf7e6df51fd65dfe,0x4dfc82df8f6df0f6,0xe6df9e6df634df53,0xd90dfe90df4f6df8,0xf5f6dfde6dfc44df,0x2429494e23df401d,0x7466454244242249,0x664777466607707,0x47df404bb5df1140,0x6df04400c24df42e,0xf4337df40004427e,0x294b92240440354d,0x2b04df22ab222922,0x8df2517df664552e,0x7df6662914df2436,0xb110b00662777b0,0xdf9e6df205500202,0x7df827df241e28e6,0x7df000644df422c3,0x2d07df002e07dfc0,0xb42b42f09df43c40,0x404241b0021b006,0x4405df04770ac6df,0xdb5df4468df40060,0x4000ae6df047e0,0x408cf0b07df00040,0xcf0417df0004000,0x20020292423b4940,0xdf04664777060424,0x5e0eb5df11400c05,0x420043e0ce6df04,0x617df717df1e0400,0xbb4340bcf2b0df00,0x21b441b32c4df41b,0x9e8df441e3f41b44,0xdf447c44505df144,0x8df11e40401143a8,0xdf404fb5df0b41b8,0x817df0262df48457,0x404f65dfde6df444,0x2244917df43d2e40,0x2e2022002e23b3b,0xd95df002023e0520,0xad8df6d6df1a5df0,0x83f52e00c5dff1f,0x86e08af0fe6df2e,0xf501dfb37df817df,0x321df0527df133d,0x4b406b92b428c494,0xab01b00ab6df0242,0x4204006647770604,0xae1df42e01c5df11,0xdf3e04000f6df2e0,0x50f4e37df4040c07,0x1b240821df0727df,0x3c4dfab4df22aaba,0x242ab00ab22002a4,0xb86f81b21b24221b,0xdf47077547df064e,0x237df7c400066ef4,0x3e02c5df3b5df141,0xf6df80086f8657df,0x20200400451f0801,0xdf3e06df3d43bf40,0xdfbb4df6b4df3309,0xdf5e3dff36df35c4,0xdf1b21b2251dff86,0xdf647df1322df7e1,0x4df714dfae8df468,0xf4535dfe15df11ff,0xc5df114bd6df8d6d,0x2c5df3c5df3b5df3,0xf7e1df757dfa37df,0x86f6df2f6df8e15d,0xff6df007df8375df,0xd37df51f375df080,0x3bf4440202734df,0x202322233b32443d,0x1023e08e1df20022,0xdf4c5df119d6df00,0x8e1df00bc5df0ac5,0x3e051f1e03f6df00,0x423494084a3df004,0x6041b0022406b92b,0xc5df114006647770,0x47707704e6df045,0x4f6df041e0cc5df,0x4785df1e0ef6df00,0x240041e0d07df2e0,0x4df3409df3f06df0,0x6df36c4dfcb4df7b,0x51df096df6e3df04,0xb747df1551b21b23,0xf11005dffbbe8dff,0xdf11ad6df93ff15d,0x5dffc5dfdc5df6c5,0xdff15df55b37dfec,0xdf107df8475df5f6,0xa85dfb85df080ff6,0xf40202834dfe37df,0x33df3d333df4917d,0xe022e02223b22443,0x23e083f01e21e022,0x7df82a5df0e95df0,0x4b407fe04b5df8a3,0xe06b2e046b2509df,0xb24b22e0bb6df022,0x5df1e0600ae1df04,0xdf4d37df40206610,0xdf5e08f6dfae05b5,0x9df3c1b2b45e0e07,0xdb4df2b1b019df60,0xf6b1b0083c47c4df,0x6b41b1c3df00886d,0x81b6b1b6b46b1b1b,0xef4df4332dfbe1df,0xfed6df40006405df,0x5df7bf4ae8df647d,0x8857df3e07c5df6b,0x809f6df800be1df,0x347df004004575df,0xdf4747df40ca0df0,0xb4df2709df1b4533,0x57e3df00246df54e,0x41b21b220024554,0xf000205df40857df,0xdf3a5df0a5dff95d,0x47b5df4757df44a5,0x83f86f505052e040,0xf0357df257df5454,0x28a828631df0421d,0x8446df346df1e8a8,0x196df89e3df8e3df,0x740df85c6df83af8,0x567df686c571df88,0x67dfab865f4df787,0xc80025df189a8df8,0xdf8b5df180c67df7,0x89d4df8667df82c5,0xce1df8077df967df,0xc67dfe57df8025df,0x67df775df675df8,0xf934dfd82dfa67df,0xdf0a0dfd67df367d,0x1dfe67df767dfd44,0xa422a1b24833df60,0xe3df00546df22002,0x41b21b24221b242a,0xf064ebde1df1e0ab,0x664f4df47077c77d,0xdf141b77df7c4000,0xdf0041e02c5df9b5,0x770df0777df00de1,0x77df402020040040,0x33dfb33df4b77df8,0x9da4df222a2a924c,0x139294621e69002a,0x7074ab44e623e691,0x666221e1d77df400,0xf20ee1df22041e62,0xdf1147e62010f77d,0x23c4df1e2a222d33,0x622727722608fe2a,0x87df202a2a2ab26,0xdf22fe1df7e21212,0xf1b287df1b9e2187,0x71e0a000a020f33d,0x1e7828282821e76b,0x6060ab0604e76,0xe04e7001000687df,0x1e0a87df000f1df2,0x73fc87dfb87df5e7,0x13392239393143df,0x7a7df661e1331133,0x661a24df18168df1,0x4554661777a97df6,0x11027e6df020100,0x101b97df01e10011,0x3303023224b3221e,0x211c04df2232321,0x8a7df21e13232120,0x707f97df01007077,0xd45df0be97df0b21,0x8e6df23e0222001,0xa7df012121221202,0x3133922393930210,0x113311d04df138b1,0x660770770b661113,0x5df550b6617770b6,0xdf127d7df1010045,0x101e1029e6df0824,0xf00744df10c7df11,0xb110b02111011a7d,0x6b2119df809df320,0x2230028006b3032b,0xe4df770bc6df0801,0xc68df4601fe4df0a,0xbe6df7e04a71df,0xe82df0a97df00010,0x5f92f00f97df0b00,0xb00892df05a7df01,0xb3b92021008a7df0,0x1223002023092223,0x8df4101662777060,0xce6df5e04b71df07,0x7df2200021e01000,0xa7df0b00b92df06a,0xfbb0b30b099f1008,0xdf3336a4df0b894d,0x4f0b3232be3df946,0x10b4ce8df40b111f,0x8df0b0b7c480f4df,0x8df0b40406c0b8fc,0x55df40b0b298df58,0xb8bd7df0b080b0b5,0x25dfde6df0362df0,0xb01010b11aa7df2,0x11ba7df0b0b11fbf,0xdf909df1c216df0b,0x4dfe94df994df219,0xce3dfb46df0e1c8a,0xdf940df6c6df3232,0x68dfdc7df503f870,0xce4dfe14dfde8dfc,0xd6df5d6df81f4df5,0xbfbaf1bf281df58c,0x285df875df855df1,0x25df87f6dfee6df8,0xf010e87dfd87df84,0xd7dfeb7df41f425d,0xf0101875df870dfc,0x110e0b88e0fe97d,0x202201e23b3b22,0xd6df2023e062f223,0xdf0e55df755df556,0x1f1e0fe6df000f55,0x100b084e062f004,0x92b6b28ca09df92,0xb0300cb6df0206b3,0x6de4df7770601228,0x770687df0845546,0x2e0565df0465df77,0x7df1e08f6df0f6df,0xf00100165df1e0a8,0xa7df1a7df2e0b97d,0x100fb7df0b001000,0xf22a8ba3220921df,0x30302a39a4dff94d,0x123323218b008b13,0x77ec7df061e1321,0xb7df7c866ee4df17,0x55dfbaf6c86d8dfd,0x41f0801f6df84e08,0x2102101010011100,0x33222e30b110b0,0x13e0130033113013,0x71df7d8df9d6df10,0xdf0695df00955dff,0xf1df03f6df1e0995,0xf11aa7dfae011001,0x5a3df00fa7df343d,0x13092b6b3339301,0x6617770601300313,0x2004081df8d8df4,0x12e010004f6df002,0x3df000b7df1e0100,0x4df0a4df2e3201ba,0x11131131331333aa,0xdf1e1ee8df1fc7df,0x1975dfa55df55ad6,0x5f6dfc95df1b95df,0xf18975df111725df,0x111c85df1010e87d,0x1110b111ba7df010,0x321e022e03223b32,0x7df823e012e02032,0xf0595df0f45df8eb,0xf4c82b807fe0895d,0xa4df2b8319dfb09d,0xc804c084c8ba4df1,0x8bb3df00a86df6b4,0x86b6b86b0b86b86b,0xe4dfae4df79f05f8,0x7dffd6df86fe4dfe,0x5df581df8de8dfdc,0xaf6df84e0b55df05,0x8dd7df00825df080,0x992df09c7df0005f,0x15f92f0cc7df0b0,0xe30b801dffc7df0b,0x1e313001132a4df1,0xdd7df01310102e1,0x155df0bcd7df0b11,0x1a95df1795df1000,0xd7df2e12e0101010,0x38a328a3282e1009,0xe3df33d46df13383,0x311337af3296df1d,0xc8617873e7df61e1,0xf255dfeb806e7df7,0xa75df1e18b8855d,0xdfbf6df8184e7df1,0x18a25df925df86e7,0xdf17e7df1a75df1e,0x3df115e7df1e1a34,0xf84df222a2a92244,0x292621e6990902a9,0x6df24e623e691139,0x718b222eaf2221e,0xcf6df21e62666007,0x7df5e60111022020,0x1e2a322543df11be,0x228b23322a39a4df,0x1133232123321332,0x2662172772261e13,0x222c81df2223e6df,0x2111e21102a1a18b,0x2222f1df222df6df,0xdf1e12121221e18b,0xf28b32643df11ce7,0x23218b338b133a4d,0xdf120f7df2131133,0xb2b81df22e6dffd4,0x7df1e12b12b12118,0xa020743df11de,0x332321e76b732e0a,0x6df0604e761e7311,0x8b000d81df0004e,0xef6df004e700606,0xdf115f7df7e7015e,0xf28ac09dfa328843,0x16df8a3d84df984d,0x46df133a74df8334,0xf3396df1ee3df33f,0x6f7df61e13113378,0x6dd4df17877ef7df,0xc86d8dfaf7dfab86,0x5df1e18b80b25df6,0x8108df7f7df110b7,0x7dfff6df811424df,0x5df3f1df8508dfbf,0x1e1e87df8c25dfb2,0xcf7df1c75dfb75df,0x118f7df1e1b34df1,0x4dfa84df2e3943df,0xdf1113113312e3e8,0x53bf1e1fe8df1ff7,0xe101d85df1e193f5,0x7e1d25df55107df1,0xdf1e1e85df1d85df,0xdf111943df1119f7,0xdf884dfd09df3316,0xe3df33056df13b84,0x31133c9f3496df1f,0x24df808df008df1,0x408dfff6dfed4df1,0x1e87dfc25df671df,0x4df1608df1c75df1,0x43df11208df1e1c3,0x3131e13c84df1e3a,0x8df1132e132e11e,0xd25df55107df1119,0xfee1b3f1e85df2e1,0x1e1a43df3e1308d,0x20a000a02032e02,0x7df9e0311332321e,0x7df1e0532df00094,0x600011e00d7df1d,0xdf000277df060707,0xe0aa00a08b1e0c32,0x2e0b43df11b08df7,0x92601e6a000a0209,0xa47df06e6911392,0x577df05e6017e,0x7700708b1e0e32df,0x43df11c08df5e600,0x20a000a02032e0c,0x7df5e0311332321e,0x60707060015e0b4,0x8b000eb000a77df,0x3df11e08df7e0100,0x20a000a022e020d4,0x632dfae05e21e0,0x60707062e02d7df,0x18df000aa00a0ab0,0xb218df1b7e010000,0xa000a022e0053df1,0x6e691139294601e6,0x3d7df00732df1e0,0xf0007070ab05e61e,0x1145e6001000318d,0xdfa3b222002253df,0x264df164df22ae09,0xf3df00156df2a3b,0xb3b223b223b23b22,0x7df3e01e1f008b0,0xe1f000b04f1df02,0xdf27077918df0620,0xb1818df7c0b662d4,0x855df355df7b0,0x18df0b0220220202,0x901dfa01df818df5,0xe020a000a022e00b,0xdf00832df8e05e21,0xab060707062e04d7,0x618df0008a3df000,0x18dfc18df7e01000,0x62e090653df4afd,0x2e7376df797a060a,0x32e03e701e7935e9,0x67aa77a76071e0,0x2df1e0f18dfe18df,0x10003000f72dfe7,0x21e3792e791e70,0xf3df1e6a925a9249,0xb491139925992463,0x7df41e670eb570a,0x497df005f1df5005,0xf47e6628df666010,0x1e6e05df51e1328d,0x8df4e6828df628df,0xf51e1528df466672,0xf1e692929002953d,0xf0507df911364f3d,0x10597df1e605f1d,0x1228df666828df66,0x666928df66d05df1,0x21e727a000a022e0,0xc47df006e72e255,0xb1e0660062e7676e,0x7001000a28df060e,0x1f5d28df722e721e,0xe6a111a131900352,0x708b2e1319393631,0x1df0607df1e67011,0x4e6166600100106f,0x11082df111328df1,0x11e613e6e28df2e6,0xe717a000a032e01e,0xe012e06e71e11e31,0x428df062e7671,0x76010006000282df,0x420021e1712e711e,0x4df0c4df22aba1b2,0x76df476dfab2a43c,0x22ab1b24ab2ab005,0xb65f2ab1b24a51df,0x41e0a0eb8a0ab41,0x338df06408080080,0x400066e54df47077,0x4df141138dff28df,0x202004004ec4dfdc,0x302a53df4238df40,0x5a4df228ba322330,0x238b008b3a39a4df,0xb831cf238b323323,0x808081e0a013a08,0x7077738df0630030,0xdff28df866a54df3,0xdf382df8cd8df638,0x30303000564df464,0x2e0200b330b02302,0x9292601e6a070a07,0x2df1e06605e69113,0xaa661e05d7df0093,0xa38df0a660666,0x8dfe38df1e0582df,0x6600b80df11e0d3,0xdf11148df66602e6,0xa000a022e020b53,0xe23b222e0676df02,0xe0d47df8e02223b2,0x60707062e06d7df3,0x48df0a0eb1e0aa00,0x8df848df7e010005,0x32e030c53df38f94,0xe07e31e030a000a0,0x8df060707063e03a,0xaa1e0682df00044,0xbb1311e35e0a011e,0xf19393311314df13,0x1e24df9f8df1068d,0x114462df241f24df,0x54df11844df41741,0x2e141616a48df414,0x1939331133141e14,0x2df041d24df268df,0x4761674761611056,0xdf111c88df111417,0x3e14176167476454,0x462b1e6900241e14,0x132e7db6df727959,0xf1e7050466606691,0x4df766766010b97d,0x114666554df2e625,0x3631e69003711e75,0x660661e7371e1939,0x1e7010107f1df046,0x1654df76612e6766,0x292666ca3df2e71e,0x1392926214df1e69,0x8f1df2a07df1e691,0x48df5e6211c97df2,0xa1113003163df11e,0x3e11e31e717a131,0xdf041e700b24df10,0x7614e767010109f1,0x13e712e762e16177,0x1e04df13bb134e17,0x24dfb68df1939331,0x1110b0762df00b19,0xf1174761670b7616,0x44df411598df788d,0x58df761670b76118,0x2e6900251e154e10,0x72795926f04df62b,0x606691132e7eb6df,0xdf50e07dfc07df66,0xa7df1a7df1e70ef1,0x6944df2e6057f100,0x8df666766b44df76,0xe69003711e751105,0x1e193936014df632,0xd07df6660661e737,0xe61e701010df1df0,0x54df766766a44df2,0x2666da3df2e71e11,0x92926a04df1e6929,0x1df2f07df1e69113,0xdf5e62112a7df2ff,0x73002b563df11158,0x19dfa3251e7956df,0x3ac3df9c3df22ba4,0xdf51e731133532ba,0xb14dfa14df00ec6,0x3a7df0b050117df0,0x9f62e7670d70df10,0x789f3e7092df3e78,0xf0b777657b511617,0x27200253cf11558d,0x24224a422a2241e7,0x24006200641e71e,0xce76777670202022,0x8df4034df2141224,0xe7273002663df475,0x1133232a322a3221,0x202006200611e73,0x29e7677767021022,0x7c14df2221e8df22,0xf79790090b110b77,0x9a969a9692e7776d,0x4b900991e7937e,0x7a7a767030304b04,0x91e793e792e7a796,0x79790092e3919199,0x3e9a969691a1611e,0x4b900991e7919111,0x703104b304b04b00,0xe791e7a7967a7a76,0xf9992e8df9997793,0x720023113777cc3d,0x422a1b241e7a56df,0xe71b21b24221b24a,0x460eb002df60ab41,0xf06a7df00002df00,0x192df62e7670e70d,0x7a0df3e7192df4e7,0x41b58df958df41e7,0x58df46c3df5c3df1,0x601e692e0763df4c,0x91139292a000a020,0xe6015e0e47df06e6,0xeb0007066602e607,0xdf001000f58df070,0xf72002963df11268,0x2519df3b21e7b56d,0x1e73b23b23bcb3df,0x617df033f08a7df,0xe78a0df1e70202df,0x68df858df7292df2,0x730022c3df592df6,0x19dfa3221e7c56df,0xa3eb3dfdb3df22a6,0xe73b3213b1233232,0x717df6011608b0b1,0x8a7df0b0302df0,0x7acf62e7670033f1,0xdfacf5e7392df3e,0x768df958df0b778a,0xc3df692df0b3e8df,0x568df0b7774c3df3,0xdf0b011df1868df1,0xa020601e61e0b63,0xe06e691139292a00,0xe07d7df000a32df1,0x8df066602e607e62,0x771e0792df000a5,0x63df11b68df7011e,0x4343c86df4d56dfc,0x40411141dc6df929,0x6440772df4962df0,0xf44cbf4447646747,0x47c92df44747958d,0xbf141568df0b2e47,0x13e3141145b4114a,0xf17f7df111fb1191,0x11fbfb101010108d,0x55c58df761671761,0x1fb2e1868df1fbfb,0x14717111717d68df,0x84dfa16df1115b11,0xb23b27f3df066df3,0x6df4436af33b6df3,0x40f62df0e6df44d,0xf414102020b0b1e4,0x62dfa62df911df56,0xb73dfe63df372dff,0x8df488dfe3f14bf4,0xb110be63df56f19,0x3b23b28f3df166df,0x6d6df314f35b6df,0x2df4817df0072df,0xf01f414105054445,0x72dfa72df972df40,0x98df5502dfe3f55b,0xb110b501f498df3,0x8b6df32b344266df,0x172df04bd4df4343,0xf41065df44787df0,0xe140b1e47471a48d,0x10b411411445b461,0xdf3392944366df41,0x4bb4343fb6df49b6,0xdf40272df04cd4df,0x6265df44b87df602,0x8df4441417476764,0xb411411542e1405,0xbb33bb13bb3bb411,0x331b34a321ba3241,0x388df7c41441311,0x4bf404372dfa62df,0x6174610b110b4e3f,0xd63df0b4e1414174,0x3df0b111d88df17b,0xf09d6df3113e31d6,0x10b111aa7df0472d,0x3df1f63df3e10101,0xf63df1e1fa3df1ea,0x939331116a3df114,0xdf0572df04143113,0x767616885df115f7,0xb3df14145e14174,0x117e311141144111,0xf5d8dfad6df31133,0xdf917df015df672d,0x7dff25df702df398,0xf18f7dfe75df11ba,0x95df1f85df11208d,0xdf12b3df1500fe11,0x10b073df151116b3,0xf13b74df3516df11,0x1b3419f3df33466d,0x33851df53596df43,0x2df488df41441311,0x35df45498df544b6,0x5df11308df9f7df0,0x141414141295df09,0xb3df1b3df3b3df4e,0x73dfd63df55b3df7,0xe1311e3131e11e30,0x10bc62df198df0b9,0x73df01fe1f75df2e,0x118b3df14b3df110,0x246bf3df1e692921,0x9113995994a925a9,0x42df5051e6df41e6,0x802df55a17df4044,0xb403fe6211ca7df4,0x6df51e147b57171b,0x3666df13d74df361,0xa321ba3241cf3df3,0x7c41441311331b34,0x372dfd62df0c98df,0x2dfc98dfb17df404,0x7dfda7df4a02df90,0x746160f085df118d,0x11bb44e141417461,0x3df1e147b173df01,0x241bb33bb1323217,0x3113322324a322a3,0x42df023e6df41441,0x4b02df2404242df1,0x74617461211ea7df,0xa1bb44e12b412b41,0x3df1e147b273dfa1,0xdf00866df1300227,0x2324a322a3241df3,0xdf00ab41e0311332,0xc02df00400ebc02,0xdf0109d7dffa7df0,0x100170617061485,0x3df1e1bb41e01010,0x301373df1e147b37,0x85df1e014e03004e,0x3df07a3df1e19e04,0x2b017a3df3e0118a,0xa3241e7966df7300,0xe7311331b34a321b,0xdff32df004e6df41,0x7df0d02df0400042,0xb4ce76777670100b,0x1e147b573df6161b,0x3484df27b32573df,0x3996df2217b337b1,0xa6df7a6df227b325,0x22131137ba325a38,0xdfa57df255c17df1,0x7df02c81df505b57,0xf612b512b512111b,0x444df7561756c48d,0x8df51e1478df4e17,0x716df7b5a1a1bb47,0xf33a66df13e74df3,0x6df353696df1ef3d,0xdf13113a325a32d9,0xdfd17df1524dfe68,0xf135df622df55537,0xdf6c505b67df867d,0x185df112b7df0135,0xf4e1756175615151,0x1bb578df51e1578d,0x3df1e692927b5110,0xe96df229959926ff,0x1e5dfa925a9f96df,0xf6660f8df669113a,0x722df55637dfe17d,0xaf505d57dfc57df2,0xdf4e62113b7df02e,0xdf2e6e34df7e6e34,0xf51e1678df666f44,0x97b57171bb678d,0xa969a964e91e7979,0x4b9050492e71e9,0x7964e79703030099,0x91e34e797a7a767a,0x1e72720029919193,0x71e2a425a5244554,0x65006402502422e,0x6e7677764e702020,0x251415ca8df45454,0x1319393631e69393,0x2df241e61e1a111a,0x1011101d77df14e0,0x711171bb100fe61e,0x73003666773df2e1,0x1a111a1311e31e71,0xe77df105041e71e,0x77764e7010100110,0x200262e164e16e76,0x228255225eb00eb5,0x81e08282a825a5,0x808a0eb5a0ab8005,0x5706570650050050,0xf55af5878df1e050,0x21df15ea8dfda8d,0xdf1e69002382df51,0xa922992599226004,0xf17df1e69113a925,0xf00822df500737df,0x7df70eb570abf17d,0xfa78df05fe60105b,0x8df083df51e1e88d,0x82df51e13b8df2b,0xdfdb084dfdb816df,0xf5f3dfdbb66df856,0x1dfdb796dfdb104d,0x2141dfadb20bdb95,0xc6dfdba8fdb0badb,0xad4df624dff68dfc,0xf6b8dff47df027df,0xb735df235dff02d,0x2dfe62df0bb8df7c,0xb8df7b7df0b00b37,0xb48df0b7cf180dfb,0xbd34dff82df7b8df,0xb6361df78b8df60,0xb0b0b35fcb8df0b7,0x411df1c8df5b8dfb,0xeb8dfdb8df0b00b1,0xdf0b873df0b411df,0xc66df520026cc71,0x223b255225204df0,0x1e03b23b2a3b25a5,0xf00500157df227df,0xab227dfc35df835d,0x95df00eb500157df,0x280df08b7dfb3f3,0x570657065005005,0xf5f88dfb78df1e05,0xf5b8df183df5511d,0x26c51511df159b8d,0x232323bb33bb3323,0x223323323a322a32,0x87df1b2312df21b3,0xb02341df241df020,0x372b631b32b32330,0x13a1bbb1b1e371b6,0x3df0b33c8df31ba3,0x223b523b23b2e297,0x5a5223b2552253b,0xb3b52253b23b2a3b,0xb02a505a3b23b553,0x575657562e523b23,0xdf5d78df2254b54b,0x13b156c8df3b5611,0xe69584df28c923b5,0xc9259a96df2268c1,0xca975a970c6df728,0xf6661f8df6691138,0xb22df55837df327d,0xdf505487df387df2,0x4e6211ab7df02a31,0xf66a666a6a6f34df,0xf666054df2e6f34d,0x83df511098dff78d,0xf51e19c8df8c8df2,0xe3a313a01fe3c31d,0x3587df3255427df5,0x373637366e303330,0x1e0a31313a5e322e,0xa0209592601e6,0x74e06660669113a,0x188df03fe63e0700,0x2001000dc8df0511,0x257df0222002e20,0xf54bf9e0935df5e,0x1036f550512df54,0x6df2200200036f2e,0x3b23b22304df0007,0x223b22a3b22a3b22,0x357df527df1e03b,0x8b0b935df0512df,0x72f000b00172f0,0x2022706270620202,0x6d8dfec8dfbb0b02,0xd8df0b6c0b1711df,0x3df0b711df1d8df0,0x1e21e022e021e0a7,0xdf4e01e2a000a020,0x66e0bd7df5e0457,0x2e03a8df2e070607,0x11df5d8df388dfeb,0x1000fc8df0b73df9,0x1c184df1c916df00,0x4df6f3df1c176df5,0xb6df1c55896df540,0x1c7c6dfa1c25a524,0x724df078df51cb2f,0x557df937df627df5,0x35df335dfc22df55,0x408dfdf7dfaf7dfb,0xf0335df1505708df,0x3f7d8dfdb7dfb35d,0x75657562e5285df0,0xf6c5e44df58d8df5,0xf5298df588df281d,0xfec8df383df5a11d,0x3e051a11df15fc8d,0xa000a02025521e02,0x6de0657df3e01e2,0xf54bf0eb2e070607,0x5001000fc8df0540,0x5523536b6df504df,0xdf593f555b37df3b,0x5105050508df5bf7,0xdf398df555050551,0x1d8df0d8df2e5498,0x50106d8df5551151,0xf73002b540f05011,0x22b32b32b1e7276d,0xdf1e73113a322ba3,0x87df0b0712df0727,0xb00f21dfe21df006,0x62e70d7f10fb7df0,0xdd8dfbb0b5e76777,0xb1ed8df10b61116,0xf1e69292777c73df,0x925a92295926604d,0x7df827df1e69113a,0xf887df2e22df55c3,0xc7df0258f505987d,0xdf788df03fe62110,0xdd8df483df511598,0x32c6df5331751e17,0xdf5e37df1fb9113e,0x1cf7df365df55c87,0x51511101010608df,0x1114117176761611,0x76162e1ed8df1515,0x4df1e31171761671,0xe3b96df3131e1368,0x1e1a111a132e1311,0xd7df2e12b12df21b,0x1716166e1011101f,0xbb1d73df2e171716,0x31e11e3111a111a1,0xe1a111a132e11e31,0xd12df9d8df927df1,0xdf2e11c7df1435df,0x17166e10111018e7,0x1bb1e73df2e1716,0x693931118a3df111,0x11a132e19393631e,0xdf246662f8df66a1,0x11010e7df2e14e12,0xe614e6044df2e601,0x1171bb1f73df3e17,0xe91e717900966671,0x2e7a161a162e1911,0xb101104b104b04b1,0x4e712e7170011004,0x8df2e1a7a767a716,0x3777993df2e179,0x1a132e11e31e7173,0x11021020212e7a11,0x77768e7006100610,0xdf2e1898df2e1776,0x31e7173003777a93,0xf1e7a111a132e11e,0x1102c7df1050b27d,0x8e7001100ae7df10,0x2e1888df17767776,0x130037777b161116,0xa132e1311e313001,0x100108081e0a111,0x110101a011a08b10,0xf2e1706170610110,0x3000c93df2e1998d,0xe1319393631e6900,0xc27df1e6a111a132,0x8b10010010f12df0,0xdf2e100fe6701170,0x3666d93df2e1a98,0x2e1311e313001130,0xd27df1e0a111a13,0xb1100100110022df,0x101b3f100110018,0xf170617061011011,0xb2e1d98df2e1988d,0x3131e133b1e30007,0xe1a101a132e1311e,0x1a2e13b123b23b1,0xe171617166e101a1,0x11e93df2e10a8df2,0x632e69784df33931,0x3939c96df36904df,0xdf66a171a172e131,0x22df2f27df6663f8,0x111012f7df2e121,0xa6a614e6144df2e6,0xe11a8df3e166a666,0x31e11e36660a3df2,0xa111a132e1311e31,0x12222df2037df1e1,0x6e10111013f7df2e,0x2e1a88df17161716,0xe61e01117b1a111a,0xa0301e19393601,0x700078e0666066a0,0x2a8df01e100fe600,0xe11e36661a3df2e0,0xa111a132e11e3131,0x2dfad8df237df1e1,0x4e13c7df1535df32,0x11101708df1df7df,0x88df171617167e10,0x7b101113a8df2e1b,0x1e11e31e012e0111,0x6de017e0a000a030,0x3a8df01e1706070,0xe693930108a3df2e,0x111a132e19393631,0x2422df2337df1e6a,0xe60111014f7df2e1,0x11172e1c88df100f,0x3131e11e36667b17,0xf1e1a111a132e11e,0x1df7df2e193f553b,0x1b3f1011101708df,0x1d88df171617166e,0xe31e012e01e17b3e,0xfce0a000a0301e11,0x1e170607066e0b3,0x1e6900201008a3df,0xe6911392926804df,0x7df0822df0737df1,0xf114e8df5e60104c,0x7876df73002b182d,0xf1e7311332b32b1e,0x5c7df0032df0047d,0xbfc115e8df5e7010,0x2b1e7a76df7cb002,0xe7cb2bcb2bcb2bcb,0x7df0232df0147df1,0xf6e8df5e7094f07c,0x2ba83dfd11df7e8d,0xc2b1e7986df73c00,0x1e73c2b3c2b3c2b3,0xc7df0332df0547df,0xdf9e8df5e7044f0b,0xc002bd83df2afbe8,0x2b4c2b1e7b86df74,0x7df1e74c2b4c2b4c,0xf0ec7df0432df084,0xee8dfce8df7e7079,0xf13002e83dff11df,0x3113323212bf002b,0xf0d32df0377df1e0,0x102bf100d7df1d7d,0xdf116f8df0101010,0x4df1bebb32df8f83,0x9df4943c4dfabab,0x14df4019dff09df6,0x3b4705df9605df48,0x343309dfff8df43b,0x81b1b89c5df8c5df,0x2df8709df0e3b448,0x3b83b109df83b4b3,0xab41bab44abab96f,0x41bab1bab4ab1b1b,0x44b244df44509df4,0x3793df4409df444b,0x39a4df8bf94df833,0x119dfb09df809df9,0xf4df3f14df8319df,0x9df009df83f4df92,0x5df981df8219df90,0x81e380e3bd55dfc5,0x3b83b209df8383b3,0x33b3b3333b3d35df,0x8b338b38b38b338b,0x44df3a09df338b33,0xb330b34b334b33]) (by decide +kernel)
def n30_d7 : List (List Nat) := (n30_d7_0 ++ (n30_d7_1 ++ n30_d7_2))
theorem n30_l7 : LevelN true n30_T 7 n30_d7 := (LevelN_append n30_l7_0 (LevelN_append n30_l7_1 n30_l7_2))
def n30_x7 := toC16 n30_d7
set_option maxHeartbeats 0 in
theorem n30_len7 : 575 = n30_d7.length := by decide +kernel
def n30_d8_0 := decStates n30_I wBank 10 34 [0x7e120fc1d1f83e3f,0x51f80a3f0a07e048,0x1876030fc021f89,0x7c5b1f8463f1587e,0x3f0287e270fc0e1,0x18ec031f88c3f05,0x78e43f18c7e090fc,0x47e2e0fc011f8003,0x1c1f8083f0ac7e19,0x712c7e1c0fc201f8,0x207]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l8_0 : LevelN true n30_T 8 n30_d8_0 := levelStep_fast (nl := 575) (nx := n30_x7) (decHints n30_P 2380 [0x9f1dff6f2dd1a1da,0xf1df80f2ac1162df,0xd1617171613f1df2,0xfa1f0d1132df71f5,0xfb1f4eaed4ead22d,0x212ea1d2eaccaa91,0x4d117ddc26d2fd12,0xc11f3f1e12b12b12,0x5f8b1df3a1a3dd1e,0x16171716183ff2f7,0xbfcd1232df24f00f,0xf852df20f1c22df7,0x90f33b2f1352f3a8,0xd111cf3381f365f1,0x59ff8f132fa7f134,0x20f1f2f75fe4f88f,0x9f1940df740dff4f,0xf110f11c1f142f14,0xdf6a6a66698f11f1,0xdf666af1df6667b1,0xdf666332df3e61f1,0xb7f1e69292766b22,0x360df66911392926,0xc7f229f2f50df666,0x695f2e6210f1134f,0x5d139f11ebf2cf3e,0xdf00f16b1df3a1a3,0xdf8afbc1bf1df770,0x1d52df77cf1610f1,0x5f412df6870df17,0x52df33f1522dfe1f,0xdf13e60df3170dfa,0x370df1b60df33270,0xdf62f1311334cf3,0xdf85f57f470df1c6,0x70df15cf1169ff60,0xe1f05f1e1d60df1d,0x2d860df960df33f1,0x2cf1df2bbf2a13fa,0x2727262ed1df2d7f,0xa42dfc5f17f2aaa6,0x5f1eac32df6cf0d2,0x23f1e26ea13f5eab,0xf2c0f2a5f27f2f7f,0xf2b22b22b22b2281,0xbf79f18f4cf77f54,0xe5fc6f99faebaebb,0x7f5f697f2d1dff0f,0xf9cd2f66bf7480df,0xfccf8cfc90df542d,0xdffb0dfcd61fb42d,0xb8a0dfebea0dfa32,0xe0feb0b0dffa0dfe,0xfeb2b0dfbcfeb15f,0xeb6debabfeba5f27,0x5facf92fc8f5b0df,0xf0cfcbf9cd2ff0fe,0x9cf88fd1f12fca0d,0x5f0a0df25fa4fc2f,0xdf29f82fa9f89f3,0x66fbf85fa2f47f7a,0x1df666da1df6a6a6,0x6672e6dd1df666df,0x92632df666c42df6,0x392926dc0df1e692,0xdf28d66622f66911,0xf3e62111d0df20a0,0x45f1164fb4f2e674,0xabf0df7b17fb80df,0xa1df30f3e0dfa7ba,0x4f8cfd90dfca1dfb,0xf43f44f94fff1dfc,0xdffe0df6b8fbd1d,0xe0df703fe52df7af,0x16fd0ff02df6e2fc,0x522df09f11fa52df,0xf63f7bbd0df7b0af,0xf7b04fdcf7b1e0d,0x7bec7b9d7b18f7bb,0x8f08fd9f0f0df26f,0xdbf55f06ffbf8bf2,0x5f9bf1afed0df98f,0x84f39fd4fa0fe9f4,0x60df16fd0f09f11f,0xdf777a6a2d860df9,0x77aaa4c1df777002,0x77812df777432df7,0xea912df777d42df7,0x1df6ab1faea19f63,0x501dfff0df61e730,0x1df603073f0e0f0,0x74af677dc0df677a,0xadcf3321f77b7f67,0x401df7901df7a19f,0xf701f738f7011df7,0x601dfa91f9eae01d,0x801df001df15f56f,0x11df3cfd8f90f5af,0xa7aa1e704fb60df4,0x76661a1df0a1df77,0x7612df777532df3e,0x2712df777e42df77,0xb24b2677740f6200,0x11df677664b24b24,0x11df092f0c11df6a,0xaf76767676032f0d,0x77d9fc60dff11df2,0x2df777f91df7a7a7,0x6667773c1df77730,0x512df777f42df777,0x6777321df6bd002b,0xbd2bbd2bbd2bbd2b,0x35f036f421df6776,0x7766042f05bf089f,0x37f795f677674f66,0x777e9fd60df821df,0x2df777e91df7a7a,0x32df3e72c1df7775,0x2b666012df7777,0x2b32b6777a21df63,0xdf0ecf677631133,0xb4f677601048f07a,0xf1158f2cf6677667,0x7070601ea66fa84,0x32df931dff21df06,0x602df631dfd7f08,0xac0052dfa31df68f,0xea66fa702df731df,0xab5f6ea14f231df4,0xa0df06af1e0aed2e,0x202052f0531df08,0x60dfd5f831df0202,0x1df6a6a666bd0dfe,0x2df932df4e6766c8,0x6202df102df1e6c5,0x2e3f666152df66,0x1392926ff0df1e69,0xf031f6a11df2e691,0x1df66010641df0ac,0x1df666941df2e684,0xa2f21df008f1174,0x2dfd51df0b81df2a,0x7af3af6070706054,0xb51df151df02d1df,0x1df851dfbc0252df,0xdf00351df22002ef,0x3b23b23b23b22001,0xfd51df07af3af1e0,0xc9f78fca0df0cfcb,0x20202251df0e4f0,0xff60dfb9f951df02,0xf0eaf2a0a268f006,0x60707060852dfa6,0xb32df861df151df,0xcafcd1df461df44f,0x2bf202bf0283fdaf,0x23b22d8f00161df2,0x261df1e03b23b23b,0xf251df09cf0361df,0x40dff4fa6f0dafca,0xdf02020202940df7,0xed0df5cfa61df761,0x2627272621ea66fa,0xbbf2d32df3b381df,0xf3b581df2081df3b,0xea181df3bdd2352d,0x2681df1e2dea66f1,0x2a8f2781df2ea0df,0x81df2b22b22b22b2,0x6a0af170df981df8,0x71df666802df666a,0xc666e32df666aaa8,0x71df666452df6666,0x19f63ea231df1eaf,0xaf6665ead81dfaaa,0xdf2f81df6640f6f,0xdf666211191df2fa,0xdf666321df666991,0x491dfa21df666c91,0x391df6a19fa63f11,0x1df6791df6771df6,0xeae71df6a91df6c7,0xdf5eae81dfaa14f1,0x1df0b0df891df091,0x61dfb2fad291df35,0x270dfd91df691df1,0x381df2a13fa1e0df,0x1df2f21df2902df2,0xdf2aaa6272726267,0x5d2552df9a1df4a1,0x1df3eab71dfa71df,0x3ea13f6eae81dfd8,0xf26a1df0bf1e2acc,0x5f27a1df22b0dfbc,0xdf2b22b22b22b226,0xdab0f370dfb6f8a1,0xf2a02df3581df2a1,0x63737363571df368,0x17f2f32df34a1df2,0x3aa1d03fea971df3,0x1df2abf22b1df322,0x2b321cf333b1df4b,0x69d335b1df1e32b3,0x69002a6441df6a66,0x911392926301df1e,0xdf666042df3e6766,0x3f666652df666371,0xeb1df2e61c1df6c,0xe6010fb1df05b0df,0x281df26f110c1df5,0xdfa262dfaab381df,0x1df241df141df041,0xb6afab681dfaab34,0x1dfab091dff81dfa,0xa1df0bfab601df50,0x2b1dfabf7f23fab6,0xf53ff0fe5fabfdab,0x79d1dfdc1df6cb1d,0xdf46f7811dff52df,0xf7af3aff41df6e41,0xd1df9af5c1dfa51d,0x71df00f07f752df3,0xec1dfeb1df271df1,0x7d1dfd3f31fc11df,0xaf3aff0fe5fad1df,0x4d1dfac1df9c1df7,0x1df361df261dff8f,0xdf8d8d1df1d1dfbc,0x5d1dfcc1df36f421,0x1dffc1dfecff50df,0xf481df28f470df6d,0x1dfa362dfa8b581d,0xbf31dfe31dff9fc3,0x531df8b8b781dfa8,0x8b291df191df8b8b,0xb7a1df8b801df73f,0x3b1df4b1df8bc0f8,0x2ff2f75f8b7ddc8b,0xe1df3e1df6db1df0,0x1df7911df062df7e,0x1dfc41df6b41dfa4,0xf442df6e1df9af6c,0x51dfe51df8cfe90d,0xb1df961dfdafcaff,0x641dfd11df4e1dff,0xf7e1dfac1df9c1df,0x1dfae1dfc9f78f12,0xcaff2f75ffe1dfde,0xdf8e1df0e1dfdaf,0xf1e1df2e1df5bf1d,0x86f48f34fc7fbe1d,0x6929255f69fce1df,0xdf1e6a6711df6a66,0xf666911392926a01,0x1df3e6121df6b12d,0x62110e1df2c2f2bc,0xdf666952df66672e,0x2df3e6d02df66e21,0x21af11c02df666e0,0x6511df6a6a666929,0x9264af1e6a6611df,0xf6e12df666911392,0xa9f2cc1df3e6021d,0xc1f111e1df2e1df2,0x21df666842df3e62,0xdf2e6212df667669,0xa0f11112df1e6312,0x1df76777faf62002,0xb23b23b2a777a72a,0x2e67761c1df63b23,0x4e1df0c8f0ec1df,0x6722f67767770a7f,0x7a12df77360df677,0xfd12df1e75d0df77,0x60df560df1e7c12d,0x62f022dff12df774,0x31dfbb881df0f0df,0xfbb691df491dfbb8,0xa1df3a1dfbb3cf21,0x1dfabb87f67fabb4,0xbb5b1dfbb54fbb8a,0xff12df0c1dfbbf3f,0xf9af7c1df741df2a,0xdf9c0df342df122d,0x1df151df051dfac0,0xf951df47f222dffc,0xf761dff1f622df86,0xf6fcf7322df6b02d,0xf422dfc02df7221d,0xf722df112df37f64,0xe70dfe1f05f58feb,0xdf822dfe7f09f11f,0x1fe1f05fa22df922,0x891df2200209f1,0xfa1df23b23b2256f,0xe03b23b2a2d7f0a0,0x2fad1df7d1dfd3f1,0xfa51df0d51df09cd,0x2059f07e1dfd51d,0x2f02027060706002,0x642df222df9c53fd,0x242df142df8bf57f,0x280df180dfb52df0,0x991df68c002b44f0,0x1df78c2b8c2b6777,0xa7a777a71b1df70b,0x1df677768c2b8c2b,0xa4f08d1df1d1df84,0x1df2e7fd1df7025f,0xdf66049f08e1df06,0x67212df62e766d02,0xf942df422df66677,0x777742df79bfd70d,0xaf00ad130027772f,0x9b1df33113323215,0x4d1df1e0a3ac0a0,0xdfde1dfae1df0d1f,0x61df0a6f020f1fe1,0x706001010101a6f9,0xdfdbf11622df7060,0xc0b52df0e22dff22,0x20f02f1e8fdf0dfb,0xb6777c91df63002b,0x7ab1df7311332b32,0xf941df67776a777a,0x10be1df082f05d1d,0xdf670f2e74f1df70,0x66312df667767e02,0xdf7d4f11722df2e7,0xdf666ef0df2e7032,0x33d91df13d5f3981,0x13377f3b6f1411df,0x1a30d1a1bb1df331,0x6d1df1f11df022df,0xce1dfb9fa2f642df,0xf1df6f1dfa61df11,0x52df17f1df8f1df5,0xdfd61dfe61dfcd1b,0xf1942df1f61df071,0xdf71617162e1821d,0x3f1a22df922df822,0x16fe7fd0f16fd0f3,0x33fe70df1]) n30_cfg n30_l7 n30_len7 rfl (by decide +kernel)
def n30_d8 : List (List Nat) := n30_d8_0
theorem n30_l8 : LevelN true n30_T 8 n30_d8 := n30_l8_0
def n30_x8 := toC16 n30_d8
set_option maxHeartbeats 0 in
theorem n30_len8 : 34 = n30_d8.length := by decide +kernel
def n30_d9_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l9_0 : LevelN true n30_T 9 n30_d9_0 := levelStep_fast (nl := 34) (nx := n30_x8) (decHints n30_P 42 [0xc6daf3f80faccadc,0xa0da71fabcaa1fae,0xf07f1db1f88ff6f,0x7d61f42f00ffddd9,0x2f81f91f5d32f10f,0x4dace4f98fedcd5]) n30_cfg n30_l8 n30_len8 rfl (by decide +kernel)
def n30_d9 : List (List Nat) := n30_d9_0
theorem n30_l9 : LevelN true n30_T 9 n30_d9 := n30_l9_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 10 := lowSearch n30_B n30_l9 (by decide +kernel)

def n37_T : Nat := 0x3bbb28a878f828a8
def n37_R : List Nat := [0,1,2,3,4,5]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15),(4,4,20),(5,16,48)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xff00ff00ff00ff00,10,[4,0,5,2,1],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n37_B n30_B n30_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,5,7,11,13,19,20,21,22,23,27,28,29,30,35,37,39,43,45,48,49,51,52,53,55,56,57,59,60,61],[0,1,2,4,6,8,9,10,12,14,15,16,17,18,24,25,26,31,32,33,34,36,38,40,41,42,44,46,47,50,54,58,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,0x20,0x80,0x800,0x2000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x800000000,0x2000000000,0x8000000000,0x80000000000,0x200000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n37_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x400000000000,0x800000000000,0x4000000000000,0x40000000000000,0x400000000000000,0x4000000000000000,0x8000000000000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0]]
def n37_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l10_0 : LevelN true n37_T 10 n37_d10_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 2 [0x32fe0]) n37_cfg (LevelN_nil true n37_T 9) rfl rfl (by decide +kernel)
def n37_d10 : List (List Nat) := n37_d10_0
theorem n37_l10 : LevelN true n37_T 10 n37_d10 := n37_l10_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 11 := lowSearch n37_B n37_l10 (by decide +kernel)

def raw : Nat := 4304078572931786920
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n37_T) (V := 13) (p0 := 20) (p1 := 54) (p2 := 55) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n37_B n37_L h hlt

end PEqualNP.Outside.V_meta_128873__k13

theorem PEqualNP.Outside.V_meta_128873__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4304078572931786920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4304078572931786920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128873__k13.upper, PEqualNP.Outside.V_meta_128873__k13.lower⟩
