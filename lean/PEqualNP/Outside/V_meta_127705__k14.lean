import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127705__k14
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
def w0 : Nat := 0xaaaa
def w1 : Nat := 0xaa00aa
def w2 : Nat := 0xaaaaaa
def w3 : Nat := 0x22222222
def w4 : Nat := 0x2222aaaa
def w5 : Nat := 0x22aa22aa
def w6 : Nat := 0x88888888
def w7 : Nat := 0x8888aaaa
def w8 : Nat := 0x88aa88aa
def w9 : Nat := 0xaa00aa00
def w10 : Nat := 0xaa00aaaa
def w11 : Nat := 0xaa22aa22
def w12 : Nat := 0xaa88aa88
def w13 : Nat := 0xaaaa0000
def w14 : Nat := 0xaaaa00aa
def w15 : Nat := 0xaaaa2222
def w16 : Nat := 0xaaaa8888
def w17 : Nat := 0xaaaaaa00
def w18 : Nat := 0xaaaaaaaa
def w19 : Nat := 0xbb00bb00
def w20 : Nat := 0xbbbb0000
def w21 : Nat := 0xcccccccc
def w22 : Nat := 0xcccceeee
def w23 : Nat := 0xccccffcc
def w24 : Nat := 0xcceeccee
def w25 : Nat := 0xccffcccc
def w26 : Nat := 0xeecceecc
def w27 : Nat := 0xeeeecccc
def w28 : Nat := 0xeeeeeeee
def w29 : Nat := 0xf0f0f0f0
def w30 : Nat := 0xfcfcfcfc
def w31 : Nat := 0xff00ff00
def w32 : Nat := 0xffaaffaa
def w33 : Nat := 0xffcccccc
def w34 : Nat := 0xffccffcc
def w35 : Nat := 0xffff0000
def w36 : Nat := 0xffffaaaa
def w37 : Nat := 0xffffcccc
def w38 : Nat := 0xffffff00
def w39 : Nat := 0x888800008888
def w40 : Nat := 0xa0a00000a0a0
def w41 : Nat := 0xaa000000aa00
def w42 : Nat := 0xaaaa0000aaaa
def w43 : Nat := 0xaaaacccceeee
def w44 : Nat := 0xaffa0000affa
def w45 : Nat := 0xc0c00000c0c0
def w46 : Nat := 0xcc000000cc00
def w47 : Nat := 0xcccc0000cccc
def w48 : Nat := 0xccccaaaaeeee
def w49 : Nat := 0xcffc0000cffc
def w50 : Nat := 0xeeee0000eeee
def w51 : Nat := 0xf0000000f000
def w52 : Nat := 0xf0f00000f0f0
def w53 : Nat := 0xf5f00000f5f0
def w54 : Nat := 0xfafa0000fafa
def w55 : Nat := 0xfcfc0000fcfc
def w56 : Nat := 0xff00000055aa
def w57 : Nat := 0xff000000ff00
def w58 : Nat := 0xff008888ff88
def w59 : Nat := 0xff00aa005500
def w60 : Nat := 0xff00aaaaffaa
def w61 : Nat := 0xff00ccccffcc
def w62 : Nat := 0xffaa0000ffaa
def w63 : Nat := 0xffcc0000ffcc
def w64 : Nat := 0xfff00000fff0
def w65 : Nat := 0xffff00004444
def w66 : Nat := 0xffff0000cccc
def w67 : Nat := 0x7070000070700
def w68 : Nat := 0x22002200220022
def w69 : Nat := 0xaa00aa00aa00aa
def w70 : Nat := 0xaa00aacceeccee
def w71 : Nat := 0xaaaaaa00aaaaaa
def w72 : Nat := 0xaaccee00aaccee
def w73 : Nat := 0xcc00cc00cc00cc
def w74 : Nat := 0xcc00ccaaeeaaee
def w75 : Nat := 0xccaaee00ccaaee
def w76 : Nat := 0xee00ee00ee00ee
def w77 : Nat := 0xeeeeee00eeeeee
def w78 : Nat := 0xf000f000f000f0
def w79 : Nat := 0xf088f800f088f8
def w80 : Nat := 0xfc00fc00fc00fc
def w81 : Nat := 0xff0000005500aa
def w82 : Nat := 0xff000000ff0000
def w83 : Nat := 0xff000088ff8888
def w84 : Nat := 0xff0000aa550000
def w85 : Nat := 0xff0000aaffaaaa
def w86 : Nat := 0xff0000ccffcccc
def w87 : Nat := 0xff00ff00440044
def w88 : Nat := 0xff00ff00cc00cc
def w89 : Nat := 0xffffff00aaaaaa
def w90 : Nat := 0xffffff00cccccc
def w91 : Nat := 0x302030203020302
def w92 : Nat := 0x330033003300330
def w93 : Nat := 0x550055005500550
def w94 : Nat := 0x703050007030500
def w95 : Nat := 0x705030007050300
def w96 : Nat := 0x707070007070700
def w97 : Nat := 0x770077007700770
def w98 : Nat := 0x888088808880888
def w99 : Nat := 0xa0a0a0a0a0a0a0a
def w100 : Nat := 0xaa00aa00aa00aa0
def w101 : Nat := 0xaaa0aaa0aaa0aaa
def w102 : Nat := 0xc0c0c0c0c0c0c0c
def w103 : Nat := 0xcc00cc00cc00cc0
def w104 : Nat := 0xccc0ccc0ccc0ccc
def w105 : Nat := 0xe0c0e0c0e0c0e0c
def w106 : Nat := 0xe0e0e0e0e0e0e0e
def w107 : Nat := 0xeee0eee0eee0eee
def w108 : Nat := 0xf000f000f000f00
def w109 : Nat := 0xf008f880f008f88
def w110 : Nat := 0xf0a0f0a0f0a0f0a
def w111 : Nat := 0xf0c0f0c0f0c0f0c
def w112 : Nat := 0xf0f00000f0f0000
def w113 : Nat := 0xf0f0f0f0c0c0c0c
def w114 : Nat := 0xff00ff00ff00ff0
def w115 : Nat := 0x2222222222222222
def w116 : Nat := 0x2222aaaa2222aaaa
def w117 : Nat := 0x22aa22aa22aa22aa
def w118 : Nat := 0x22f222f222f222f2
def w119 : Nat := 0x2332233223322332
def w120 : Nat := 0x2a2a2a2a2a2a2a2a
def w121 : Nat := 0x2f222f222f222f22
def w122 : Nat := 0x3030303030303030
def w123 : Nat := 0x30ba30ba30ba30ba
def w124 : Nat := 0x30f030f030f030f0
def w125 : Nat := 0x32fa32fa32fa32fa
def w126 : Nat := 0x3300330033003300
def w127 : Nat := 0x33003300bbaabbaa
def w128 : Nat := 0x3300bbaa3300bbaa
def w129 : Nat := 0x3322332233223322
def w130 : Nat := 0x3333000033330000
def w131 : Nat := 0x33330000bbbbaaaa
def w132 : Nat := 0x3333222233332222
def w133 : Nat := 0x3333330033333300
def w134 : Nat := 0x3333333322222222
def w135 : Nat := 0x3333333333003300
def w136 : Nat := 0x3333333333330000
def w137 : Nat := 0x33bb00aa33bb00aa
def w138 : Nat := 0x3770377037703770
def w139 : Nat := 0x3b0a3b0a3b0a3b0a
def w140 : Nat := 0x3f003f003f003f00
def w141 : Nat := 0x3f2a3f2a3f2a3f2a
def w142 : Nat := 0x4444444444444444
def w143 : Nat := 0x4444ff444444ff44
def w144 : Nat := 0x44cc44cc44cc44cc
def w145 : Nat := 0x44f444f444f444f4
def w146 : Nat := 0x44ff444444ff4444
def w147 : Nat := 0x4554455445544554
def w148 : Nat := 0x4c4c4c4c4c4c4c4c
def w149 : Nat := 0x4f444f444f444f44
def w150 : Nat := 0x5050505050505050
def w151 : Nat := 0x50dc50dc50dc50dc
def w152 : Nat := 0x50f050f050f050f0
def w153 : Nat := 0x5454545454545454
def w154 : Nat := 0x54fc54fc54fc54fc
def w155 : Nat := 0x5500550055005500
def w156 : Nat := 0x5500770055007700
def w157 : Nat := 0x5544ffcc5544ffcc
def w158 : Nat := 0x5550555055505550
def w159 : Nat := 0x5555000055550000
def w160 : Nat := 0x5555555544444444
def w161 : Nat := 0x5555ffff4444cccc
def w162 : Nat := 0x5577000055770000
def w163 : Nat := 0x55ff44cc55ff44cc
def w164 : Nat := 0x55ff55ff44cc44cc
def w165 : Nat := 0x5700570057005700
def w166 : Nat := 0x5770577057705770
def w167 : Nat := 0x5d0c5d0c5d0c5d0c
def w168 : Nat := 0x5f005f005f005f00
def w169 : Nat := 0x5f4c5f4c5f4c5f4c
def w170 : Nat := 0x6666666666666666
def w171 : Nat := 0x7000700070007000
def w172 : Nat := 0x7070707070707070
def w173 : Nat := 0x7350735073507350
def w174 : Nat := 0x7530753075307530
def w175 : Nat := 0x7700550077005500
def w176 : Nat := 0x7700770077007700
def w177 : Nat := 0x7733550077335500
def w178 : Nat := 0x7755000077550000
def w179 : Nat := 0x7755330077553300
def w180 : Nat := 0x7770777077707770
def w181 : Nat := 0x7777770077777700
def w182 : Nat := 0x8080808080808080
def w183 : Nat := 0x80f080f080f080f0
def w184 : Nat := 0x8800880088008800
def w185 : Nat := 0x8888888888888888
def w186 : Nat := 0x888888888888aaaa
def w187 : Nat := 0x8888888888aa88aa
def w188 : Nat := 0x88888888aa88aa88
def w189 : Nat := 0x88888888aaaa8888
def w190 : Nat := 0x888888aa888888aa
def w191 : Nat := 0x8888aa888888aa88
def w192 : Nat := 0x8888aaaa8888aaaa
def w193 : Nat := 0x8888ff888888ff88
def w194 : Nat := 0x88aa888888aa8888
def w195 : Nat := 0x88aa88aa88aa88aa
def w196 : Nat := 0x88cc88cc88cc88cc
def w197 : Nat := 0x88f888f888f888f8
def w198 : Nat := 0x88ff888888ff8888
def w199 : Nat := 0x8a8a8a8a8a8a8a8a
def w200 : Nat := 0x8aa88aa88aa88aa8
def w201 : Nat := 0x8c8c8c8c8c8c8c8c
def w202 : Nat := 0x8cc88cc88cc88cc8
def w203 : Nat := 0x8f008f008f008f00
def w204 : Nat := 0x8f888f888f888f88
def w205 : Nat := 0x8ff88ff88ff88ff8
def w206 : Nat := 0x9990999099909990
def w207 : Nat := 0xa000a000a000a000
def w208 : Nat := 0xa00aa00aa00aa00a
def w209 : Nat := 0xa0a0a0a0a0a0a0a0
def w210 : Nat := 0xa0aaa0aaa0aaa0aa
def w211 : Nat := 0xa0f0a0f0a0f0a0f0
def w212 : Nat := 0xa222a222a222a222
def w213 : Nat := 0xa22aa22aa22aa22a
def w214 : Nat := 0xa2a2a2a2a2a2a2a2
def w215 : Nat := 0xa888a888a888a888
def w216 : Nat := 0xa8a8a8a8a8a8a8a8
def w217 : Nat := 0xa8fca8fca8fca8fc
def w218 : Nat := 0xaa00aa00aa00aa00
def w219 : Nat := 0xaa00aa00eecceecc
def w220 : Nat := 0xaa00aaaaaa00aaaa
def w221 : Nat := 0xaa00eeccaa00eecc
def w222 : Nat := 0xaa0aaa0aaa0aaa0a
def w223 : Nat := 0xaa22aa22aa22aa22
def w224 : Nat := 0xaa888888aa888888
def w225 : Nat := 0xaa88aa88aa88aa88
def w226 : Nat := 0xaa88ffccaa88ffcc
def w227 : Nat := 0xaaa0aaa0aaa0aaa0
def w228 : Nat := 0xaaaa0000aaaa0000
def w229 : Nat := 0xaaaa0000eeeecccc
def w230 : Nat := 0xaaaa00aaaaaa00aa
def w231 : Nat := 0xaaaa0a0aaaaa0a0a
def w232 : Nat := 0xaaaa2222aaaa2222
def w233 : Nat := 0xaaaa8888aaaa8888
def w234 : Nat := 0xaaaaa0a0aaaaa0a0
def w235 : Nat := 0xaaaaaa00aaaaaa00
def w236 : Nat := 0xaaaaaaaa0000aaaa
def w237 : Nat := 0xaaaaaaaa00aa00aa
def w238 : Nat := 0xaaaaaaaa22222222
def w239 : Nat := 0xaaaaaaaa88888888
def w240 : Nat := 0xaaaaaaaaaa00aa00
def w241 : Nat := 0xaaaaaaaaaaaa0000
def w242 : Nat := 0xaaaaaaaaaaaaaaaa
def w243 : Nat := 0xaaaaffff8888cccc
def w244 : Nat := 0xaaee00ccaaee00cc
def w245 : Nat := 0xaafaaafaaafaaafa
def w246 : Nat := 0xaaff88ccaaff88cc
def w247 : Nat := 0xaaffaaff88cc88cc
def w248 : Nat := 0xae0cae0cae0cae0c
def w249 : Nat := 0xaeaeaeaeaeaeaeae
def w250 : Nat := 0xaeeaaeeaaeeaaeea
def w251 : Nat := 0xaf00af00af00af00
def w252 : Nat := 0xaf8caf8caf8caf8c
def w253 : Nat := 0xafaaafaaafaaafaa
def w254 : Nat := 0xaffaaffaaffaaffa
def w255 : Nat := 0xb0b0b0b0b0b0b0b0
def w256 : Nat := 0xb3a0b3a0b3a0b3a0
def w257 : Nat := 0xba30ba30ba30ba30
def w258 : Nat := 0xbabababababababa
def w259 : Nat := 0xbb00bb00bb00bb00
def w260 : Nat := 0xbb33aa00bb33aa00
def w261 : Nat := 0xbbaa3300bbaa3300
def w262 : Nat := 0xbbb0bbb0bbb0bbb0
def w263 : Nat := 0xbbbbbb00bbbbbb00
def w264 : Nat := 0xc000c000c000c000
def w265 : Nat := 0xc00cc00cc00cc00c
def w266 : Nat := 0xc0c0c0c0c0c0c0c0
def w267 : Nat := 0xc0ccc0ccc0ccc0cc
def w268 : Nat := 0xc0f0c0f0c0f0c0f0
def w269 : Nat := 0xc444c444c444c444
def w270 : Nat := 0xc44cc44cc44cc44c
def w271 : Nat := 0xc4c4c4c4c4c4c4c4
def w272 : Nat := 0xc888c888c888c888
def w273 : Nat := 0xc8c8c8c8c8c8c8c8
def w274 : Nat := 0xc8fac8fac8fac8fa
def w275 : Nat := 0xcc00cc00cc00cc00
def w276 : Nat := 0xcc00cc00eeaaeeaa
def w277 : Nat := 0xcc00eeaacc00eeaa
def w278 : Nat := 0xcc0ccc0ccc0ccc0c
def w279 : Nat := 0xcc44cc44cc44cc44
def w280 : Nat := 0xcc88cc88cc88cc88
def w281 : Nat := 0xcc88ffaacc88ffaa
def w282 : Nat := 0xccc0ccc0ccc0ccc0
def w283 : Nat := 0xcccc0000cccc0000
def w284 : Nat := 0xcccc0000eeeeaaaa
def w285 : Nat := 0xcccc00cccccc00cc
def w286 : Nat := 0xcccc0c0ccccc0c0c
def w287 : Nat := 0xcccc4444cccc4444
def w288 : Nat := 0xcccc8888cccc8888
def w289 : Nat := 0xccccc0c0ccccc0c0
def w290 : Nat := 0xcccccc00cccccc00
def w291 : Nat := 0xcccccccc44444444
def w292 : Nat := 0xcccccccc66666666
def w293 : Nat := 0xcccccccccccccccc
def w294 : Nat := 0xcccccccceeeeeeee
def w295 : Nat := 0xccccccccfcfcfcfc
def w296 : Nat := 0xccccccccffccffcc
def w297 : Nat := 0xccccccccffffcccc
def w298 : Nat := 0xcccceeeecccceeee
def w299 : Nat := 0xccccffccccccffcc
def w300 : Nat := 0xccccffff8888aaaa
def w301 : Nat := 0xccee00aaccee00aa
def w302 : Nat := 0xcceecceecceeccee
def w303 : Nat := 0xccff88aaccff88aa
def w304 : Nat := 0xccffccccccffcccc
def w305 : Nat := 0xccffccff88aa88aa
def w306 : Nat := 0xcececececececece
def w307 : Nat := 0xceecceecceecceec
def w308 : Nat := 0xcf00cf00cf00cf00
def w309 : Nat := 0xcf8acf8acf8acf8a
def w310 : Nat := 0xcfcccfcccfcccfcc
def w311 : Nat := 0xcffccffccffccffc
def w312 : Nat := 0xd0d0d0d0d0d0d0d0
def w313 : Nat := 0xd5c0d5c0d5c0d5c0
def w314 : Nat := 0xdc50dc50dc50dc50
def w315 : Nat := 0xdcdcdcdcdcdcdcdc
def w316 : Nat := 0xdd00dd00dd00dd00
def w317 : Nat := 0xddccddccddccddcc
def w318 : Nat := 0xddd0ddd0ddd0ddd0
def w319 : Nat := 0xddddccccddddcccc
def w320 : Nat := 0xe0e0e0e0e0e0e0e0
def w321 : Nat := 0xecececececececec
def w322 : Nat := 0xee00ee00ee00ee00
def w323 : Nat := 0xee00eeeeee00eeee
def w324 : Nat := 0xeeaacc00eeaacc00
def w325 : Nat := 0xeeccaa00eeccaa00
def w326 : Nat := 0xeecceecceecceecc
def w327 : Nat := 0xeeeceeeceeeceeec
def w328 : Nat := 0xeeee00eeeeee00ee
def w329 : Nat := 0xeeeecccceeeecccc
def w330 : Nat := 0xeeeeee00eeeeee00
def w331 : Nat := 0xeeeeeeeeeeeeeeee
def w332 : Nat := 0xf000f000f000f000
def w333 : Nat := 0xf000f888f000f888
def w334 : Nat := 0xf030f030f030f030
def w335 : Nat := 0xf050f050f050f050
def w336 : Nat := 0xf080f080f080f080
def w337 : Nat := 0xf0a0f0a0f0a0f0a0
def w338 : Nat := 0xf0c0f0c0f0c0f0c0
def w339 : Nat := 0xf0f000f0f0f000f0
def w340 : Nat := 0xf0f03030f0f03030
def w341 : Nat := 0xf0f05050f0f05050
def w342 : Nat := 0xf0f07070f0f07070
def w343 : Nat := 0xf0f0a0a0f0f0a0a0
def w344 : Nat := 0xf0f0c0c0f0f0c0c0
def w345 : Nat := 0xf0f0f000f0f0f000
def w346 : Nat := 0xf0f0f0f0f0f0f0f0
def w347 : Nat := 0xf0f0f0f0f8f8f8f8
def w348 : Nat := 0xf0fac0eaf0fac0ea
def w349 : Nat := 0xf0faf0faf0faf0fa
def w350 : Nat := 0xf0fca0ecf0fca0ec
def w351 : Nat := 0xf0fcf0fcf0fcf0fc
def w352 : Nat := 0xf222f222f222f222
def w353 : Nat := 0xf300f300f300f300
def w354 : Nat := 0xf3a2f3a2f3a2f3a2
def w355 : Nat := 0xf3f0f3f0f3f0f3f0
def w356 : Nat := 0xf444f444f444f444
def w357 : Nat := 0xf500f500f500f500
def w358 : Nat := 0xf5c4f5c4f5c4f5c4
def w359 : Nat := 0xf5f0f5f0f5f0f5f0
def w360 : Nat := 0xf666f666f666f666
def w361 : Nat := 0xf770f770f770f770
def w362 : Nat := 0xf800f800f800f800
def w363 : Nat := 0xf888f888f888f888
def w364 : Nat := 0xf8f888f8f8f888f8
def w365 : Nat := 0xf8f8f888f8f8f888
def w366 : Nat := 0xf8f8f8f8f8f8f8f8
def w367 : Nat := 0xf8f8fff8f8f8fff8
def w368 : Nat := 0xf8fff8f8f8fff8f8
def w369 : Nat := 0xfa00fa00fa00fa00
def w370 : Nat := 0xfa32fa32fa32fa32
def w371 : Nat := 0xfaaafaaafaaafaaa
def w372 : Nat := 0xfac8fac8fac8fac8
def w373 : Nat := 0xfaf0eac0faf0eac0
def w374 : Nat := 0xfaf0faf0faf0faf0
def w375 : Nat := 0xfaf8fffcfaf8fffc
def w376 : Nat := 0xfafafafafafafafa
def w377 : Nat := 0xfafff8fcfafff8fc
def w378 : Nat := 0xfc00fc00fc00fc00
def w379 : Nat := 0xfc54fc54fc54fc54
def w380 : Nat := 0xfca8fca8fca8fca8
def w381 : Nat := 0xfcccfcccfcccfccc
def w382 : Nat := 0xfcf0eca0fcf0eca0
def w383 : Nat := 0xfcf0fcf0fcf0fcf0
def w384 : Nat := 0xfcf8fffafcf8fffa
def w385 : Nat := 0xfcfcfcfcfcfcfcfc
def w386 : Nat := 0xfcfff8fafcfff8fa
def w387 : Nat := 0xfdfcfdfcfdfcfdfc
def w388 : Nat := 0xff0000005500aa00
def w389 : Nat := 0xff00000055aa0000
def w390 : Nat := 0xff000000ff000000
def w391 : Nat := 0xff000000ff888888
def w392 : Nat := 0xff000000ffaaaaaa
def w393 : Nat := 0xff000000ffcccccc
def w394 : Nat := 0xff000f00ff000f00
def w395 : Nat := 0xff003300ff003300
def w396 : Nat := 0xff005500ff005500
def w397 : Nat := 0xff007700ff007700
def w398 : Nat := 0xff00aa00ff00aa00
def w399 : Nat := 0xff00cc00ff00cc00
def w400 : Nat := 0xff00f000ff00f000
def w401 : Nat := 0xff00ff0044004400
def w402 : Nat := 0xff00ff0055005500
def w403 : Nat := 0xff00ff005500ffaa
def w404 : Nat := 0xff00ff0055aa55aa
def w405 : Nat := 0xff00ff0077007700
def w406 : Nat := 0xff00ff00cc00cc00
def w407 : Nat := 0xff00ff00ff00ff00
def w408 : Nat := 0xff00ff00ff88ff88
def w409 : Nat := 0xff00ff00ffaa5500
def w410 : Nat := 0xff00ff00ffaaffaa
def w411 : Nat := 0xff00ffaa5500ffaa
def w412 : Nat := 0xff00ffffaa00aaaa
def w413 : Nat := 0xff00ffffcc00cccc
def w414 : Nat := 0xff0ace0aff0ace0a
def w415 : Nat := 0xff0aff0aff0aff0a
def w416 : Nat := 0xff0cae0cff0cae0c
def w417 : Nat := 0xff0cff0cff0cff0c
def w418 : Nat := 0xff22ff22ff22ff22
def w419 : Nat := 0xff30ff30ff30ff30
def w420 : Nat := 0xff444444ff444444
def w421 : Nat := 0xff44ff44ff44ff44
def w422 : Nat := 0xff50ff50ff50ff50
def w423 : Nat := 0xff55cc44ff55cc44
def w424 : Nat := 0xff55ff55cc44cc44
def w425 : Nat := 0xff888888ff888888
def w426 : Nat := 0xff888888fff8f8f8
def w427 : Nat := 0xff888f88ff888f88
def w428 : Nat := 0xff88f888ff88f888
def w429 : Nat := 0xff88ff88ff88ff88
def w430 : Nat := 0xff88ffaaff88ffaa
def w431 : Nat := 0xffa0eca0ffa0eca0
def w432 : Nat := 0xffa0ffa0ffa0ffa0
def w433 : Nat := 0xffa8ffa8ffa8ffa8
def w434 : Nat := 0xffaacc88ffaacc88
def w435 : Nat := 0xffaaff88ffaaff88
def w436 : Nat := 0xffaaffaacc88cc88
def w437 : Nat := 0xffaaffaaffaaffaa
def w438 : Nat := 0xffc0eac0ffc0eac0
def w439 : Nat := 0xffc0ffc0ffc0ffc0
def w440 : Nat := 0xffcc5544ffcc5544
def w441 : Nat := 0xffccaa88ffccaa88
def w442 : Nat := 0xffccccccffcccccc
def w443 : Nat := 0xffccffcc55445544
def w444 : Nat := 0xffccffccaa88aa88
def w445 : Nat := 0xffccffccffccffcc
def w446 : Nat := 0xfff00ee0fff00ee0
def w447 : Nat := 0xfff06660fff06660
def w448 : Nat := 0xfff07770fff07770
def w449 : Nat := 0xfff0f0f0f5f0faf0
def w450 : Nat := 0xfff0f0f0f5faf0f0
def w451 : Nat := 0xfff0f0f0fff0f0f0
def w452 : Nat := 0xfff0fff0fff0fff0
def w453 : Nat := 0xfff8f8f8fff8f8f8
def w454 : Nat := 0xfffafcf8fffafcf8
def w455 : Nat := 0xfffcfaf8fffcfaf8
def w456 : Nat := 0xfffcfcfcfffcfcfc
def w457 : Nat := 0xffff000044440000
def w458 : Nat := 0xffff000055550000
def w459 : Nat := 0xffff00005555aaaa
def w460 : Nat := 0xffff000055ff00aa
def w461 : Nat := 0xffff000077770000
def w462 : Nat := 0xffff0000cccc0000
def w463 : Nat := 0xffff0000ff55aa00
def w464 : Nat := 0xffff0000ffff0000
def w465 : Nat := 0xffff0000ffff8888
def w466 : Nat := 0xffff0000ffffaaaa
def w467 : Nat := 0xffff00aa55ff00aa
def w468 : Nat := 0xffff00aaffff00aa
def w469 : Nat := 0xffff00ccffff00cc
def w470 : Nat := 0xffff00f0ffff00f0
def w471 : Nat := 0xffff00ffaaaa00aa
def w472 : Nat := 0xffff00ffcccc00cc
def w473 : Nat := 0xffff0888ffff0888
def w474 : Nat := 0xffff0a0affff0a0a
def w475 : Nat := 0xffff0aa0ffff0aa0
def w476 : Nat := 0xffff0aaaffff0aaa
def w477 : Nat := 0xffff0c0cffff0c0c
def w478 : Nat := 0xffff0cc0ffff0cc0
def w479 : Nat := 0xffff0cccffff0ccc
def w480 : Nat := 0xffff0e0effff0e0e
def w481 : Nat := 0xffff0eeeffff0eee
def w482 : Nat := 0xffff0f00ffff0f00
def w483 : Nat := 0xffff2222ffff2222
def w484 : Nat := 0xffff22aaffff22aa
def w485 : Nat := 0xffff2a2affff2a2a
def w486 : Nat := 0xffff3030ffff3030
def w487 : Nat := 0xffff3300ffff3300
def w488 : Nat := 0xffff4444ffff4444
def w489 : Nat := 0xffff44ccffff44cc
def w490 : Nat := 0xffff4c4cffff4c4c
def w491 : Nat := 0xffff5050ffff5050
def w492 : Nat := 0xffff5454ffff5454
def w493 : Nat := 0xffff5500ffff5500
def w494 : Nat := 0xffff5555cccc4444
def w495 : Nat := 0xffff6666ffff6666
def w496 : Nat := 0xffff8888ffff8888
def w497 : Nat := 0xffff88aaffff88aa
def w498 : Nat := 0xffffa0a0ffffa0a0
def w499 : Nat := 0xffffaa00ffffaa00
def w500 : Nat := 0xffffaa88ffffaa88
def w501 : Nat := 0xffffaaaacccc8888
def w502 : Nat := 0xffffaaaaffffaaaa
def w503 : Nat := 0xffffc0c0ffffc0c0
def w504 : Nat := 0xffffcc00ffffcc00
def w505 : Nat := 0xffffcccc55554444
def w506 : Nat := 0xffffccccaaaa8888
def w507 : Nat := 0xffffccccffffcccc
def w508 : Nat := 0xffffddccffffddcc
def w509 : Nat := 0xfffff000fffff000
def w510 : Nat := 0xfffff0f0fffff0f0
def w511 : Nat := 0xffffff0033333300
def w512 : Nat := 0xffffff0055555500
def w513 : Nat := 0xffffff0077777700
def w514 : Nat := 0xffffff00aaaaaa00
def w515 : Nat := 0xffffff00cccccc00
def w516 : Nat := 0xffffff00ff55ffaa
def w517 : Nat := 0xffffff00ffff55aa
def w518 : Nat := 0xffffff00ffffff00
def w519 : Nat := 0xffffffff00000000
def w520 : Nat := 0xffffffff0000aaaa
def w521 : Nat := 0xffffffff0000cccc
def w522 : Nat := 0xffffffff0000ff00
def w523 : Nat := 0xffffffff00aa00aa
def w524 : Nat := 0xffffffff00aaaaaa
def w525 : Nat := 0xffffffff00cc00cc
def w526 : Nat := 0xffffffff00ff0000
def w527 : Nat := 0xffffffff22222222
def w528 : Nat := 0xffffffff33003300
def w529 : Nat := 0xffffffff33330000
def w530 : Nat := 0xffffffff33333300
def w531 : Nat := 0xffffffff44444444
def w532 : Nat := 0xffffffff55005500
def w533 : Nat := 0xffffffff55550000
def w534 : Nat := 0xffffffff88888888
def w535 : Nat := 0xffffffff8888aaaa
def w536 : Nat := 0xffffffff88aa88aa
def w537 : Nat := 0xffffffffaa00aa00
def w538 : Nat := 0xffffffffaa00aaaa
def w539 : Nat := 0xffffffffaa88aa88
def w540 : Nat := 0xffffffffaaaa0000
def w541 : Nat := 0xffffffffaaaa00aa
def w542 : Nat := 0xffffffffaaaa8888
def w543 : Nat := 0xffffffffaaaaaa00
def w544 : Nat := 0xffffffffaaaaaaaa
def w545 : Nat := 0xffffffffcc00cc00
def w546 : Nat := 0xffffffffcccc0000
def w547 : Nat := 0xffffffffcccccccc
def w548 : Nat := 0xfffffffff0f0f0f0
def w549 : Nat := 0xfffffffffcfcfcfc
def w550 : Nat := 0xffffffffff000000
def w551 : Nat := 0xffffffffff00ff00
def w552 : Nat := 0xffffffffff44ff44
def w553 : Nat := 0xffffffffffff0000
def w554 : Nat := 0xffffffffffff4444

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
def s0_d_2 : List (List Nat) := [[w242,w293]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 6944656592455360608
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1446803456761533460
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2893606913523066920
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 5642533481369980494
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 16493559407081481444
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1494654932957926590
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(14757395258967641292,3,[0,2,3],true),(23925738098196565,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,7,10,12],[0,6,8,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 8 [0x5e0212100fe0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4521120062743920318
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(23925738098196565,3,[1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7,9,10,11,12,13],[0,6,8,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,5]]
def s9_d_3 : List (List Nat) := [[w242,w266,w385,w407],[w249,w293,w346,w407],[w258,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 3 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w102,w242,w293,w346,w407],[w122,w242,w293,w346,w407],[w242,w266,w293,w346,w407],[w242,w293,w346,w385,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 14 [0x10221001040103]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 14 [0xe00e11e03254be0,0x11]) s9_cfg (s9_l_4) s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 3674430413339505406
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,12,13],[0,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0x0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 18163294447063858192
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,10,11,12,13,14,15],[0,1,2,3,5,6,7,8,9])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 17293523497376477182
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15],[0,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 2 - 1) 14 2 (Nat.pow 2 2) (mkRep 2 14) (Nat.pow 2 28 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xae0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 230250044286174002
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,5,8,9],[0,2,3,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 230510405203718142
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(71777214294589695,4,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,5,[0,1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
  · exact s15_s_3
  · exact s15_s_4
  · exact s15_s_5
  · exact s15_s_6
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[]),(6,[]),(1,[(2,2,1)]),(4,[]),(1,[(2,1,2)]),(1,[(1,1,2)]),(1,[(0,1,2)]),(5,[]),(0,[(0,1,2)]),(0,[(2,2,1)]),(0,[(2,1,2)]),(1,[(2,2,1),(1,0,4)]),(1,[(2,1,2),(1,0,4)]),(1,[(0,1,2),(1,1,2)]),(0,[(1,1,2)]),(4,[(1,0,2)]),(0,[(0,1,2),(1,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15,17,20,21,24,25],[0,12,16,18,19,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 20 20 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,1,10,6,4,13,7,12,5,20,16,21,22,9,8,0],[19,15,18,14,11,17,3,23]]
def s15_d_5 : List (List Nat) := [[w242,w293,w332,w452,w464],[w245,w293,w346,w407,w464],[w253,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 16 [0xb3e6b101ea5b5baa,0x113e8b7b7]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 3 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w78,w242,w293,w346,w407,w464],[w108,w242,w293,w346,w407,w464],[w242,w293,w332,w346,w407,w464],[w242,w293,w346,w407,w452,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 3) (nx := s15_x_5) (decHints s15_P 83 [0x10e01e61e50b500,0x1130e01e65566244,0x44330e11e81e71b7,0x2b2b30e11e877882,0x244330e05e2b5e9b,0xe3b1eab3b3b33930,0x1442001e19305]) s15_cfg (s15_l_5) s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 4 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 4) (nx := s15_x_6) (decHints s15_P 18 [0xcb1bde4b9ebb3e4b,0x244224420b9]) s15_cfg (s15_l_6) s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 1 = s15_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 4195730024608447034
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 3506105808836898984
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,12,13],[0,1,2,4,6,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,3]]
def s17_d_3 : List (List Nat) := [[w69,w293,w346,w407],[w122,w242,w293,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 4 [0x3210]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 255020220199601034
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(1085102592571150095,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,1]]
def s18_d_3 : List (List Nat) := [[w69,w293,w346,w407],[w242,w293,w385,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 4 [0x3210]) s18_cfg (s18_l_3) s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9991388229806885544
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,9,11,15],[0,1,2,4,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x7e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 229836035208546984
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(6148820867675914240,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
  · exact s20_s_6
  · exact s20_s_7
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(7,[]),(1,[]),(0,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,0,1)]),(4,[]),(0,[(2,2,0)]),(0,[(2,1,0)]),(2,[]),(5,[]),(1,[(2,2,1)]),(2,[(2,2,1)]),(1,[(1,1,2)]),(2,[(1,1,2)]),(3,[(2,2,1)]),(4,[(2,2,1)]),(3,[(1,1,2)]),(4,[(1,1,2)]),(4,[(2,0,3)]),(1,[(2,0,3)]),(2,[(2,0,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,9,11,15,20,21,24,25],[0,1,2,4,6,8,10,12,13,14,16,17,18,19,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 23 23 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,7,1,4,10,16,17,12,13,14,15,18,19,3,11],[21,20,22,9,8,5,6,23,27,24,26,25]]
def s20_d_6 : List (List Nat) := [[w42,w293,w346,w407,w464],[w122,w242,w293,w407,w464],[w126,w242,w293,w346,w464],[w242,w293,w346,w445,w464],[w242,w293,w385,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 64 [0x7b6b6b5b00fe0ce3,0xe09e8b5e103e15e3,0x9e9b5e403e476769,0x47e0deab98989e0,0xbb1e20ba0ba1e21e,0x2b1b5e57e011e0de,0x2b1b]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 5 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 5) (nx := s20_x_6) (decHints s20_P 32 [0xeb15db503bcbde3b,0x2214b3300c42fb20,0x2334b4b3314]) s20_cfg (s20_l_6) s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 1 = s20_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 3655289822860948154
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,7,9,12,13],[0,2,6,8,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12374391744387263418
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,7,8,9,11,13,15],[0,2,6,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x7e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 230435346355235770
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,7,8,9,11,13,15,17,20,21,24,25],[0,2,6,10,12,14,16,18,19,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1cfe0]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 1 = s23_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 16782920098433788136
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 17935859195495119080
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,6,7,11,12,13,14,15],[0,1,2,4,8,9,10])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x3e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 1 = s25_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 10272304543006887566
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w242,w293,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 1120850460082573198
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,7,8,9,10,11],[0,4,5,6,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,12,5,6,4,7,8,2,9,10,3,11,14,15,13]]
def s27_d_3 : List (List Nat) := [[w185,w331,w346,w407],[w199,w293,w346,w407],[w201,w242,w346,w407],[w214,w293,w346,w407],[w242,w271,w346,w407],[w242,w293,w346,w415],[w242,w293,w346,w417],[w242,w293,w346,w418],[w242,w293,w346,w419],[w242,w293,w346,w421],[w242,w293,w346,w422],[w242,w306,w346,w407],[w242,w315,w346,w407],[w249,w293,w346,w407],[w258,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 15 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w99,w242,w293,w346,w407],[w102,w242,w293,w346,w407],[w115,w242,w293,w346,w407],[w122,w242,w293,w346,w407],[w142,w242,w293,w346,w407],[w150,w242,w293,w346,w407],[w185,w242,w293,w346,w407],[w209,w242,w293,w346,w407],[w242,w266,w293,w346,w407],[w242,w293,w331,w346,w407],[w242,w293,w346,w376,w407],[w242,w293,w346,w385,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 22 [0x983b070652b0432,0x1101b0b4b0a]) s27_cfg (s27_l_3) s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 12 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 16 [0x8293e0411b730ba6,0x7e05]) s27_cfg (s27_l_4) s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 10297637677463801576
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s28_B s26_B s26_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
  · exact s28_s_4
  · exact s28_s_5
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(0,[]),(1,[]),(2,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,6,7,9,10,11,15],[0,1,2,4,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 6 6 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,1,3,0,4,5]]
def s28_d_6 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 24 [0x1334202023302110,0x35351414]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 1 = s28_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1150687262887383032
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s8_B s8_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xae0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 1150826832144666344
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (3689292520605548544,3,[2,3],false) := mkSlice (w := 16) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_18 : SliceProp true s30_R s30_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s30_B s26_B s26_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,7,[0,1,2,3],false),(1229782938247303441,4,[2,3,4],false),(4919131752989213764,3,[2,3],false),(2459565876494606882,3,[2,3],false),(93823560602965,4,[1,2,3],false),(187647121205930,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(56294136361779,4,[0,2,3],false),(3689292520605548544,3,[2,3],false),(225176545447116,4,[0,2,3],false),(14757170082422194176,4,[0,2,3],false),(16557098929935,4,[0,1,3],false),(264913582878960,4,[0,1,3],false),(1095216660735,4,[0,1,2],false),(280375465148160,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
  · exact s30_s_5
  · exact s30_s_6
  · exact s30_s_7
  · exact s30_s_8
  · exact s30_s_9
  · exact s30_s_10
  · exact s30_s_11
  · exact s30_s_12
  · exact s30_s_13
  · exact s30_s_14
  · exact s30_s_15
  · exact s30_s_16
  · exact s30_s_17
  · exact s30_s_18
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(10,[]),(17,[]),(15,[]),(14,[]),(8,[]),(16,[]),(11,[]),(3,[]),(18,[]),(2,[]),(1,[]),(0,[]),(4,[]),(2,[(0,0,1)]),(9,[]),(0,[(0,1,2)]),(12,[]),(1,[(0,1,2)]),(3,[(0,0,1)]),(13,[]),(0,[(1,1,2)]),(0,[(2,2,1)]),(0,[(2,1,2)]),(0,[(0,1,2),(1,1,2)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(1,[(2,2,1)]),(3,[(2,0,1)]),(3,[(2,1,0)]),(1,[(0,1,2),(1,1,2)]),(0,[(2,1,0)]),(1,[(2,1,0)]),(3,[(1,0,1)]),(2,[(1,1,2)]),(2,[(2,1,0)]),(2,[(1,0,2)]),(2,[(1,0,1),(0,0,1)]),(0,[(2,2,0)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,0,1),(0,0,1)]),(3,[(0,0,2)]),(0,[(0,0,1)]),(3,[(2,2,0)]),(3,[(2,2,1)]),(0,[(0,0,2)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(2,[(1,0,1)]),(3,[(2,1,0),(1,3,4)]),(3,[(2,0,1),(1,3,4)]),(3,[(1,0,2)]),(3,[(1,1,2)]),(1,[(2,2,0)]),(2,[(2,2,0)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(2,[(2,1,0),(1,3,4)]),(2,[(2,0,1),(1,3,4)]),(3,[(2,1,2)]),(10,[(1,0,1)]),(10,[(2,0,1)]),(6,[]),(2,[(2,0,2)]),(10,[(2,0,2)]),(2,[(2,2,1)]),(3,[(0,1,2)]),(2,[(0,1,2)]),(2,[(0,0,2)]),(10,[(1,0,2)]),(1,[(1,0,2)]),(14,[(2,0,1)]),(14,[(1,0,1)]),(0,[(1,0,2)]),(14,[(2,0,2)]),(14,[(1,0,2)]),(0,[(2,2,1),(1,0,4)]),(0,[(2,1,2),(1,0,4)]),(2,[(2,1,2)]),(1,[(2,2,1),(1,0,4)]),(1,[(2,1,2),(1,0,4)]),(2,[(2,1,2),(1,3,4)]),(2,[(2,0,2),(1,3,4)]),(3,[(2,0,2)]),(7,[]),(2,[(2,2,1),(1,0,4)]),(3,[(2,2,0),(1,1,4)]),(3,[(2,2,1),(1,0,4)]),(2,[(2,2,0),(1,1,4)]),(1,[(2,2,1),(2,0,4)]),(0,[(2,2,1),(2,0,4)]),(1,[(2,1,2),(2,0,4)]),(0,[(2,1,2),(2,0,4)]),(2,[(2,2,1),(2,0,4)]),(3,[(2,2,0),(2,1,4)]),(3,[(2,2,1),(2,0,4)]),(2,[(2,2,0),(2,1,4)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,6,7,9,10,11,15,19,20,21,22,23,24,25,26,27],[0,1,2,4,8,12,13,14,16,17,18,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 101 101 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,5,4,6,8,7,10,11,9,12,13,14,16],[18,19,24,15,22,23,30,21,25,27,37,26,20,28,29,41],[31,101,33,32,102,34,35,36,104,103,47,38,106,107,108,109],[51,50,43,48,42,116,46,111,115,49,112,117,125,237,40,120],[121,122,130,129,132,62,61,45,44,39,54,105,118,123,124,131],[156,60,58,57,110,113,114,119,153,127,128,126,155,59,56,170],[171,142,143,141,151,138,165,157,158,235,52,53,173,63,169,163],[162,172,133,145,148,136,134,167,160,159,154,64,73,191,188,55],[81,80,67,149,150,140,144,139,164,147,146,168,166,152,217,68],[65,183,185,74,226,184,174,176,175,192,193,227,194,187,196,209],[218,69,71,70,72,137,135,161,17,201,202,219,228,186,205,206],[225,78,75,222,77,181,177,182,178,224,223,190,233,238,236,197],[198,250,212,247,76,79,248,211,189,221,230,231,179,244,245,249],[246,210,215,292,84,83,200,213,214,207,229,208,220,204,199,203],[180,195,240,216,241,312,264,261,296,297,298,252,321,255,251,262],[271,305,306,232,234,242,243,239,66,284,285,330,269,270,311,329],[327,328,309,310,283,308,268,307,322,279,318]]
def s30_d_2 : List (List Nat) := [[w185,w332,w446],[w185,w332,w447]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 2 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w44,w101,w114,w293],[w49,w104,w114,w242],[w101,w114,w202,w464],[w101,w114,w293,w488],[w104,w114,w200,w464],[w104,w114,w242,w483],[w107,w114,w185,w464],[w185,w332,w452,w481],[w185,w332,w452,w495],[w185,w346,w407,w447],[w205,w331,w332,w464],[w242,w293,w332,w446]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 2) (nx := s30_x_2) (decHints s30_P 4 [0x6c9c9c6c]) s30_cfg (s30_l_2) s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 12 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w42,w185,w332,w452,w507],[w42,w197,w346,w407,w507],[w42,w204,w346,w407,w507],[w42,w346,w363,w407,w507],[w44,w114,w242,w293,w332],[w47,w185,w332,w452,w502],[w47,w197,w346,w407,w502],[w47,w204,w346,w407,w502],[w47,w346,w363,w407,w502],[w49,w114,w242,w293,w332],[w50,w185,w332,w452,w464],[w50,w197,w346,w407,w464],[w50,w204,w346,w407,w464],[w78,w185,w346,w407,w495],[w97,w242,w293,w332,w464],[w98,w114,w242,w293,w464],[w101,w114,w142,w293,w464],[w101,w114,w185,w293,w464],[w101,w114,w208,w293,w464],[w101,w114,w242,w293,w476],[w101,w114,w254,w293,w464],[w101,w180,w293,w332,w464],[w101,w293,w332,w452,w488],[w104,w114,w115,w242,w464],[w104,w114,w185,w242,w464],[w104,w114,w242,w265,w464],[w104,w114,w242,w293,w479],[w104,w114,w242,w311,w464],[w104,w180,w242,w332,w464],[w104,w242,w332,w452,w483],[w107,w114,w242,w293,w464],[w107,w185,w332,w452,w464],[w108,w185,w346,w407,w495],[w114,w119,w242,w332,w464],[w114,w147,w293,w332,w464],[w114,w185,w331,w332,w464],[w114,w200,w293,w332,w464],[w114,w202,w242,w332,w464],[w114,w212,w242,w293,w464],[w114,w213,w293,w332,w464],[w114,w242,w269,w293,w464],[w114,w242,w270,w332,w464],[w114,w242,w293,w332,w475],[w114,w242,w293,w332,w478],[w114,w242,w293,w332,w483],[w114,w242,w293,w332,w488],[w114,w242,w293,w352,w464],[w114,w242,w293,w356,w464],[w114,w242,w307,w332,w464],[w114,w250,w293,w332,w464],[w115,w242,w332,w452,w479],[w138,w242,w293,w332,w464],[w142,w293,w332,w452,w476],[w166,w242,w293,w332,w464],[w170,w185,w332,w452,w464],[w172,w331,w332,w429,w464],[w176,w331,w332,w366,w464],[w180,w185,w331,w332,w464],[w180,w242,w332,w381,w464],[w180,w293,w332,w371,w464],[w185,w206,w346,w407,w464],[w185,w242,w332,w452,w479],[w185,w293,w332,w452,w476],[w185,w332,w346,w407,w481],[w185,w332,w346,w407,w495],[w185,w346,w360,w407,w464],[w185,w346,w407,w452,w495],[w205,w242,w293,w332,w464],[w242,w293,w332,w361,w464],[w242,w293,w332,w448,w464],[w242,w293,w332,w452,w473],[w242,w293,w332,w452,w481],[w242,w293,w333,w452,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 12) (nx := s30_x_3) (decHints s30_P 37 [0xc6cec2dc669c66c6,0x3d2d21d9c01f21dd,0xddc1dec01f2dcd2d,0xdcd7191f4d4d3d14,0xfd3]) s30_cfg (s30_l_3) s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxHeartbeats 0 in
theorem s30_n_4 : 73 = s30_d_4.length := by decide +kernel
def s30_d_5 : List (List Nat) := [[w39,w242,w293,w332,w452,w464],[w42,w78,w185,w346,w407,w507],[w42,w108,w185,w346,w407,w507],[w42,w142,w293,w332,w452,w464],[w42,w145,w293,w346,w407,w464],[w42,w149,w293,w346,w407,w464],[w42,w185,w293,w332,w452,w464],[w42,w185,w332,w346,w407,w507],[w42,w185,w346,w407,w452,w507],[w42,w197,w293,w346,w407,w464],[w42,w204,w293,w346,w407,w464],[w42,w242,w293,w332,w452,w507],[w42,w293,w346,w356,w407,w464],[w42,w293,w346,w363,w407,w464],[w47,w78,w185,w346,w407,w502],[w47,w108,w185,w346,w407,w502],[w47,w115,w242,w332,w452,w464],[w47,w118,w242,w346,w407,w464],[w47,w121,w242,w346,w407,w464],[w47,w185,w242,w332,w452,w464],[w47,w185,w332,w346,w407,w502],[w47,w185,w346,w407,w452,w502],[w47,w197,w242,w346,w407,w464],[w47,w204,w242,w346,w407,w464],[w47,w242,w293,w332,w452,w502],[w47,w242,w346,w352,w407,w464],[w47,w242,w346,w363,w407,w464],[w50,w78,w185,w346,w407,w464],[w50,w108,w185,w346,w407,w464],[w50,w185,w332,w346,w407,w464],[w50,w185,w346,w407,w452,w464],[w50,w242,w293,w332,w452,w464],[w78,w170,w185,w346,w407,w464],[w78,w176,w185,w331,w346,w464],[w79,w242,w293,w346,w407,w464],[w92,w114,w242,w293,w332,w464],[w93,w114,w242,w293,w332,w464],[w98,w242,w293,w332,w452,w464],[w100,w114,w242,w293,w332,w464],[w101,w114,w242,w293,w464],[w101,w142,w293,w332,w452,w464],[w101,w185,w293,w332,w452,w464],[w101,w185,w346,w381,w407,w464],[w101,w242,w293,w332,w452,w476],[w101,w293,w332,w346,w407,w488],[w103,w114,w242,w293,w332,w464],[w104,w114,w242,w293,w464],[w104,w115,w242,w332,w452,w464],[w104,w185,w242,w332,w452,w464],[w104,w185,w346,w371,w407,w464],[w104,w242,w293,w332,w452,w479],[w104,w242,w332,w346,w407,w483],[w107,w185,w332,w346,w407,w464],[w107,w242,w293,w332,w452,w464],[w108,w170,w185,w346,w407,w464],[w108,w172,w185,w331,w407,w464],[w109,w242,w293,w346,w407,w464],[w114,w115,w242,w293,w332,w464],[w114,w142,w242,w293,w332,w464],[w114,w185,w242,w293,w332,w464],[w114,w208,w242,w293,w332,w464],[w114,w242,w254,w293,w332,w464],[w114,w242,w265,w293,w332,w464],[w114,w242,w293,w311,w332,w464],[w114,w242,w293,w331,w332,w464],[w115,w242,w332,w346,w407,w479],[w142,w293,w332,w346,w407,w476],[w170,w185,w332,w346,w407,w464],[w170,w185,w346,w407,w452,w464],[w171,w185,w331,w346,w407,w464],[w172,w176,w242,w293,w332,w464],[w172,w185,w331,w332,w407,w464],[w172,w242,w293,w332,w429,w464],[w172,w331,w346,w407,w429,w464],[w176,w185,w331,w332,w346,w464],[w176,w242,w293,w332,w366,w464],[w176,w331,w346,w366,w407,w464],[w180,w185,w242,w293,w332,w464],[w180,w185,w331,w346,w407,w464],[w180,w242,w293,w332,w464],[w183,w185,w331,w346,w407,w464],[w183,w242,w293,w366,w407,w464],[w185,w197,w331,w346,w407,w464],[w185,w203,w331,w346,w407,w464],[w185,w204,w331,w346,w407,w464],[w185,w242,w332,w346,w407,w479],[w185,w242,w332,w381,w452,w464],[w185,w242,w332,w452,w464,w507],[w185,w293,w332,w346,w407,w476],[w185,w293,w332,w371,w452,w464],[w185,w293,w332,w452,w464,w502],[w185,w331,w332,w346,w429,w464],[w185,w331,w332,w366,w407,w464],[w185,w331,w332,w452,w464],[w185,w331,w336,w346,w407,w464],[w185,w331,w346,w362,w407,w464],[w185,w331,w346,w363,w407,w464],[w185,w346,w371,w381,w407,w464],[w185,w346,w407,w495],[w197,w242,w346,w407,w464,w507],[w197,w293,w346,w407,w464,w502],[w197,w331,w346,w407,w464],[w203,w242,w293,w346,w429,w464],[w204,w242,w346,w407,w464,w507],[w204,w293,w346,w407,w464,w502],[w204,w331,w346,w407,w464],[w212,w242,w293,w332,w452,w464],[w212,w293,w346,w371,w407,w464],[w215,w242,w293,w332,w452,w464],[w215,w293,w346,w371,w407,w464],[w232,w242,w293,w332,w452,w464],[w233,w242,w293,w332,w452,w464],[w242,w269,w293,w332,w452,w464],[w242,w269,w346,w381,w407,w464],[w242,w272,w293,w332,w452,w464],[w242,w272,w346,w381,w407,w464],[w242,w287,w293,w332,w452,w464],[w242,w288,w293,w332,w452,w464],[w242,w293,w332,w346,w407,w473],[w242,w293,w332,w346,w407,w481],[w242,w293,w332,w352,w452,w464],[w242,w293,w332,w356,w452,w464],[w242,w293,w332,w363,w452,w464],[w242,w293,w332,w366,w429,w464],[w242,w293,w332,w452,w464,w483],[w242,w293,w332,w452,w464,w488],[w242,w293,w332,w452,w464,w496],[w242,w293,w332,w452,w476],[w242,w293,w332,w452,w479],[w242,w293,w332,w452,w483],[w242,w293,w332,w452,w488],[w242,w293,w333,w346,w407,w464],[w242,w293,w336,w366,w407,w464],[w242,w293,w346,w348,w407,w464],[w242,w293,w346,w350,w407,w464],[w242,w293,w346,w362,w429,w464],[w242,w293,w346,w363,w407,w464],[w242,w293,w346,w364,w407,w464],[w242,w293,w346,w365,w407,w464],[w242,w293,w346,w373,w407,w464],[w242,w293,w346,w382,w407,w464],[w242,w293,w346,w407,w414,w464],[w242,w293,w346,w407,w416,w464],[w242,w293,w346,w407,w427,w464],[w242,w293,w346,w407,w428,w464],[w242,w293,w346,w407,w431,w464],[w242,w293,w346,w407,w438,w464],[w242,w293,w346,w407,w448,w464],[w242,w346,w363,w407,w464,w507],[w293,w346,w363,w407,w464,w502]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 73) (nx := s30_x_4) (decHints s30_P 383 [0xec0b09c42f7213f,0x810b60dc6c6bb226,0x9c99f186c668b06c,0xb02ddc46c7beca9f,0x604d1d67b22603d0,0xf141d661c01d410b,0x4d41dbb3d64f2d54,0xb0cd4108b0a1f0fd,0x3f0e0b1fcd18bcd8,0x4fad252f33f774f2,0xad2277272fcc62f8,0xc1f50f0e240f282f,0xf21fd1f2200f11f,0xe511f60f43fbb20,0xaca4f94f21f140f2,0x1f0e2c4fad772b4f,0x31f10f02ff1f0e2e,0x3f7b231f70f92f22,0xf5e1f20e110f80f5,0x90f263f90fd4f170,0x83f2e4f0e073f41f,0xf00f2f4f293f31f2,0x10f11fa3fad2dd05,0x62b3fa2f50fc1f72,0xfb6fa6f02f7201f6,0xf41f2a3f91f662f1,0x12fb2f015fd1f92,0xb41011412fc3fc6f,0x51f70051f4c006b6,0x2f700c2ffb051ffb,0xfd2f10d2f7c2f4cc,0x80fe3f60fd3fdd33,0xc67be3f53f01fb4c,0x1d67bd3f43f057b6,0x2ffb0c2ffb051f7b,0xbfb90f7bd2ffb7b1,0x1010efba3fcd7bf,0xfb1fc3fb2f9e0101,0x54f2d54f9c9e173,0xd64fec4c4cfd54f0,0xfbfba1f64f0064f3,0x25f782fbbf3f7c4f,0x3fe4f63fd4f52f7b,0x50df2d1f43f7dd79,0xe550df292f53f0e6,0xb0e5d83f70f0ebb0,0xf000e6df4f21f0e7,0xdc40042f14f04f13,0x4d]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5 : 150 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w39,w78,w242,w293,w346,w407,w464],[w39,w108,w242,w293,w346,w407,w464],[w39,w242,w293,w332,w346,w407,w464],[w39,w242,w293,w346,w407,w452,w464],[w42,w78,w142,w293,w346,w407,w464],[w42,w78,w185,w293,w346,w407,w464],[w42,w78,w242,w293,w346,w407,w507],[w42,w108,w142,w293,w346,w407,w464],[w42,w108,w185,w293,w346,w407,w464],[w42,w108,w242,w293,w346,w407,w507],[w42,w142,w293,w332,w346,w407,w464],[w42,w142,w293,w346,w407,w452,w464],[w42,w185,w293,w332,w346,w407,w464],[w42,w185,w293,w346,w407,w452,w464],[w42,w185,w346,w407,w507],[w42,w242,w293,w332,w346,w407,w507],[w42,w242,w293,w332,w452,w464],[w42,w242,w293,w346,w407,w452,w507],[w47,w78,w115,w242,w346,w407,w464],[w47,w78,w185,w242,w346,w407,w464],[w47,w78,w242,w293,w346,w407,w502],[w47,w108,w115,w242,w346,w407,w464],[w47,w108,w185,w242,w346,w407,w464],[w47,w108,w242,w293,w346,w407,w502],[w47,w115,w242,w332,w346,w407,w464],[w47,w115,w242,w346,w407,w452,w464],[w47,w185,w242,w332,w346,w407,w464],[w47,w185,w242,w346,w407,w452,w464],[w47,w185,w346,w407,w502],[w47,w242,w293,w332,w346,w407,w502],[w47,w242,w293,w332,w452,w464],[w47,w242,w293,w346,w407,w452,w502],[w50,w78,w242,w293,w346,w407,w464],[w50,w108,w242,w293,w346,w407,w464],[w50,w185,w346,w407,w464],[w50,w242,w293,w332,w346,w407,w464],[w50,w242,w293,w346,w407,w452,w464],[w52,w69,w293,w346,w407,w502],[w52,w73,w242,w346,w407,w507],[w52,w242,w293,w346,w398,w407],[w52,w242,w293,w346,w399,w407],[w57,w99,w293,w346,w407,w502],[w57,w102,w242,w346,w407,w507],[w57,w242,w293,w343,w346,w407],[w57,w242,w293,w344,w346,w407],[w64,w185,w242,w293,w346,w407],[w69,w242,w293,w344,w346,w407,w464],[w69,w242,w293,w346,w399,w464],[w73,w242,w293,w343,w346,w407,w464],[w73,w242,w293,w346,w398,w464],[w78,w176,w185,w242,w293,w346,w464],[w78,w176,w242,w293,w346,w464],[w78,w185,w242,w346,w407,w464,w507],[w78,w185,w293,w346,w407,w464,w502],[w78,w185,w331,w346,w407,w464],[w78,w232,w242,w293,w346,w407,w464],[w78,w233,w242,w293,w346,w407,w464],[w78,w242,w287,w293,w346,w407,w464],[w78,w242,w288,w293,w346,w407,w464],[w78,w242,w293,w346,w407,w464,w483],[w78,w242,w293,w346,w407,w464,w488],[w78,w242,w293,w346,w407,w464,w496],[w78,w242,w293,w346,w407,w483],[w78,w242,w293,w346,w407,w488],[w98,w242,w293,w332,w346,w407,w464],[w99,w242,w293,w344,w407,w464],[w99,w242,w293,w346,w399,w407,w464],[w101,w142,w293,w332,w346,w407,w464],[w101,w185,w293,w332,w346,w407,w464],[w101,w242,w293,w332,w346,w407,w476],[w101,w242,w293,w332,w452,w464],[w101,w242,w293,w346,w381,w407,w464],[w102,w242,w293,w343,w407,w464],[w102,w242,w293,w346,w398,w407,w464],[w104,w115,w242,w332,w346,w407,w464],[w104,w185,w242,w332,w346,w407,w464],[w104,w242,w293,w332,w346,w407,w479],[w104,w242,w293,w332,w452,w464],[w104,w242,w293,w346,w371,w407,w464],[w107,w242,w293,w332,w346,w407,w464],[w108,w172,w185,w242,w293,w407,w464],[w108,w172,w242,w293,w407,w464],[w108,w185,w242,w346,w407,w464,w507],[w108,w185,w293,w346,w407,w464,w502],[w108,w185,w331,w346,w407,w464],[w108,w232,w242,w293,w346,w407,w464],[w108,w233,w242,w293,w346,w407,w464],[w108,w242,w287,w293,w346,w407,w464],[w108,w242,w288,w293,w346,w407,w464],[w108,w242,w293,w346,w407,w464,w483],[w108,w242,w293,w346,w407,w464,w488],[w108,w242,w293,w346,w407,w464,w496],[w108,w242,w293,w346,w407,w483],[w108,w242,w293,w346,w407,w488],[w114,w242,w293,w332,w464],[w115,w242,w293,w332,w452,w464],[w117,w150,w293,w346,w407,w464],[w118,w242,w293,w346,w407,w464],[w120,w155,w293,w346,w407,w464],[w121,w242,w293,w346,w407,w464],[w122,w144,w242,w346,w407,w464],[w122,w242,w280,w346,w407,w464],[w123,w242,w293,w346,w407,w464],[w125,w242,w293,w346,w407,w464],[w126,w148,w242,w346,w407,w464],[w126,w242,w273,w346,w407,w464],[w139,w242,w293,w346,w407,w464],[w141,w242,w293,w346,w407,w464],[w142,w242,w293,w332,w452,w464],[w145,w242,w293,w346,w407,w464],[w149,w242,w293,w346,w407,w464],[w150,w225,w293,w346,w407,w464],[w151,w242,w293,w346,w407,w464],[w154,w242,w293,w346,w407,w464],[w155,w216,w293,w346,w407,w464],[w167,w242,w293,w346,w407,w464],[w169,w242,w293,w346,w407,w464],[w170,w185,w346,w407,w464],[w171,w185,w242,w293,w346,w407,w464],[w172,w176,w242,w293,w346,w407,w464],[w172,w185,w242,w293,w332,w407,w464],[w172,w185,w331,w346,w407,w464],[w172,w242,w293,w346,w407,w429,w464],[w173,w242,w293,w346,w407,w464],[w174,w242,w293,w346,w407,w464],[w176,w185,w242,w293,w332,w346,w464],[w176,w185,w331,w346,w407,w464],[w176,w242,w293,w346,w366,w407,w464],[w180,w185,w242,w293,w346,w407,w464],[w180,w242,w293,w346,w407,w464],[w183,w185,w242,w293,w346,w407,w464],[w185,w197,w242,w293,w346,w407,w464],[w185,w203,w242,w293,w346,w407,w464],[w185,w204,w242,w293,w346,w407,w464],[w185,w242,w293,w332,w346,w407,w464],[w185,w242,w293,w332,w346,w429,w464],[w185,w242,w293,w332,w366,w407,w464],[w185,w242,w293,w332,w452,w464],[w185,w242,w293,w336,w346,w407,w464],[w185,w242,w293,w339,w346,w407,w464],[w185,w242,w293,w345,w346,w407,w464],[w185,w242,w293,w346,w362,w407,w464],[w185,w242,w293,w346,w363,w407,w464],[w185,w242,w293,w346,w394,w407,w464],[w185,w242,w293,w346,w400,w407,w464],[w185,w242,w332,w346,w381,w407,w464],[w185,w242,w332,w346,w407,w464,w507],[w185,w242,w346,w407,w452,w464,w507],[w185,w293,w332,w346,w371,w407,w464],[w185,w293,w332,w346,w407,w464,w502]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 150) (nx := s30_x_5) (decHints s30_P 1781 [0x60c2f0273630b6f0,0x12736208bf02736,0xb8f77027366c4105,0x1fdb2205001f146c,0xc0501ab08b9c0b09,0xec60cdeb220501d9,0x1f08bec05019b08b,0x4dc0e68b0dc4120a,0x50b60b1f08b5b21,0x50668b00c22d413d,0xb2e0604fe0142d4d,0x5e1ec9c4d3d12e00,0x22fd8105013d4b20,0xb1e61e235fbbbb6c,0x7b7b0e622dc2d7b7,0xdcb8b060e2622fd2,0x2201011f18fd1e64,0x1db01cdd0b021fab,0xf9b22010c1fdd050,0xd0501eb01cad6031,0xc000f412002f01ca,0xf01c4b21400f0e61,0x40f4150f010b60e1,0x40f60f10661c0cb2,0x2e00b2e0604fe014,0x205e1addd60f50f1,0x6c10f41050150f5b,0xbbb1e63e2c8f7b7b,0xe60e210f00f40fb,0xc1c060e2622bbbb,0x308b01410f1e660f,0x501208b0f1f0501,0x41f70f0dfed6f80f,0x208b05ed6f80ff1f,0x41f8b77090f4170f,0x1e200e164118b90f,0xf68512e411668400,0xe0b6644000e22e45,0xe20e42e14421e80,0x80e53e12211661e5,0xe10b40e1660e20e,0xe30b0b1184001e30,0xe32e55f0b85111,0xe1551e30b0b55440,0x773e50e30e410e40,0x2e30e80e51e130e1,0x11e6b1e3b117e577,0x522431309bf0150e,0xe2f010e21e123e15,0x50e23e5221124140,0x1e026bb3f700521e,0xb9c0b410b9f661e2,0x4c0abdd0b410e6fa,0x110e04c4cf6f65f,0xab73f4110e4c4b4c,0xfb4c4cf1fabb3f4c,0x500110db0101104c,0x4114010550ab0505,0x4181134114054114,0x50e05d0e15d04114,0xbdb4110e5d5b5d05,0xd001105da0f5d5dd,0xe6d4b6d006d0e56,0x6db0f6d6dabab811,0x33a2f207f277620f,0xbf010e31e133e155,0xf83f20c3f142120a,0x72f2330d8f15b282,0xa2f22b4f0e2162f0,0x1e74f7b7bc9fbbbb,0x2f62f1e217f2b4f2,0xe274f74f27b7b28,0xd9f574f74fa4f74f,0x3114b072f254b010,0xbbf0531e50e33e53,0x3f25f2015f534140,0x94f233027f54b29,0xb7ba2f92f0e2584f,0x21e23fbbbb22e9f7,0x93f84f1e2f9f292f,0xf0e223f23f2bbbb2,0xaf123f23fe4f23,0x1af15b094f215b11,0x33b51f600f3fd1f2,0xc64102af771e31e0,0xb09bad641037f9be,0x110e0fbfb47f75ff,0x9b12f41144b0efb0,0x4c0efb80f9b51ffb,0x5500110eb010110,0x1441140105509b05,0x1441811241140541,0x50e0a0f0e1a0f041,0xbeb41145b0ea0f05,0xb0f001105d0ea0fe,0x84b0eb0f00b0f0e5,0x4f6d0eb0f9b9b811,0xd4ff4fc6fa6f53fc,0xfd3f0e21e643fa3f,0xe2a4f1e2e3fd2fb2,0xf0ebb3bbb8e2e4f6,0xf57fbb21e2c2bbe8,0xbb7bbbbb22bbbbf8,0x2f00fbb2c2c93fbb,0x4223e066bd00e2cd,0xe2c223edb001104,0x11fdb060dfdb4114,0xb04400331e0777d0,0x20eeb0efc00111e3,0xc1febe50dfeb4112,0x5f1e06688222e08d,0xf9e0661e8770e08,0x61f67f67f41141ec,0xdbd0411220e0dae0,0x778800330e071f0b,0xe0773e866030f1e0,0x77f41140e0221125,0x330e5c6e081f77f,0xe7b07d7d041140e,0x7b21e3c27b87f23b,0xe7b227b7b09f95f,0xfdc7b3c3c82f7bbb,0xab033001100e3ce3,0xdfab41140e3c220e,0x220011001fabf50,0x9b411220e9b0ebc0,0x72e097f1d9bd50df,0x41ed0f9e04466447,0x9e045f45f022f411,0xf08d8d041122551,0xe044774400660e0e,0x32f41140e0225515,0x44e9d15e055f55f0,0x3af1ce071f9d0411,0x2f73f33f05fbe011,0x42f41050120f5e41,0x652f33b26b26b6b2,0x63f52f13f006b0,0x5f4c4c42f3e0fbfb,0xe0b5f00fb002e4a,0x724af74451f63f44,0xc1103b313fb5f3b7,0xdf0d4114011005e8,0x500110260df8c160,0x5c41140330011005,0xb07460dff0f360df,0x4c00d5f52fc5f003,0x4a7ffbfb42f1e04c,0xf441e04c00b7f04e,0x6b662c7f644b3fd5,0x9f511076b2c5fb7f,0x3304e3b00110d7f1,0x6b6b5af6b3b41140,0x9f3a7f3c7f06b6b0,0x24af203b065f54f9,0xf075f64fa9f2a5f,0x3b0504b4b2736202,0x3b00e5f213fe7f00,0x3b00f5fc5fe7f300,0x2a2ff7f27b7bbbbb,0x6f25af3bd7f2e3b,0x8f7bbb16fbb7b26c,0x26f2d24f3b3b62f0,0xd3f40f34f3b3b84f,0xaf318f2020f00e3b,0x121363028f005016,0x50113620cbf015,0x50136f238f2020f,0xb2029f0050148f2,0x120b2039f0151212,0x4b72f58f20e30501,0xb3d010b6049f26f0,0xcb4d106634f81144,0x4f58f20e3181434f,0x50b6068f08f04b9,0x24f41144b50f]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w185,w293,w346,w407,w452,w464,w502],[w185,w331,w332,w346,w407,w464],[w185,w331,w346,w366,w407,w464],[w185,w331,w346,w407,w429,w464],[w185,w331,w346,w407,w452,w464],[w195,w293,w346,w376,w407,w464],[w196,w242,w346,w385,w407,w464],[w197,w242,w293,w346,w407,w464],[w199,w293,w346,w407,w437,w464],[w201,w242,w346,w407,w445,w464],[w204,w242,w293,w346,w407,w464],[w209,w242,w293,w346,w399,w407,w464],[w212,w242,w293,w332,w346,w407,w464],[w214,w293,w346,w407,w437,w464],[w215,w242,w293,w332,w346,w407,w464],[w217,w242,w293,w346,w407,w464],[w218,w242,w293,w344,w346,w407,w464],[w223,w293,w346,w376,w407,w464],[w232,w242,w293,w332,w346,w407,w464],[w232,w242,w293,w346,w407,w452,w464],[w233,w242,w293,w332,w346,w407,w464],[w233,w242,w293,w346,w407,w452,w464],[w242,w252,w293,w346,w407,w464],[w242,w256,w293,w346,w407,w464],[w242,w257,w293,w346,w407,w464],[w242,w262,w293,w346,w407,w464],[w242,w266,w293,w346,w398,w407,w464],[w242,w269,w293,w332,w346,w407,w464],[w242,w271,w346,w407,w445,w464],[w242,w272,w293,w332,w346,w407,w464],[w242,w274,w293,w346,w407,w464],[w242,w275,w293,w343,w346,w407,w464],[w242,w279,w346,w385,w407,w464],[w242,w287,w293,w332,w346,w407,w464],[w242,w287,w293,w346,w407,w452,w464],[w242,w288,w293,w332,w346,w407,w464],[w242,w288,w293,w346,w407,w452,w464],[w242,w293,w309,w346,w407,w464],[w242,w293,w313,w346,w407,w464],[w242,w293,w314,w346,w407,w464],[w242,w293,w318,w346,w407,w464],[w242,w293,w331,w332,w452,w464],[w242,w293,w332,w346,w352,w407,w464],[w242,w293,w332,w346,w356,w407,w464],[w242,w293,w332,w346,w363,w407,w464],[w242,w293,w332,w346,w407,w464,w483],[w242,w293,w332,w346,w407,w464,w488],[w242,w293,w332,w346,w407,w464,w496],[w242,w293,w332,w346,w407,w476],[w242,w293,w332,w346,w407,w479],[w242,w293,w332,w346,w407,w483],[w242,w293,w332,w346,w407,w488],[w242,w293,w332,w371,w452,w464],[w242,w293,w332,w381,w452,w464],[w242,w293,w332,w452,w464,w502],[w242,w293,w332,w452,w464,w507],[w242,w293,w334,w376,w407,w464],[w242,w293,w335,w385,w407,w464],[w242,w293,w339,w346,w407,w502],[w242,w293,w339,w346,w407,w507],[w242,w293,w340,w346,w407,w502],[w242,w293,w341,w346,w407,w507],[w242,w293,w342,w407,w464],[w242,w293,w346,w352,w407,w464],[w242,w293,w346,w353,w437,w464],[w242,w293,w346,w354,w407,w464],[w242,w293,w346,w356,w407,w464],[w242,w293,w346,w357,w445,w464],[w242,w293,w346,w358,w407,w464],[w242,w293,w346,w363,w407,w464],[w242,w293,w346,w366,w407,w429,w464],[w242,w293,w346,w370,w407,w464],[w242,w293,w346,w371,w381,w407,w464],[w242,w293,w346,w372,w407,w464],[w242,w293,w346,w379,w407,w464],[w242,w293,w346,w380,w407,w464],[w242,w293,w346,w394,w407,w502],[w242,w293,w346,w394,w407,w507],[w242,w293,w346,w395,w407,w502],[w242,w293,w346,w396,w407,w507],[w242,w293,w346,w397,w464],[w242,w293,w346,w407,w452,w464,w483],[w242,w293,w346,w407,w452,w464,w488],[w242,w293,w346,w407,w452,w464,w496],[w242,w293,w346,w407,w452,w483],[w242,w293,w346,w407,w452,w488],[w242,w293,w346,w407,w476],[w242,w293,w346,w407,w479],[w242,w293,w346,w407,w484],[w242,w293,w346,w407,w485],[w242,w293,w346,w407,w489],[w242,w293,w346,w407,w490]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 150) (nx := s30_x_5) (decHints s30_P 1327 [0x141424fcb60f5066,0xf5f42f048f04b05f,0x1f1e4b0d5fe5f63f,0xfbfb4c4c70f4b10d,0xfb4c16f4cfb4114,0x3e044b7f0fb0fb2e,0xc4c36f44fbf5f1e4,0xc0e0b5f0e01e4fb4,0x4ce5f443e0444c04,0xb33f5e4fb4c4c6af,0xecb0fb019ffbfb0c,0xb4c4c16f4cfb41f3,0x411fb1440e4cfbf,0x3044221e0110d03,0x101122001e04ff0f,0x40e6b22002033001,0xf99ff6f99f54f411,0x6b21fb9f91fe6f54,0x4003300115c0206b,0x100331e14f8c0204,0x20e3b0022001101,0xf47fa9f64f411220,0x31f2afcd37f64fa9,0x4012059f8853b3b,0x20e0e9f00af15b5b,0xf0e06644001132f0,0xf46f069f27361020,0x405522000e5c3ee0,0x7af88504f04f411,0x1122f030e04013,0xf41055b1010771e4,0x1014c8f0c1010c8,0x8f10101078f05011,0xed0f002211010147,0xdf1e014f14f41144,0x12211e0950df950,0xdfb50df1e041141e,0xcb411223315e0b50,0x44dbf03304ebc03e,0x4388f3341411dbf1,0xc9f0d9f24b4b005,0xe0665581f022e80,0x79f08af27362020f,0x2203e30f98f1e0d0,0x429af22414114011,0x71e861f032e80e05,0x7035f414b2050017,0x55050011435fcb57,0x1456f50577056f0,0xec0f05050a8f1e5c,0xdfc50df5e041144,0xe041141e030e7dc5,0xbd1e0a50dfa50df5,0x3e2c00c0c411220e,0x44850df033002201,0x16fbb7b411850df1,0xf7b2bbbb7b7bbbbb,0x7b90f7b21e7c7bf3,0x87f0e8f00e7cb2f,0x11441140527f7f36,0x5f811241140157f4,0x8f06f41141405019,0x221e30522010c3fd,0x15f27f2217f23411,0x3811221e30522010,0xb010105b5b22f9f2,0xfa0f5d5d5025f1e5,0x5df8f5da0f4114a0,0x50501083f4e4ba0f,0xf8118b0fb0f6d6d,0x7b08fb0f6d09f6db,0x79f22cccc1e7b27b,0xe22ecc27b2bb7b7b,0xbbbbb46fbb26fcc2,0xbb0e2acac1ebb227,0xb7b24fac2e22eac2,0x56f10f21e7b1e627,0xb3e63e2662bb7b7b,0xbbbb78ffd2bb34f7,0xe26621ebb1e6227b,0x71e02e30e0bb3e63,0x3110557703e32e07,0x1221e42e52e0b330,0xe22e0b33035503e,0x110e0110e02211,0x222e0550e01e5001,0x1e0110e0110e01e1,0x21e300500550e055,0x5b5b9e30efe01e1,0x35b5b02f1e5b2201,0x2e20e0411220e5b0,0xf55f1e0cc4e06600,0x4e4b4114003ecc55,0x20e4b03033020a1f,0xc0e0662e22e04112,0xeac1e077f77f1e0a,0x1f68f10104114003,0x20303e1f49f2021b,0x8f618fe7f4112200,0x5ff2f6e027720f73,0xf411225511e045f4,0x5520f58af169f58,0xf098f98f1010acac,0x14f14ff2ff2f0e30,0x3f2e04112203eac,0x11221125e067f67f,0x8fa8f03f03f10104,0xc04f04f3030cccca,0x201e6554112203ec,0x1e65e13e35102e20,0x100112e32e2020,0x551e03e2110e011,0x10e0110e03e1330e,0xe0550e0550050e01,0xf9e20efe03e13220,0x11495f4114411457,0xc41141406f81184,0x5da0f0e0c010100c,0xe5da0fa0f5d5df8f,0x503ecb4115d1440,0xb0f6d6d09f6db0f5,0x8116d1880e6db0f,0x5e123650df20cfe,0x5e123550df20cfe,0xfe05e125d5d20cfe,0xfe05e1a0f3a0f30c,0xcfe05e126d6d20c,0x5e1b0f3b0f3]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (s30_d_6_0 ++ s30_d_6_1)
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append s30_l_6_0 s30_l_6_1)
def s30_x_6 := toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6 : 242 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w39,w242,w293,w346,w407,w464],[w40,w242,w293,w346,w407,w464],[w41,w242,w293,w346,w407,w464],[w42,w69,w293,w346,w407,w464],[w42,w78,w242,w293,w346,w407,w464],[w42,w99,w293,w346,w407,w464],[w42,w108,w242,w293,w346,w407,w464],[w42,w142,w293,w346,w407,w464],[w42,w185,w293,w346,w407,w464],[w42,w242,w293,w332,w346,w407,w464],[w42,w242,w293,w346,w407,w452,w464],[w42,w242,w293,w346,w407,w507],[w42,w293,w346,w376,w407,w464],[w42,w293,w346,w407,w437,w464],[w45,w242,w293,w346,w407,w464],[w46,w242,w293,w346,w407,w464],[w47,w73,w242,w346,w407,w464],[w47,w78,w242,w293,w346,w407,w464],[w47,w102,w242,w346,w407,w464],[w47,w108,w242,w293,w346,w407,w464],[w47,w115,w242,w346,w407,w464],[w47,w185,w242,w346,w407,w464],[w47,w242,w293,w332,w346,w407,w464],[w47,w242,w293,w346,w407,w452,w464],[w47,w242,w293,w346,w407,w502],[w47,w242,w346,w385,w407,w464],[w47,w242,w346,w407,w445,w464],[w50,w242,w293,w346,w407,w464],[w51,w242,w293,w346,w407,w464],[w52,w57,w242,w293,w346,w407],[w52,w69,w242,w293,w346,w407,w464],[w52,w73,w242,w293,w346,w407,w464],[w52,w185,w242,w293,w346,w407,w464],[w52,w218,w242,w293,w346,w407,w464],[w52,w242,w275,w293,w346,w407,w464],[w52,w242,w293,w346,w407,w502],[w52,w242,w293,w346,w407,w507],[w54,w242,w293,w346,w407,w464],[w55,w242,w293,w346,w407,w464],[w57,w99,w242,w293,w346,w407,w464],[w57,w102,w242,w293,w346,w407,w464],[w57,w185,w242,w293,w346,w407,w464],[w57,w209,w242,w293,w346,w407,w464],[w57,w242,w266,w293,w346,w407,w464],[w57,w242,w293,w346,w407,w502],[w57,w242,w293,w346,w407,w507],[w62,w242,w293,w346,w407,w464],[w63,w242,w293,w346,w407,w464],[w64,w242,w293,w346,w407],[w64,w242,w293,w346,w407,w464],[w69,w122,w242,w293,w346,w407,w464],[w69,w242,w293,w346,w385,w407,w464],[w69,w242,w293,w346,w407,w464,w507],[w69,w242,w293,w346,w407,w464,w510],[w69,w293,w346,w407,w464,w502],[w73,w150,w242,w293,w346,w407,w464],[w73,w242,w293,w346,w376,w407,w464],[w73,w242,w293,w346,w407,w464,w502],[w73,w242,w293,w346,w407,w464,w510],[w73,w242,w346,w407,w464,w507],[w78,w115,w242,w293,w346,w407,w464],[w78,w142,w242,w293,w346,w407,w464],[w78,w185,w242,w293,w346,w407,w464],[w78,w242,w293,w331,w346,w407,w464],[w78,w242,w293,w346,w407,w464,w502],[w78,w242,w293,w346,w407,w464,w507],[w99,w126,w242,w293,w346,w407,w464],[w99,w242,w293,w346,w407,w445,w464],[w99,w242,w293,w346,w407,w464,w507],[w99,w242,w293,w346,w407,w464,w518],[w99,w293,w346,w407,w464,w502],[w101,w242,w293,w332,w346,w407,w464],[w101,w242,w293,w346,w407,w464],[w102,w155,w242,w293,w346,w407,w464],[w102,w242,w293,w346,w407,w437,w464],[w102,w242,w293,w346,w407,w464,w502],[w102,w242,w293,w346,w407,w464,w518],[w102,w242,w346,w407,w464,w507],[w104,w242,w293,w332,w346,w407,w464],[w104,w242,w293,w346,w407,w464],[w108,w115,w242,w293,w346,w407,w464],[w108,w142,w242,w293,w346,w407,w464],[w108,w185,w242,w293,w346,w407,w464],[w108,w242,w293,w331,w346,w407,w464],[w108,w242,w293,w346,w407,w464,w502],[w108,w242,w293,w346,w407,w464,w507],[w115,w242,w293,w332,w346,w407,w464],[w115,w242,w293,w346,w407,w452,w464],[w117,w242,w293,w346,w407,w464],[w120,w242,w293,w346,w407,w464],[w122,w155,w242,w293,w346,w407,w464],[w122,w218,w242,w293,w346,w407,w464],[w122,w242,w293,w346,w407,w437,w464],[w124,w242,w275,w293,w346,w407,w464],[w124,w242,w293,w346,w407,w464],[w126,w150,w242,w293,w346,w407,w464],[w126,w209,w242,w293,w346,w407,w464],[w126,w242,w293,w346,w376,w407,w464],[w140,w242,w266,w293,w346,w407,w464],[w140,w242,w293,w346,w407,w464],[w142,w242,w293,w332,w346,w407,w464],[w142,w242,w293,w346,w407,w452,w464],[w144,w242,w293,w346,w407,w464],[w148,w242,w293,w346,w407,w464],[w150,w242,w275,w293,w346,w407,w464],[w150,w242,w293,w346,w407,w445,w464],[w152,w218,w242,w293,w346,w407,w464],[w152,w242,w293,w346,w407,w464],[w155,w242,w266,w293,w346,w407,w464],[w155,w242,w293,w346,w385,w407,w464],[w168,w209,w242,w293,w346,w407,w464],[w168,w242,w293,w346,w407,w464],[w172,w185,w242,w293,w346,w407,w464],[w172,w242,w293,w346,w407,w464],[w176,w185,w242,w293,w346,w407,w464],[w176,w242,w293,w346,w407,w464],[w182,w242,w293,w346,w407,w464],[w184,w242,w293,w346,w407,w464],[w185,w242,w293,w332,w346,w407,w464],[w185,w242,w293,w346,w366,w407,w464],[w185,w242,w293,w346,w407,w429,w464],[w185,w242,w293,w346,w407,w452,w464],[w185,w242,w293,w346,w407,w464],[w185,w242,w293,w346,w407,w464,w510],[w185,w242,w293,w346,w407,w464,w518],[w185,w242,w346,w407,w464,w507],[w185,w293,w346,w407,w464,w502],[w185,w331,w346,w407,w464],[w195,w242,w293,w346,w407,w464],[w196,w242,w293,w346,w407,w464],[w199,w242,w293,w346,w407,w464],[w201,w242,w293,w346,w407,w464],[w207,w242,w293,w346,w407,w464],[w209,w242,w293,w346,w407,w432,w464],[w209,w242,w293,w346,w407,w445,w464],[w209,w242,w293,w346,w407,w464],[w209,w242,w293,w346,w407,w464,w507],[w209,w242,w293,w346,w407,w464,w518],[w210,w242,w293,w346,w407,w464],[w211,w242,w293,w346,w407,w464],[w214,w242,w293,w346,w407,w464],[w216,w242,w293,w346,w407,w464],[w218,w242,w293,w346,w374,w407,w464],[w218,w242,w293,w346,w385,w407,w464],[w218,w242,w293,w346,w407,w464],[w218,w242,w293,w346,w407,w464,w507],[w218,w242,w293,w346,w407,w464,w510],[w222,w242,w293,w346,w407,w464],[w223,w242,w293,w346,w407,w464],[w225,w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 242) (nx := s30_x_6) (decHints s30_P 5366 [0xe0931df31e0997e0,0x3fe1b41df21e0771,0x5e19c6cdcecbe00,0xfe08e120e071e3ae,0x3e230e06be09e308,0xe09e200fe03e27e0,0x60e05e4201fe02b1,0x8b3309e0bbe0be0b,0xfdbdb6c2e30308b3,0x130abab1e0b1e3d2,0x2e0b0e30550e030e,0x2abab0e0b3301f1d,0x43ce02b1e021e32d,0x7e0ce60b0e60e09e,0xe20208b28b2209e6,0x1e21e634febeb9c2,0x550e020e1209b9b,0xb0e2663d4d2e20e6,0xed6f230e291f29b9,0x2b17e00b2e0607f,0xe05e13d01ffdcdbe,0xe0602fed6fa5e0a1,0xa1f1e8dd05fe80b2,0x5bec225e84d1db1f,0x208b28b220ebf5b,0xcda1f4b4b1e24e3,0x4b4b0e20e3020121,0x111e23322ad20522,0xc0cdc1e200f23422,0xe60601e0b1e6fbf0,0x6fdb1fcbcb8b68b3,0x2cbcb213e600b0b6,0x1e600f26611f5660,0xaafde0410e641e0b,0xd0e01b14e00cf2e0,0xbedbf111e0114e0d,0x2d11fad11e0551e0,0xe102e68e8bee191f,0xe60e10e98f098f01,0xa8f04e8b06fe10bd,0x7e0b6e102e0ba8f0,0x20e071e3ae0ee0b6,0xe09e37e03e303fe1,0xe206fe03e230e06b,0x1fe02b1e09e21e03,0xbe0be0b60e05e820,0x30301c31c3309e0b,0xb3e351fabab6c0e,0x30e5300110dbdb1e,0xfc1f40f2e0b0e300,0xe3dbdb0e0b330b50,0xe09e83ce02b1e021,0x9e67e0ce60b0e60,0xb9c0e20201c21c22,0xebeb1e23e627f9b9,0x20e60020e5200110,0xe266231f60f21f2e,0xe401fe021e6ebeb0,0xbe02b17e00b2e063,0x5e160fc1f02f10f,0x63e4be01b5e01b1e,0x1e480f05fe40b2e0,0xc5e421f40ff1fe1f,0x1c21c2e21cf4b4be,0xe1f5b5b1e24e3020,0x5252270f101010f,0x21e35b5b0e20e302,0xdc2241f23822111e,0x601e0b3e62cfcbcb,0xf1f0c0c1c61c3e60,0xb0b0e690f101002f,0x1f2330c0c253e600,0xe0410e681e0b1e64,0xa14e04cf2e03cfd,0x111e0114e080f0e,0xf16e0551e02e51e,0x6e55e131f50f90f7,0x4f01e502e68e1c,0xfe50bde60e50e04f,0xb14f014f04e1c06,0xee0b67e0b6e502e,0x8b0e03008b8b01fe,0xffe0b6f03e8b008b,0xfe1b3f73fa6fa3f0,0xfe11e20e34e501,0x3e59e171e19e2be5,0xe64e57e10e0b1122,0xb0b25e59e131e10,0x61f03e41e1641e12,0x8550e4113e0b061f,0xe10e43444e13664,0x1e510e41440e1a2f,0x22f22f0e01e568,0xe84114551e0b2e8,0xe51e853884e5366,0x1641e11e0b1e5c4f,0x29f6b6b13e83e41e,0x220b0b43664111e5,0xe1551e40e13441e1,0x41e1642e10e41442,0xe4113e208d8d03e,0x4113444e13664855,0x50bdbd01e214411e,0x4551e25e81e5621e,0x3224e53661e85141,0xe40ae11e252e855,0x1e13e595e15cf2e1,0x363be51e1a2f2e16,0x110ee1a4f1163e16,0x2fe195e16cf2e18,0x3631e5c4f2e561e5,0x5e5ce182f1163e16,0x504fe8b1166113e6,0x113e65e5ae1be6be,0xe6be5be15e1c1166,0x1f03e41e10b43e1b,0x8550e4113e6081f8,0xe42441e12277411,0x54411e60e162f0e1,0x2f32f0e01e50b81e,0x84114552e61e5003,0x852881e52277660e,0x8850e65572f0e51e,0xb2e53e41e10b41e1,0x664111e5447af3b3,0x40e12441e1227743,0xe1440e1442e1551e,0x1f71f03e41e10b41,0xe38550e4113e307,0x11e4112441e12277,0x31e507d7d04411e3,0x552e31e50e01e50b,0xe52277331e851414,0xe1330e52e8552331,0x73e10e4557cf3e5a,0xe10b2e162f1e13e5,0xe1b4f120b0b2be51,0xe8558cf3e5be177,0x572f1e502fe173e1,0x83f120b0b2e20b2e,0x110b0b5e59e177e1,0x5e0bbe500fe19e0b,0x110b0b5e58e174e1,0x5e0bbe500fe19e0b,0x1e70e61e52e174e1,0x71e91e71e9151f4f,0xe17e73e65e58e15e,0x1e071e1ce6de502f,0xe95e0331e04af61f,0x3300e50ec0f03300,0xe61f0e01b1b061f0,0xf0e041141ec0f00,0xe061f61f067f67fc,0xf300e6009cf00553,0x1df61f1e0551e0ac,0xe06600e50e03f054,0x61f0e067f67f03f4,0xe041141e03f0e01e,0x104e13660040e041,0x2e12e08102e11e08,0x11e401e0b061f2e0,0x93f10e0b74f11e4f,0x74f8550e401e0b11,0x342e11e43444e11e,0x14461f1104e10e43,0xe0b64082e414e0b1,0xb67f067f00e42bb,0x40ba2f5e0b2e405e,0xc9f22f2e07e0b5e,0xf03300e95e0111e,0xa01e22f3300e10ed,0x2f025521ed0f2e0a,0x45f45fd0f1e022f2,0xe61e0bcf00110e0,0x22f1e0111e0ccf30,0x6400e10ef2f0dcf,0x45ff2f5e01e22f0e,0x25521ef2f0045f,0x404e53661e010e04,0x22f004402e51e04,0x582e02e53e801e0b,0xf50e0b250df5584f,0xe8411401e0b5594,0x2e50e803884e5366,0x84e50e822f550338,0x2e852e0b1e250df8,0x5f00e22bbe0b6804,0xe0b2e805e0b45f04,0x2c07e0b5e80bc4f5,0x2c0e01e2c58fdb1e,0x5b2c0550e02c0e1b,0x60edb6bdb4110e2c,0xb43fd3fdb21e2c36,0xfdbdbabdbdb33dbd,0xab1e3c2cfc2c2cc1,0x3c00110e01e3c69f,0x10e3c4b3c003c0ea,0x1e3c36636b0eab41,0xb33ababd4fc6fab2,0xbc3c3c01fabdb0ea,0x6b201df8bf1e6b3c,0x2f6b05500110e01e,0xababdbdb4110e6be,0x25f6b92f2e6b3663,0xdb12fdbab26c53f2,0xb6b40fd1f1df3fab,0xb0e07c1eab06b3b6,0xc2eab1e7c007c1ed,0xab4110e7c4b7c007,0xbdbababdbdb12fdb,0xb73fab21e7c3663d,0x31eab07ced7c7ca,0x33111e0b0e305504,0xabf3f4432eab1e34,0xf50f31eab1e0b3ab,0xb4e320e3dbababe3,0x31edb00110ab3e0,0x1e3833111e0b0e38,0xf2d3dbd1f8832edb,0xdb1e0b33abdbdbc2,0xdb3e0b4e320e31e,0x4e0221e0e9f81f1e,0xe500e200e70e66f,0xf0e01b1b081f0220,0xe04114003660e81,0x81f81f077f77f66f,0x70eac0ecf00553e0,0xf1e0551e0fcf200e,0xb200e500f31df81,0xe077f77f1e0ac0e0,0x114001eac01e81f0,0xb0b010040e041e04,0x2e11e08101e1220,0x81f662e02e12e081,0x11e61115f13e61e0,0x50e400750df11c3f,0x42441e1227741185,0x104e10e42242e11e,0x2e410e4113e681f1,0xe61e32b8e40b2e68,0x11077f77f077f00,0x24e4662f02fe62e4,0xe4b611df5b5bb2f2,0xb21df242f2e21e30,0x4b4b0e205f33f1e2,0x2e21e3063f2e21e3,0x30e01be02252f23,0x51df1000e20e010e,0x222e038e02b41e01,0x50df750df29e02e4,0x8af32f1e04e4227,0xe70e44f4e0111e,0x1e32f2200e100e2,0x3553001e44f0e0aa,0x55f44f1e032f32f0,0xe0baf00110e055f,0xe0b31df200e70ecc,0xc31df32f1e0111,0x1e32f0e00b400e1,0xecc55f55f1e0cc1e,0xe010e04003553001,0x4400e10220b0b661,0x32f66004402e51e0,0x50e62e02e53e81e0,0x3f55b5f51e65513f,0x2277660e84114002,0x2282e50e802881e5,0xf3e64e50e832f550,0x80b2e642e8551e23,0xf055f00e61e32b8e,0x2fe62e8055055f55,0xf4b4bb2f4e8672f0,0x2e21e30e5b22701d,0xfc5f1e2c21df2b7f,0xe35b5b1e2019f2d5,0x22d7f232e2332e21,0x20e050e030e05be0,0x2b41e0251df1000e,0xf22e8222e0305fe0,0xeb1efc4e82223f23,0xe1bfc0e01efcb9f,0x145b0efc0550e0fc,0x720efc0eeb3beb41,0x2ebebf5f08feb227,0xfc60febeb9bebeb2,0xebcc8f9b1ebc2c0e,0xbc0eabc00110e01,0xb0e9b41144b0ebc0,0xf24f9b227721ebc3,0x9beb0e9b229b9b16,0xf9bf1e3b3c0ebc3d,0x5500110e01e3bca,0xebeb4113be2f0e3b,0xc7f3ba7f2e3b9b9b,0xfeb9b29ce5f22772,0x1f65f4da5f9beb75,0xe0ed1e9b06b0e3b2,0xe9b1eed00ed1eeb0,0xb41144b0eed00ed2,0xeb9b9bebeb75feb9,0xb3f9b227721eedeb,0x4021e9b07c0eed9b,0x2422111e20e60550,0x9b9ba5f4422e9b1e,0xbd8f31f21e9b1e26,0x3e23e6220e6eb9b9,0xe68021eeb001109b,0x2eeb1e2822111e20,0xb26f91f2eb65f882,0xe61eeb1e2669bebe,0xe2f5beb3e23e6220,0x5ba31df521df3e5b,0xf5b227723660e31e,0xb5b225b5bd21dfda,0x5f1e5b010105b4b5,0xfcfc2c2c10f5b50d,0xcfc2c36f2cfc4114,0x1e2c0efc0e0c3b0,0x21df2c0c2e2c0e0c,0xcf41dfc41df0c23,0x10100ccb0c0c660c,0xf2cfc02f3e0c02c0,0x440e2cfcfc2c2c36,0xe030e06be04512c1,0x351df1000e20e010,0x22e048f8e02b41e0,0xe4222c2c29e02e42,0xe070e030e01be04,0x2b41e0451df11e02,0x1e4003af2e038e0,0xf0e5c5e4fc3fc39e,0xe5c0ef0f357f5cf0,0xc4112277200ef0f3,0x35530036630550e5,0xff0ff0f0c0f5c5c0,0xe8d311df08d0e044,0x112277200e8d3e01,0x3660e6f00552e04,0xd00c0fc0f035505c,0x1df085f1e5c008d8,0x5f31ec0f00e85f30,0x21df5c85f2e5c0e8,0xf0e5c0ec0f041140,0x6f5c0cc85f85f0a8,0xc5c385f85f55c5cf,0xe76f1e035530065,0x6e276f5e06e23e0,0xb0e00e313002e20e,0xe20ec0f0e32e01ed,0xfc0f00e32e03e31,0x2c0fc0f0304e322c,0xf0d1e8c4e3225e32,0x660e8c3e0d1e8ce7,0xe0550e0d4114003,0x66f0d0d025522772,0xf071f0e0d0f8c8c0,0x60e71f4e0202211d,0xf00552e041140036,0x6f0255227708c037,0xd0071f71f0066f6,0xe30f001df030f1e,0xd30f2e0d1e30f366,0x66f0411400911df0,0xd47f0d098f0e0d0e,0x77200f2f3e30f0d0,0x1e00e86f1e025522,0x35e886f1e33e08e3,0xe00e2120033000e,0x3e30e270e2001eeb,0x5e2366f66f2e03e2,0x6e202200366f66f0,0xf1e4be2f0e4b6e23,0xe31e4bd31df621d,0x1dfeaf4b22772366,0xb05b0e4b224b4be2,0x5050cd4b1005f1e4,0x3cbc4114bcbc3c3c,0xebc3b0ecbbc3c46f,0xcb2e3c0ecb01e3c1,0xfd41dfcb2411df3c,0xc0ecb66cbcb051d,0xbc5050fd3ecb03c0,0xe3cbcbc3c3c46f3c,0xe06be04113c1840,0xdf1001e20e3c0e03,0x6f05fe02b41e0551,0x223c3c22e8222e0e,0x70e0300ebcbe04e8,0x1e0651df11e020e0,0x37f2e0305fe02b4,0xebd5e8bc3bc31e80,0x725e01ebd221df03,0x48f0010e0255227,0x108c03661e0bdbd0,0xc0acac0d0fd0f041,0xf00401df097f1e8,0x97f2e8c0e97f11ed,0xf97f02552111df8c,0xf18c8c78f8c0ac97,0xf0e8c0ed0f097f97,0x6f41140068c8c314,0x296f5e06e27e00e9,0xe01eab002e20e06e,0xed0f0e31e00e3531,0xf030333e03e31e20,0xfd0f04e322d0fd0,0x3e7d4e3225e322d,0x36633e01e7d121df,0x3af0010e0355300,0x1227705c1e07d7d0,0x51ee0f044f44f041,0x1e44f101df0e0f0e,0xff0f1ee0f551ee0f,0x9ff0f0355300a01d,0x3f3ee0ff0ff0f7,0x20004f0ef0f0e44f,0xe35e00e9d4112277,0xe35e49d1e33e08,0xe2521e01e9b00330,0x3e23e30e270e200,0xf02e202200309b2e,0xe3b6e239e2344f44,0xe418f6b6b07f7e00,0x1af0f7f1e03b1e04,0x8f3e81e087f01e40,0xc1e01e5c0088a7fe,0xe320e370e32e01e8,0xe35c05c030333e05,0x3c7f6e38c08c0305,0x3b3b07f5e00e6b7e,0x1af017f006e409f,0xe81e006f05e46b0e,0x1e0d008892f95f3,0x30e260e200e2521e,0x22000d00d2e08e2,0x2200f0f0f0f02e2,0x71e35e08e225f6e2,0x9e39e006fe420e0,0x20afe08e230e066e,0xbbf2204b4b5b5b9e,0xf0b2f0041df721df,0x33e8f0e920f0e307,0xfaf0e295f0e738f2,0x104b5b0bf5b4b2ec,0x1f68f1033f01b49f,0x88f50c5f0a59f50a,0xb41143b3b6b6be1f,0x3b7e03b6b28f6b3,0x1e4017f01bf033b,0x3b20f9e85e0df0df,0xe01e43b6b6babf44,0x6b06b3e0f7f01bf2,0x7e85e0ef0df02e42,0xe43b6b6bcbf6b38f,0xe6b1e3bcbcb0c0c5,0x8f3bf9f3e3b03b01,0xbf0ccb2dce41df2f,0x1b3b10103b0cb0c2,0xb53b3b03b0b1f3bf,0xb28f6b3bf1fb8fa3,0x3b1440e6b3b3b6b6,0xe0300e3b6e04f4f1,0xce42ea7e4200e6b0,0x18e43b6b6be2fbe8,0xe14e4220b0b41e3b,0xe3b3e87e40e13342,0x10e4116b3b3b39f1,0x242e15e41e6b3664,0x559af51107e40e12,0xe462e410e411443b,0xea2e1ddde1ae40b2,0x4165fd1fb8f88f11,0x462e86e10e44e10e,0x6f80f0bfed6f0b2e,0x3f3bf68f41e1b2ed,0x6e50e44e51e4a5ff,0x87f0df0df0a56f0,0x9ea0e4006f0ef0df,0x75f12f2bf0bfab6f,0x30e06be041144114,0x3e05e40e20e010e0,0x9e02e4225e0001df,0xe06be04e4226b6b2,0x5e81e20e6b0e030,0xe1225e0101df00fe,0xbbe04e8226b6b201,0x7e420e070e0300e3,0xe42e0301df0036e0,0xbe05e43b33b39e01,0xe820e070e0300e3b,0xe0401df00303fe07,0xe05e83b33b300e12,0x9e20afe06e20e3a,0xe32e429d09d4e34e,0xe9d08c4e09e37e00,0x5035f9d02e9d1e00,0xe01b9d4e0acac025,0x40069d9d301e71f0,0x4200e9d1e3ae0411,0x2e09e302fe02e3be,0xe020b0b33080055,0x30e08102e11e02e1,0x8e31e071f332e01e,0xe4009d114bf1491,0x2e15e40e9d0e3855,0xe371f1103e411224,0xe02e9be010e4113,0x1e93e05e40e20e01,0xe45e99e02e4222e0,0x3e300e350e35e1b1,0xfe1b3e31e20e9d,0x3225e3229d9d21e3,0x20e070e02e9be04e,0xe0baf001e90e0ae4,0x2e9be01e45e91e4e,0xe93e07e420e070e0,0x47e01e40079f2e01,0xf096f9e01e45e91e,0x23e00e24e03e2396,0x2e8d1e03664e07e,0x3e03550e0f0d9f8d,0x8d1e003f03f01b8d,0xbe0411227720e01e,0xe06e27e08e230e06,0x3660800552e09e29,0x8102e11e02e101e2,0x1e208d2e01e20e0,0xe296f11b01df11e4,0x1e96f8550e400715,0x103e4113342e17e2,0x1be014e211448d1,0x3e736e07e45e730e,0x6be05e41e79e03e4,0xbcf0e0ae45e730e0,0x41e71e4be01e72e0,0x7e45e730e06be05e,0xe03e41e70078f6e0,0x5e41e71e47]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w227,w242,w293,w346,w407,w464],[w230,w242,w293,w346,w407,w464],[w231,w242,w293,w346,w407,w464],[w232,w242,w293,w346,w407,w464],[w233,w242,w293,w346,w407,w464],[w234,w242,w293,w346,w407,w464],[w235,w242,w293,w346,w407,w464],[w242,w251,w293,w346,w407,w464],[w242,w255,w293,w346,w407,w464],[w242,w259,w293,w346,w407,w464],[w242,w264,w293,w346,w407,w464],[w242,w266,w293,w346,w407,w437,w464],[w242,w266,w293,w346,w407,w439,w464],[w242,w266,w293,w346,w407,w464],[w242,w266,w293,w346,w407,w464,w502],[w242,w266,w293,w346,w407,w464,w518],[w242,w267,w293,w346,w407,w464],[w242,w268,w293,w346,w407,w464],[w242,w271,w293,w346,w407,w464],[w242,w273,w293,w346,w407,w464],[w242,w275,w293,w346,w376,w407,w464],[w242,w275,w293,w346,w383,w407,w464],[w242,w275,w293,w346,w407,w464],[w242,w275,w293,w346,w407,w464,w502],[w242,w275,w293,w346,w407,w464,w510],[w242,w278,w293,w346,w407,w464],[w242,w279,w293,w346,w407,w464],[w242,w280,w293,w346,w407,w464],[w242,w282,w293,w346,w407,w464],[w242,w285,w293,w346,w407,w464],[w242,w286,w293,w346,w407,w464],[w242,w287,w293,w346,w407,w464],[w242,w288,w293,w346,w407,w464],[w242,w289,w293,w346,w407,w464],[w242,w290,w293,w346,w407,w464],[w242,w293,w308,w346,w407,w464],[w242,w293,w312,w346,w407,w464],[w242,w293,w316,w346,w407,w464],[w242,w293,w320,w346,w407,w464],[w242,w293,w322,w346,w407,w464],[w242,w293,w331,w332,w346,w407,w464],[w242,w293,w331,w346,w407,w452,w464],[w242,w293,w332,w346,w371,w407,w464],[w242,w293,w332,w346,w381,w407,w464],[w242,w293,w332,w346,w407,w464],[w242,w293,w332,w346,w407,w464,w502],[w242,w293,w332,w346,w407,w464,w507],[w242,w293,w332,w452,w464],[w242,w293,w334,w346,w407,w464],[w242,w293,w335,w346,w407,w464],[w242,w293,w337,w346,w407,w464],[w242,w293,w338,w346,w407,w464],[w242,w293,w339,w346,w407,w464],[w242,w293,w340,w346,w407,w464],[w242,w293,w341,w346,w407,w464],[w242,w293,w343,w346,w407,w464],[w242,w293,w344,w346,w407,w464],[w242,w293,w345,w346,w407,w464],[w242,w293,w346,w353,w407,w464],[w242,w293,w346,w357,w407,w464],[w242,w293,w346,w369,w407,w464],[w242,w293,w346,w376,w407,w445,w464],[w242,w293,w346,w378,w407,w464],[w242,w293,w346,w385,w407,w437,w464],[w242,w293,w346,w394,w407,w464],[w242,w293,w346,w395,w407,w464],[w242,w293,w346,w396,w407,w464],[w242,w293,w346,w398,w407,w464],[w242,w293,w346,w399,w407,w464],[w242,w293,w346,w400,w407,w464],[w242,w293,w346,w407,w452,w464,w502],[w242,w293,w346,w407,w452,w464,w507],[w242,w293,w346,w407,w464,w468],[w242,w293,w346,w407,w464,w469],[w242,w293,w346,w407,w464,w470],[w242,w293,w346,w407,w464,w474],[w242,w293,w346,w407,w464,w477],[w242,w293,w346,w407,w464,w482],[w242,w293,w346,w407,w464,w483],[w242,w293,w346,w407,w464,w486],[w242,w293,w346,w407,w464,w487],[w242,w293,w346,w407,w464,w488],[w242,w293,w346,w407,w464,w491],[w242,w293,w346,w407,w464,w493],[w242,w293,w346,w407,w464,w496],[w242,w293,w346,w407,w464,w498],[w242,w293,w346,w407,w464,w499],[w242,w293,w346,w407,w464,w503],[w242,w293,w346,w407,w464,w504],[w242,w293,w346,w407,w464,w509],[w242,w293,w346,w407,w468],[w242,w293,w346,w407,w469],[w242,w293,w346,w407,w474],[w242,w293,w346,w407,w477],[w242,w293,w346,w407,w483],[w242,w293,w346,w407,w488]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 242) (nx := s30_x_6) (decHints s30_P 2430 [0x90e0ae45e72e9be0,0xe01e45e9de03e71e,0xfe479e0b110011b,0xe6be09e0bbe06e10,0xae1be493e100115,0x110011be09e6be,0xe0ee17e4a3e10011,0x5e127f51f2cf1cfb,0x1001100110011be0,0x11df5bf9e0de4ae,0x15e3be05e126fc2f,0x9e39e09e4ee1001,0xe27e0ce2110011be,0xe208fe1b9e29e07,0x23e30e270e200e25,0xe239e2396f96f33e,0xe00e3530008fe1b6,0xf0309e320e370e31,0x8fe1bde371f071,0x230e260e2001e8d0,0xee2022008d08d08e,0xe29e06e20e30bfe0,0x7705c1e01e7d4e09,0x100af7d02e7d1e02,0x7d3a7d4e0cccc041,0xf4e38e035530067d,0x3e00e32e8286f086,0x20e071e30bfe09e3,0x10e09e35e02e37e8,0x3e81e07d330e0400,0x1e02e50e020b0b33,0x5e32e01e304402e5,0x86f55511df5395,0x77330e87d5501414,0x3e8552232e54e322,0x90efe0551e86f3e3,0x95e80e20e050e02e,0x1e25e92e8222e01e,0xf21e31ea330310e3,0xe35ea3e32286f86,0x2e39ea5e30e20e37,0x2e97e806fe04e322,0x1e97e820e070e0,0x6fe01e85e94e0ecf,0x820e070e02e97e80,0xe10047f2e01e97e,0xe01ebd4e01e85e90,0xafbd02ebd1e03661,0xabd3e0411030f02,0x55227720e0f2ff2f,0x3e2376f076fde02,0x230e060cfe0ce24e,0x10e003fe23e08e,0x663e801e20bd0e04,0x402e51e02e501e23,0x5a11df522e01e204,0x141400755e276f5,0x2e57e23660e8bd55,0x2e21e76f5e855332,0xe85e730e050efe05,0xe05e81e73e83e73a,0xe85e730e067e806f,0x1e71e01e72e89cf7,0x30e067e806fe05e8,0xe81e788f6fae85e7,0x72e90efe05e81e73,0xe91e03e71e97e85e,0xb5500550efe01e85,0xe09e0b6e5be879e0,0xe693e500555e60ef,0x5510fe09e69e58,0xfe51b3e500550055,0xe534fd2ffbfebf03,0x55005500550efe05,0x11dfe11df05fe500,0x30cfe05e5d8fe3ff,0x9e39e8ae500555e,0x3e0ce25500550cfe,0x220210e21ea04fe2,0x1fea8e2376f76f3,0xe237e23e30e270e2,0x7d0303e300133e06,0x370e304fea4e37d0,0x200123e002fe320e,0xa5e202200bd0bd02,0x5fe230e260e201fe,0xe320e071e320fe00,0xfe230e0621fe004f,0xe4b5b5b0bf5b4b07,0x105af1e4b224e5b3,0xa3f4b227723660e3,0xed4114eded7c7c4b,0x2bf0ccbed7c89f7c,0x1eed3e0c3ecb0c0c,0xbcb13e7c07c01e7c,0x89f7cedcba6fcb2c,0x18b40e7ceded7c7c,0x4b224b4b49f4117c,0x19f341df2e21e31e,0xb0e35b4b4b811df2,0xe2f21df22e33e204,0x263f341df25b59f7,0x5b0e24b5b5b901df,0x3e205b332e21e31e,0xbe2f7e2031df22e3,0xe23e30210e24b5b5,0x7e31e97e23e30258,0x3423e4b68f6e22e7,0xf220501e4b1e20e,0x20e35b4b4be11df7,0x422e4b2e210e240e,0xb3e23e30e26bf234,0x5bfad220105b88f4,0xe3821e5b04b5b5b,0xe280e20e31e5b1e2,0xbf238822e5b2e210,0xf28f5b3e23e30e27,0x2ff21df246f36f89,0xdf2200f6bf21e725,0x1f7bf21e72d7f031,0x3e02e72e276af724,0xe700e3ccf1e30013,0xe70303e30054e30,0x5e31e77e32e77e3,0x30e70303e300133e,0x700e3acf1e30054e,0xe31e77e32e77e30e,0x3e30350e308fe1b5,0x31e77e32e77e31e7,0xe73e30310e31ea5e,0x77e35e704fea4e31,0x310e31517af5e31e,0x53e0b7cf3e0b3e30,0x2e0b8cf3e0b3e303,0x113e00bfe0b1e3,0x3cf0e101011011e3,0x1c3304e32b6e1c11,0xb04fe320e371e39e,0x5ae8b3304e32b9e8,0xf0e505033051e300,0x4fe320e374e355aa,0x458e42e33e49e1b0,0x4f5a11df313f3e30,0x4fe320e470e45e58,0x5f3e30314e83b4f0,0xea2e1e4f1b01df31,0xe370e38ea2e33e85,0x519af383f04fe320,0x258e23e30210e21,0xe008fe26e77e23e3,0x1df1e20012000e92,0x20052000e904e2b3,0xe09e200fe95e203e,0xe203e20012000e92,0xcf1e20052000e902,0xfe1b9e200fe97e2f,0xe9ae20250e21e908,0xac8c0eac09e200f,0xf1e30f098f98f101,0xac0014f0e30f0ef2,0x41df30fac1ef2f1e,0x2552acac13e30f4,0x210e21e91ea41140,0xe203fe904fea7e20,0xee0f0e03f1ee0f09,0x50cc5c0ecc0a8f0,0x3f1ecc0004f04f5,0xee0f641dfe0fcc1e,0xf35530041140ecc3,0xcf5e20214e615129,0x6cf5e20254e60e25,0x1012e0ce2ee63e2,0x24cf2e211e200110,0xc1e204e22b9e1c0e,0xbde8b09fe23264e1,0x50501e8b1e204e22,0xcf2e251e2005500,0x4de1b09fe23263e2,0x45b5f5511df6e23e,0x465e294f3e20450e,0xf1e800fe2a4f7e23,0x3e20210e21c3f14b,0x69e23e89ea2e293f,0x39f00fe282f7e232,0x54e37e20214e3151,0x3bfbe202fe9ae202,0x6613e600b0b6cbcb,0x11df90f656601ecb,0xb7e66bf230ccbcbf,0x3ecb446410e647e0,0xf610100cb8fcb1e6,0xb66cb0c0c011df11,0x231e0c6653e600b0,0x410e687e0b7e67bf,0xafe10c1e63e0c886,0x1e41e14e0b06fe50,0xe50afe102fe0b1e1,0x1e11e81e14e0b06f,0x4fe508fe102fe0b,0xfe50afe1ce702fe3,0x1e11e41e105fe606,0xfe606fe50afe11e4,0xe11e81e11e81e105,0xae204fe604fe508f,0xdaf06fe507fe12e4,0xe144508fd3fc41df,0x1e41e11e41e11e41,0xe53e308fe11e41e1,0xe11e30e102fe300f,0x51e25e508fe11e31,0xe21e11e20e13e29e,0xeaf06fe50cfe100f,0xe188524fc6fd41df,0x1e81e11e81e11e81,0xfe1335e11e81e1,0x1e30e102fe304fe5,0x59e11e29e11e31e1,0x1e11e20e13e204fe,0xf04fe508fe100fe2,0xe45e5f53fe41dffa,0x40e12e41e1440e10,0x502fe45e11e41e14,0xe1440e104fe304fe,0x204fe5de49e11e41,0x100fe21e1440e15e,0x4fe300fe53e308fe,0x8fe11e31e1330e10,0x1220e15e2de85e50,0x4fe508fe100fe21e,0x1012e0ae204fe30,0x100e7050501e10e7,0x12e02e0b1141e741,0xe7050501e10e7010,0x2e0b1181e751100,0xe902e10100e92e,0x92e041145e92e505,0x50500e902e10100e,0x10103ea81185e92e,0xdfd21df9ea2e1010,0x1144114f5f43ff41,0xe5050505000fe1b4,0x6fd4f051dfe21df2,0x811881181]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ s30_d_7_1)
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 s30_l_7_1)
def s30_x_7 := toC16 s30_d_7
set_option maxHeartbeats 0 in
theorem s30_n_7 : 246 = s30_d_7.length := by decide +kernel
def s30_d_8 : List (List Nat) := [[w42,w242,w293,w346,w407,w464],[w47,w242,w293,w346,w407,w464],[w52,w242,w293,w346,w407,w464],[w57,w242,w293,w346,w407,w464],[w69,w242,w293,w346,w407,w464],[w73,w242,w293,w346,w407,w464],[w78,w242,w293,w346,w407,w464],[w99,w242,w293,w346,w407,w464],[w102,w242,w293,w346,w407,w464],[w108,w242,w293,w346,w407,w464],[w115,w242,w293,w346,w407,w464],[w122,w242,w293,w346,w407,w464],[w126,w242,w293,w346,w407,w464],[w142,w242,w293,w346,w407,w464],[w150,w242,w293,w346,w407,w464],[w155,w242,w293,w346,w407,w464],[w185,w242,w293,w346,w407,w464],[w209,w242,w293,w346,w407,w464],[w218,w242,w293,w346,w407,w464],[w242,w266,w293,w346,w407,w464],[w242,w275,w293,w346,w407,w464],[w242,w293,w331,w346,w407,w464],[w242,w293,w332,w346,w407,w464],[w242,w293,w346,w376,w407,w464],[w242,w293,w346,w385,w407,w464],[w242,w293,w346,w407,w437,w464],[w242,w293,w346,w407,w445,w464],[w242,w293,w346,w407,w452,w464],[w242,w293,w346,w407,w464,w502],[w242,w293,w346,w407,w464,w507],[w242,w293,w346,w407,w464,w510],[w242,w293,w346,w407,w464,w518]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 246) (nx := s30_x_7) (decHints s30_P 1795 [0x1df0a0a06c02b2b0,0x6bf8b9098b9c0a1,0x8bd31df8b7078bec,0x1f103d0e04d01b1b,0xb11dc0b1f1011d0a,0x5050502b0e1b2b2,0x1fcd91f2b55fd0e5,0x1b01b06c05e2b2d0,0x1cdd02b2b0ef0df0,0x71cad0031df1c909,0xf0aa1cc31df1c70,0xe10101010050f006,0x1f002f502b1110f0,0xb2b5500f0e1f505c,0xf11f31f21f2b0ea2,0x11b11b19c15e2b40,0x1df5a1a5dd1df0df,0xf6717680f10e2b91,0x61315173f996b31d,0x11a3f0e141f1b3f1,0xe590f5b6f36632b,0x2b2b663632b55a6f,0x1ec12b70f2e2b0e9,0xa1a5ad10bf11b11b,0xb9190b80f5811df5,0x2f770e2b0bf21df0,0x17121a4f172f1516,0x82f5b4f2b1183f0e,0x722b55f4f0e57725,0xe71e2b70f0e2b227,0xf770a0e739f702b0,0xc21df77090e7511d,0x1e7551df341df4e7,0xb2e71b01b2e02b2b,0x25f04dc412f4071,0x1e740d1f00e7092f,0xb7700e74441ff3f4,0xe7111df7749f7701,0x1df4e7b21df77090,0xe02b2b1e7651df44,0xd2f00e7051f0c2f2,0xd3f807a2e7a0a880,0x890fe3f81e7800f8,0xa0e7b8f0e71b3e78,0x7721df77411df0e7,0xf43f2b0e7541df3e,0x31e7399353fc6fd4,0xf31e73993301fb2f,0x72e3791e73311f15,0xcf990a0e938f900e,0xdf1e98cf99073e91,0x2b2b1e9751df641,0x401b01b091b1e92e,0x5f00e9041d452f,0x42f45e94033f0c3f,0x99af9901b9904a4f,0xe97cf99073e9baf9,0x2b2b1e9851df5cf1,0xf0b5f0d5f00e92e0,0x80a0a09a1e9880c5,0xfb7f85e98c1f8d7f,0xe9cbf0e91b0e9882,0x1df2e9b01df0e9a0,0x65f2b0e96cf0e972,0x27721e9c7fa7fa5f,0xf227721e922d75f2,0xe22e672e92240f27,0x1dfaa093eaf7fa00,0xea021dfaa070eaf1,0x2b2b1ea951df4cf1,0x1b01b01b0a1b2ea,0xf26fa50f9ea1e41b,0x45544554a7fc6f34,0xaf2ea09f0ea1b0ea,0xeae11df0ea70eab,0xf39931ea2b0ea0cf,0x3355324f92ff5fe5,0x552e393935ea92ea,0x93eaf9f0ea1b0ea3,0xea111dfaabcf0ea,0x48f1ea2b0eab41df,0x552277236fc3f58f,0x255227721e577ea2,0xb090e1bf7f2e1b2e,0x1b070e1b301df1b1,0xc41df1e1b401df1b,0xe1b2b2b1e1ba51df,0xa0a0a01b3d9e1ba3,0xf53ff6fe6f8110a0,0xba3e1b81188118c7,0xe1b38f1b1b8bf0e1,0xf0e1b201df0e1b70,0xb97e1b2b0e1bd41d,0x51f47f37f39935e1,0x112e39393311336f,0xe1bf8f0e1ba3e1b3,0x39f1b1b7af0e1b90,0xb2b0e1be41df0e1b,0xb5f69f46f1e17be1,0x227722112277224f,0x5f01b1b0aa02e211,0x6f0d9fc9f9091af3,0x2b08af79f707e8f5,0xa1b02b46c4f41df4,0xb01b01b01b0aa17f,0xa044d406f401b01,0xf860f895f80a0a0a,0xfe7f865f43f87f07,0xf0990862f57f8873,0xf00e1b2af0a0a035,0xb078fc8f7079bf18,0x1e02b49c4051df42,0xb01b01b1b0e91b1b,0x48f0e2f039901e41,0x28f2e393933020f0,0xa0a056f0770372f,0xe9f909bbf18f04af,0x151df42b00e1b0af,0xe1b01b2e02b4ec4,0x5f029f01e41b20e7,0x227722059f22770e,0x1b035f02e2b3f88f,0xbf03992e01b008f0,0x99880901df046f04,0xf707701dfcaf00ea,0xd3251df32b0b9f3a,0xa0a0aa0e9aa2b3d,0xfa01df2e393930e8,0xb0d8f01b056f03b4,0x2277037f05bf2e01,0xdfcaf077880211df,0xea6af16f909011,0xa02b2ad2351df22b,0x7720e80aa0e70ea0,0x1b02e2b6f311df22,0xdfceace1b2ea17fa,0xa221df0ea90ea121,0xaaf1f0ea2b0ea70e,0x8ba5fd4f89f321df,0x1df07f8b118b8b11,0x21df18f2e6f26f32,0x39931b213f63f1b5,0xcaf2291fdaf22772,0x93a25af19fa621df,0xe7221feaf2277239,0xf2451df22b20e90,0xe39277faf7992b28,0xf7e1b3e93e1b0e22,0xbfa2e92cf2e91ba1,0x96611658fc2faaf5,0xe92b0e970e93cf8e,0x2e91ea611699a2f0,0xa31df29f1b2e9abf,0xa3e9aa655669f25f,0x9931df8e9aa02f7e,0xaac4f0ea2b0ea70e,0xf3e1b3e77e1b6556,0xfd5fa31df4bf1bb1,0xba2e7611df2e7f5,0x92e7d21df2e70b11,0xe72b4e70b0b110b,0x5faafe2f1ea77e4f,0xb1b2e768f2e747f0,0x1f3ea3e73ea0b550,0xb92e7e21df2e7ae,0x3f0ea2b4e70b0b55,0x9f6f34f89f87faa9,0xbf61b2e73bf2e71e,0x2e7ecf2e71e96cd1,0x7faf799631fdcf6a,0xf1e72b2b5e74e92e,0xf5e1b06f47784f94,0xb2b0e1b12f2e1b52,0xf5c5f5901df3e1b2,0xf0e2b55d2f5211d,0xfdafa2e1b9cf42b1,0xba3f1e2b75fb2f1b,0x3f1e2b92e1b7bf42,0xb2b172e1bfcf42b8,0x133f120f1ea95f81,0xbfd0e2b11d1f159f,0x7f1ea1b1ea12bf12,0xea2b2b0ead3f2ead,0xe2b27f15fdcfeaf3,0x2b92eaccf82ba6f1,0x2eaf31df82bf4f1e,0x8f1e9151e7fa2b17,0xe91001df3e1f3f18,0x5e3f5311df1e91b1,0xb2b3e9a1e95ebf3e,0xe9041df31e2b3e92,0x128f15157f92b172,0x1101df2e11e7142f,0x75b7f5a01df1b1e7,0x1e7a1e75fbf2e51e,0x1e2b92e7acf21e2b,0x72b4e7]) s30_cfg (s30_l_7) s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 32 = s30_d_8.length := rfl
def s30_d_9 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := levelStep_fast (nl := 32) (nx := s30_x_8) (decHints s30_P 40 [0x1f11fb1fcd60f00f,0xad01f02fc1fdd3d3,0xd10f40f2b6c80f2b,0x2ba1f1de1f50ffd4,0xf2df1f21f2b9c70f,0x90f2b2bec41f2b91,0x2bdc]) s30_cfg (s30_l_8) s30_n_8 rfl (by decide +kernel)
def s30_x_9 := toC16 s30_d_9
theorem s30_n_9 : 1 = s30_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 10 := lowSearch s30_B s30_l_9 (by decide +kernel)

def s31_T : Nat := 12585501198194880168
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s31_B s24_B s24_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,5,7,9,10,11,13,15],[0,1,2,4,6,8,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,7,11,12,10,6,5,2,9,1,8,4,3,13,15,14]]
def s31_d_3 : List (List Nat) := [[w76,w242,w293,w346],[w106,w242,w293,w407],[w110,w242,w293,w407],[w129,w242,w346,w407],[w144,w242,w346,w407],[w176,w242,w293,w346],[w242,w275,w346,w445],[w242,w280,w346,w407],[w242,w293,w322,w346],[w242,w293,w346,w429],[w242,w293,w351,w407],[w242,w293,w355,w407],[w242,w293,w366,w407],[w242,w293,w374,w407],[w242,w326,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 15 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w69,w242,w293,w346,w407],[w73,w242,w293,w346,w407],[w115,w242,w293,w346,w407],[w126,w242,w293,w346,w407],[w142,w242,w293,w346,w407],[w155,w242,w293,w346,w407],[w185,w242,w293,w346,w407],[w218,w242,w293,w346,w407],[w242,w275,w293,w346,w407],[w242,w293,w331,w346,w407],[w242,w293,w346,w407,w437],[w242,w293,w346,w407,w445]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 15) (nx := s31_x_3) (decHints s31_P 22 [0x104b63b5402b0302,0x11b00ba9870]) s31_cfg (s31_l_3) s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 12 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 12) (nx := s31_x_4) (decHints s31_P 18 [0x83e0592a1e061b41,0x3e00b73]) s31_cfg (s31_l_4) s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 1 = s31_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 1083307747212570280
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s32_B s16_B s16_L (by decide +kernel)
def s32_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(281470681808895,6,[0,1,2,3],false),(2459565876494606882,3,[2,3,4],false),(47851476196393130,3,[1,2,4],false),(3674993371882992384,3,[0,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
  · exact s32_s_3
  · exact s32_s_4
  · exact s32_s_5
  · exact s32_s_6
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(2,[]),(6,[]),(4,[]),(0,[]),(1,[]),(3,[(1,2,3)]),(3,[(2,3,2)]),(3,[(1,1,2)]),(3,[]),(3,[(2,1,2)]),(3,[(2,0,2)]),(2,[(2,2,3)]),(3,[(1,1,3)]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[(1,0,2)]),(0,[(2,2,1)]),(3,[(1,0,1)]),(2,[(1,0,3)]),(3,[(2,3,0)]),(3,[(0,0,3)]),(3,[(2,3,2),(2,0,2)]),(3,[(1,0,3),(2,4,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,5,7,9,10,11,13,15,19,24,25,26,27],[0,1,2,4,6,8,12,14,16,17,18,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 24 24 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2,5,4,3,6,8,36,27,29,7,17,25,33,31],[34,35,14,32,26,37,38,30,24,28,11,40,9,12,22,15],[10,44,43,49,48,53,16,59,13,39,23,19,56,54,20,57],[55,21,18,46,41,50,51,52,45,47,42,58]]
def s32_d_4 : List (List Nat) := [[w53,w242,w293,w346,w407],[w62,w242,w346,w385,w407],[w91,w110,w242,w407,w464],[w99,w108,w242,w293,w474],[w105,w242,w346,w407,w464],[w110,w242,w385,w407,w464],[w154,w242,w346,w407,w464],[w165,w242,w346,w385,w464],[w242,w248,w346,w407,w464],[w242,w293,w346,w407,w480],[w242,w326,w346,w452,w464],[w242,w327,w346,w452,w464],[w242,w346,w380,w407,w464],[w242,w346,w385,w407,w492],[w242,w346,w385,w433,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0x1b]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 15 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w62,w242,w293,w346,w407],[w64,w242,w293,w346,w407],[w64,w242,w293,w346,w452],[w69,w242,w346,w385,w407,w464],[w80,w242,w346,w385,w407,w464],[w99,w108,w242,w293,w464],[w99,w242,w293,w346,w407,w474],[w102,w218,w242,w346,w407,w464],[w106,w242,w293,w346,w407,w464],[w108,w115,w242,w293,w346,w464],[w108,w242,w293,w310,w346,w464],[w108,w242,w293,w346,w445,w464],[w108,w242,w293,w452,w464],[w110,w242,w293,w346,w407,w464],[w110,w242,w293,w407,w464],[w111,w242,w293,w346,w407,w464],[w115,w242,w293,w346,w452,w464],[w129,w242,w346,w407,w464],[w153,w242,w346,w385,w407,w464],[w155,w242,w293,w346,w452,w464],[w155,w242,w346,w385,w407,w464],[w158,w242,w293,w346,w452,w464],[w216,w242,w293,w346,w407,w464],[w216,w242,w346,w385,w407,w464],[w218,w242,w293,w346,w452,w464],[w218,w242,w346,w385,w407,w464],[w225,w242,w293,w346,w407,w464],[w227,w242,w293,w346,w407,w464],[w227,w242,w293,w346,w452,w464],[w242,w293,w331,w346,w452,w464],[w242,w293,w346,w359,w407,w464],[w242,w293,w346,w374,w407,w464],[w242,w293,w346,w407,w474],[w242,w326,w346,w407,w464],[w242,w346,w378,w385,w407,w464],[w242,w346,w385,w407,w437,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 15) (nx := s32_x_4) (decHints s32_P 105 [0xe2c661e2c660222b,0x963c0e03c9110020,0x42200110363b148b,0xfc0e0209b5022a03,0x217ab0235231155,0x2340cb325b34bbb3,0xd1043db660026b02,0x738a105beb3001e0,0x2b]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
set_option maxHeartbeats 0 in
theorem s32_n_5 : 36 = s32_d_5.length := by decide +kernel
def s32_d_6 : List (List Nat) := [[w69,w242,w293,w346,w407,w464],[w99,w242,w293,w346,w407,w464],[w102,w242,w346,w407,w464],[w108,w242,w293,w346,w407,w464],[w108,w242,w293,w346,w464],[w115,w242,w293,w346,w407,w464],[w126,w242,w293,w346,w407,w464],[w155,w242,w293,w346,w407,w464],[w218,w242,w293,w346,w407,w464],[w242,w293,w331,w346,w407,w464],[w242,w293,w346,w376,w407,w464],[w242,w293,w346,w385,w407,w464],[w242,w293,w346,w407,w437,w464],[w242,w293,w346,w407,w445,w464],[w242,w293,w346,w407,w452,w464],[w242,w293,w346,w452,w464],[w242,w346,w385,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 36) (nx := s32_x_5) (decHints s32_P 377 [0xe01e4c0e0202e200,0xe53341102294c2,0x11efb1dfbcb6022,0x413e4a02e1fbfb10,0xe11e5c5224b1e17e,0xe00e2332e01e5c7,0x1b6b0113e00e0b,0xb05b2e01e0b11801,0xe103b01b1e0b1811,0xe55e0b3e11e0b1a1,0x32e5353022013511,0x2332e03b0c43344,0x3e230e0220200e2,0xe00e3d0e0152d4e5,0x34d32e07c0e56c1,0xe00e6d0e0105d044,0x100435e509c4b8c1,0x110ac1e7d2e08b0,0x1e011011e511bc2e,0xe455338d43341ebc,0x11441e734340e11,0x2e5cc7b4e01e7022,0xab00101029d1e54,0x7bdb7b00e7b0e0bb,0xcdc4e23035ad5500,0xc1edc44ec3316b2d,0x15e211022bd7c229,0x62b625e61100801e,0x6dd22cd1e120cac2,0xe18110e62e23e11e,0xfd33ed1e169b1e61,0x7e10e41e76c9cc8c,0x5e73eb300f]) s32_cfg (s32_l_5) s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 17 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 17) (nx := s32_x_6) (decHints s32_P 36 [0xdb88b12b5b14a3b4,0x419b40c6b11e1c4b,0x1ecbb10e1c4cb4ab,0x4e1c1eb9]) s32_cfg (s32_l_6) s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 1 = s32_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 12154837912427341998
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s33_B s26_B s26_L (by decide +kernel)
def s33_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s33_s_0
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,7,10,6,11,12,9,5,3,8,2,4,14,15,13]]
def s33_d_3 : List (List Nat) := [[w73,w126,w242,w346],[w76,w242,w293,w346],[w106,w242,w293,w407],[w111,w242,w293,w407],[w176,w242,w293,w346],[w196,w242,w346,w407],[w242,w279,w346,w407],[w242,w293,w322,w346],[w242,w293,w346,w429],[w242,w293,w349,w407],[w242,w293,w359,w407],[w242,w293,w366,w407],[w242,w293,w383,w407],[w242,w302,w346,w407],[w242,w317,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 15 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w69,w242,w293,w346,w407],[w73,w242,w293,w346,w407],[w115,w242,w293,w346,w407],[w126,w242,w293,w346,w407],[w142,w242,w293,w346,w407],[w155,w242,w293,w346,w407],[w185,w242,w293,w346,w407],[w218,w242,w293,w346,w407],[w242,w275,w293,w346,w407],[w242,w293,w331,w346,w407],[w242,w293,w346,w407,w437],[w242,w293,w346,w407,w445]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 15) (nx := s33_x_3) (decHints s33_P 22 [0x87060543b110322b,0x1b00ba9004b]) s33_cfg (s33_l_3) s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 12 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w242,w293,w346,w407]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 12) (nx := s33_x_4) (decHints s33_P 18 [0x673e0415a1e08932,0x3e01b0b]) s33_cfg (s33_l_4) s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 1 = s33_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 4407589929461934
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3,4],true) := mkSlice (w := 1) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s34_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (2459565876494606882,3,[2,3,4],true) := mkSlice (w := 1) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s34_B s16_B s16_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],true),(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(281470681808895,6,[0,1,2,3],false),(2459565876494606882,3,[2,3,4],true),(14355442858917939,3,[0,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
  · exact s34_s_3
  · exact s34_s_4
  · exact s34_s_5
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(0,[]),(2,[]),(3,[]),(2,[(2,2,0)]),(3,[(2,3,0)]),(2,[(2,0,2)]),(2,[(2,0,2),(1,1,4)]),(2,[(1,1,2)]),(3,[(2,0,3)]),(2,[(1,0,2)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(1,[]),(2,[(2,2,1)]),(3,[(2,3,1)]),(3,[(1,1,3)]),(3,[(1,0,3)]),(2,[(0,0,2)]),(3,[(0,0,3)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(3,[(2,3,0),(1,1,4)]),(2,[(2,2,0),(1,1,4)]),(2,[(2,2,0),(1,3,4)]),(3,[(2,0,3),(1,1,4)]),(3,[(2,3,0),(1,2,4)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,7,11,13,15,16,17,18,19],[0,4,6,8,9,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 28 28 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,2,1,8,14,6,28,5,7,23,24,29,10,12,21,32],[15,16,33,19,20,22,13,18,17,3,4,25,27,26,30,35],[34,31,11,9,38,39,37,36]]
def s34_d_4 : List (List Nat) := [[w242,w346,w407,w493,w508],[w242,w359,w387,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0xa9]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w68,w242,w293,w346,w407,w464],[w69,w242,w279,w346,w407,w464],[w69,w242,w302,w346,w407,w464],[w76,w242,w293,w346,w407,w464],[w115,w242,w346,w407,w445,w464],[w126,w242,w331,w346,w407,w464],[w195,w242,w293,w346,w407,w464],[w242,w293,w302,w346,w407,w464],[w242,w293,w346,w407,w493],[w242,w293,w359,w407,w464],[w242,w302,w346,w407,w464],[w242,w317,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 2) (nx := s34_x_4) (decHints s34_P 42 [0x60c0c51003313033,0xc1c00b1c0e10c0c0,0x9332c2c332c2c071,0xaa99aa9]) s34_cfg (s34_l_4) s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 12 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w69,w242,w293,w346,w407,w464],[w115,w242,w293,w346,w407,w464],[w126,w242,w293,w346,w407,w464],[w155,w242,w293,w346,w407,w464],[w218,w242,w293,w346,w407,w464],[w242,w293,w331,w346,w407,w464],[w242,w293,w346,w407,w437,w464],[w242,w293,w346,w407,w445,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 12) (nx := s34_x_5) (decHints s34_P 180 [0xe8400b69c4c3c0e0,0x81b1b01101e1b111,0x201e2b1e2881b1b8,0xb2b2b3b2e21e3b26,0x5c1102b2b3b3b24,0x7b0e6b0e00e5b0e,0xb6b6b1e05b5b6b6b,0xc71140e2ac2e25b5,0xe11e5cc51e01e7b,0x8b2e080775577550,0xb9b0e010e9b0e00e,0x4e28b8b9b9b8b8b9,0xbabab7b2bbbb22ab,0xbbbb1eab16c101eb,0xcb1e27c7ccb2e101,0x4b01ecb183e7ccb,0xdb3e08c8cdbdb161,0xedb0e03e8cdb]) s34_cfg (s34_l_5) s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 8 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 8) (nx := s34_x_6) (decHints s34_P 25 [0xc65c4b1eeb40b7b4,0x43c44c43eeb3efb6,0x1efb7eeb2efb]) s34_cfg (s34_l_6) s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 1 = s34_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 12154844483727306408
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s35_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s35_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s35_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s35_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s35_B s6_B s6_L (by decide +kernel)
def s35_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,6,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[1,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
  · exact s35_s_3
  · exact s35_s_4
  · exact s35_s_5
  · exact s35_s_6
  · exact s35_s_7
  · exact s35_s_8
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(1,[]),(0,[]),(2,[]),(6,[]),(5,[]),(3,[]),(4,[]),(4,[(2,1,0)]),(4,[(2,0,1)]),(2,[(1,0,1)]),(3,[(2,1,0)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(3,[(0,0,1)]),(4,[(0,0,1)]),(3,[(1,0,1),(2,4,2)]),(4,[(1,0,1),(2,4,2)]),(3,[(0,0,1),(1,2,4)]),(4,[(0,0,1),(1,2,4)]),(2,[(0,0,1)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,7,9,10,11,13,15,17,18,19,21,23,27,29,31],[0,1,2,4,6,8,12,14,16,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 23 23 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,0,3,6,5,7,2,8,10,13,9,12,4,18,19,20],[21,24,16,17,23,14,15,22,11,25,26]]
def s35_d_6 : List (List Nat) := [[w106,w242,w293,w407,w464],[w242,w293,w366,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 18 [0x3b2b3b2b5e612fe0,0xb5b4b9e15e206fe1,0x5b4]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 2 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w115,w242,w293,w346,w407,w464],[w142,w242,w293,w346,w407,w464],[w185,w242,w293,w346,w407,w464],[w242,w293,w331,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 2) (nx := s35_x_6) (decHints s35_P 136 [0xe1990e85e11e62e1,0x600fe123e130e140,0x1e22e089899e15e,0xe040e00b0b0ea5e,0x9e05e200fe023e03,0x16b12e22e1a0ba0b,0xe1551e1771e1cb2e,0xfe12e200331e1441,0x8b7b8b7b9e15e200,0x7e6003e6ce03e600,0x1e0551e09b002edb,0xbbe0441e0331e077,0xbbabbba]) s35_cfg (s35_l_6) s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 4 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w242,w293,w346,w407,w464]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 4) (nx := s35_x_7) (decHints s35_P 30 [0x57751e1b6b9bfbeb,0x344357753e1b3443,0x74459e1b]) s35_cfg (s35_l_7) s35_n_7 rfl (by decide +kernel)
def s35_x_8 := toC16 s35_d_8
theorem s35_n_8 : 1 = s35_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def stop_T : Nat := 4238654514835112
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,10,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (723401728380766730,6,[1,3,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14355442858917939,5,[0,2,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (56294136361779,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,2,3,4],false) := mkSlice (w := 34) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,1,4,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,1,3,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (72340172838076673,4,[3,4,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1229782937960972288,4,[2,3,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131751843889152,4,[2,3,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2459565875921944576,4,[2,3,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (730144440490,3,[1,2,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4,5],false),(3689348814741910323,8,[0,2,3,4,5],false),(14757395258967641292,7,[0,2,3,4,5],false),(1085102592571150095,10,[0,1,3,4,5],false),(71777214294589695,8,[0,1,2,4,5],false),(18374966859414961920,8,[0,1,2,4,5],false),(281470681808895,8,[0,1,2,3,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(4294967295,9,[0,1,2,3,4],false),(2459565876494606882,6,[2,3,4,5],false),(723401728380766730,6,[1,3,4,5],false),(868082074056920076,6,[0,3,4,5],false),(14355442858917939,5,[0,2,4,5],false),(3674993371882992384,5,[0,2,4,5],false),(56294136361779,5,[0,2,3,5],false),(3689292520605548544,5,[0,2,3,5],false),(14757395255531667456,5,[0,2,3,4],false),(1080880403494997760,6,[0,1,4,5],false),(1085086035472220160,6,[0,1,3,5],false),(252645135,7,[0,1,3,4],false),(1085102592318504960,5,[0,1,3,4],false),(16711935,6,[0,1,2,4],false),(4278255360,6,[0,1,2,4],false),(65535,6,[0,1,2,3],false),(4294901760,6,[0,1,2,3],false),(72340172838076673,4,[3,4,5],false),(1229782937960972288,4,[2,3,4],false),(1145324612,4,[2,3,4],false),(4919131751843889152,4,[2,3,4],false),(572662306,4,[2,3,4],false),(2459565875921944576,4,[2,3,4],false),(84215045,4,[1,3,4],false),(168430090,4,[1,3,4],false),(730144440490,3,[1,2,5],false),(50529027,4,[0,3,4],false),(202116108,4,[0,3,4],false),(868082073854803968,4,[0,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(25,[]),(26,[]),(27,[]),(24,[]),(29,[]),(22,[]),(23,[]),(9,[]),(12,[]),(13,[]),(21,[]),(34,[]),(31,[]),(32,[]),(30,[]),(20,[]),(15,[]),(2,[]),(0,[]),(28,[]),(14,[]),(1,[]),(4,[]),(5,[]),(33,[]),(7,[]),(6,[]),(22,[(0,0,1)]),(16,[]),(35,[]),(0,[(2,2,3)]),(0,[(0,2,3)]),(21,[(0,0,1)]),(0,[(2,3,2)]),(0,[(1,2,3)]),(12,[(2,0,3)]),(0,[(1,2,3),(0,2,3)]),(8,[(0,0,1)]),(17,[(0,0,1)]),(7,[(2,0,1)]),(4,[(1,0,1)]),(8,[]),(5,[(1,0,1)]),(6,[(2,0,1)]),(4,[(1,1,3)]),(6,[(0,0,1)]),(4,[(0,0,3)]),(4,[(2,0,1)]),(1,[(2,0,4)]),(4,[(2,3,1)]),(11,[(1,0,1)]),(2,[(1,2,3)]),(2,[(0,2,3)]),(11,[(2,1,0)]),(2,[(2,3,2)]),(2,[(2,2,3)]),(4,[(2,0,3)]),(11,[(2,2,0)]),(3,[(2,0,1)]),(5,[(1,1,3)]),(5,[(2,3,1)]),(5,[(2,0,1)]),(5,[(0,0,3)]),(11,[(1,0,2)]),(2,[(1,2,3),(0,2,3)]),(5,[(2,0,3)]),(9,[(0,1,2)]),(3,[(2,1,0),(1,4,5)]),(18,[(0,0,1)]),(4,[(1,0,3)]),(9,[(1,1,2)]),(6,[(2,3,1)]),(1,[(0,2,3)]),(1,[(2,0,4),(2,3,2)]),(3,[(2,3,2),(2,0,1)]),(3,[(2,2,3),(2,0,1)]),(3,[(1,2,3),(2,0,1)]),(3,[(0,2,3),(2,0,1)]),(6,[(1,1,3)]),(9,[(2,2,1)]),(3,[(0,2,3),(2,1,0),(1,4,6)]),(3,[(0,2,3),(2,0,4)]),(9,[(2,1,2)]),(3,[(2,1,0),(1,4,5),(2,2,3)]),(3,[(1,2,3),(2,1,0),(1,4,6)]),(3,[(1,1,3),(2,0,4)]),(3,[(2,2,3),(2,0,4)]),(3,[(1,2,3),(2,0,4)]),(36,[(1,0,1)]),(6,[(1,0,1)]),(13,[(2,0,3)]),(3,[(0,2,3),(1,1,4)]),(3,[(0,2,3),(1,0,4)]),(3,[(2,3,1),(2,0,4)]),(8,[(1,0,1)]),(3,[(1,0,2),(1,3,4)]),(3,[(1,0,3),(1,2,4)]),(3,[(2,3,2),(2,0,4)]),(3,[(1,1,4),(2,2,3)]),(3,[(0,2,3),(1,2,3),(2,0,1)]),(3,[(1,0,1),(1,2,3)]),(3,[(1,0,3),(1,1,4)]),(3,[(1,0,2),(1,1,3)]),(3,[(1,1,2),(1,0,3)]),(3,[(2,1,0),(1,4,5),(2,3,2)]),(3,[(1,0,1),(2,3,2)]),(3,[(1,0,4),(2,2,3)]),(3,[(1,2,3),(1,1,4)]),(3,[(1,2,3),(1,0,4)]),(36,[(1,0,2)]),(8,[(2,0,1)]),(3,[(1,1,2),(1,3,4)]),(3,[(1,1,3),(1,2,4)]),(3,[(0,2,3),(2,1,4)]),(3,[(1,0,1),(0,2,3)]),(3,[(0,2,3),(0,0,1)]),(4,[(1,0,1),(2,5,4)]),(3,[(0,2,3),(1,2,3),(2,0,4)]),(9,[(1,1,2),(0,1,2)]),(3,[(2,2,1),(2,0,4)]),(3,[(2,0,4)]),(8,[(2,1,0)]),(3,[(1,0,2),(2,3,4)]),(3,[(1,3,4),(2,1,2)]),(3,[(1,3,4),(0,1,2)]),(3,[(1,3,4),(2,2,0)]),(3,[(1,3,4),(0,0,2)]),(3,[(1,3,4),(2,1,0)]),(3,[(1,3,4),(2,0,1)]),(3,[(1,3,4),(0,0,1)]),(3,[(1,0,3),(2,2,4)]),(3,[(1,2,4),(2,3,0)]),(3,[(1,2,4),(2,0,1)]),(3,[(1,1,4),(2,3,2)]),(3,[(1,0,1),(2,2,3)]),(3,[(1,1,4),(2,3,0)]),(3,[(1,0,2),(2,3,1)]),(3,[(1,1,3),(2,2,0)]),(3,[(1,0,3),(2,2,1)]),(3,[(1,1,2),(2,3,0)]),(3,[(1,1,2),(0,0,3)]),(7,[(2,3,1)]),(7,[(1,0,1)]),(3,[(1,0,4),(2,3,2)]),(8,[(2,4,3),(2,0,1)]),(3,[(2,2,3),(2,1,4)]),(3,[(0,0,1),(2,2,3)]),(3,[(1,2,3),(2,1,4)]),(3,[(1,1,2),(2,0,4)]),(3,[(0,2,3),(1,2,3),(2,1,0),(1,4,7)]),(3,[(1,3,4)]),(3,[(1,1,4)]),(3,[(1,1,3)]),(3,[(0,0,1),(2,0,4)]),(3,[(1,0,4)]),(3,[(2,0,3)]),(3,[(0,0,3)]),(3,[(2,0,2)]),(3,[(1,1,2),(2,3,4)]),(3,[(1,3,4),(2,2,1)]),(3,[(1,1,3),(2,2,4)]),(3,[(2,3,0),(2,2,4)]),(3,[(1,2,4),(2,3,1)]),(3,[(1,2,3),(0,0,1)]),(3,[(1,1,4),(2,2,0)]),(3,[(1,0,2),(1,1,4)]),(7,[(0,0,3)]),(3,[(1,1,3),(1,0,4)]),(3,[(1,1,3),(2,0,2)]),(3,[(1,1,3),(0,0,2)]),(3,[(1,1,2),(2,0,3)]),(12,[(1,0,3)]),(3,[(2,1,3)]),(3,[(2,1,2)]),(3,[(0,0,2)]),(3,[(0,0,1)]),(3,[(2,1,2),(2,3,4)]),(3,[(0,1,2),(2,3,4)]),(3,[(2,2,0),(2,3,4)]),(3,[(0,0,2),(2,3,4)]),(3,[(2,1,0),(2,3,4)]),(3,[(2,0,1),(2,3,4)]),(3,[(1,0,1),(2,3,4)]),(3,[(0,0,1),(2,3,4)]),(3,[(2,0,3),(2,2,4)]),(3,[(0,0,3),(2,2,4)]),(3,[(2,0,1),(2,2,4)]),(3,[(1,0,1),(2,2,4)]),(3,[(0,2,3),(2,1,0)]),(3,[(1,1,3),(1,1,4)]),(3,[(2,2,0),(2,3,1)]),(3,[(2,1,3),(1,4,5)]),(3,[(2,3,0),(2,2,1)]),(3,[(2,1,2),(1,4,5)]),(3,[(2,3,0),(1,4,5)]),(3,[(2,0,3),(1,4,5)]),(3,[(2,0,1),(1,4,5)]),(3,[(0,2,3),(1,2,3),(1,1,4)]),(3,[(0,2,3),(1,2,3),(1,0,4)]),(3,[(0,2,3)]),(3,[(1,0,3)]),(3,[(1,0,2)]),(3,[(1,3,4),(2,0,2)]),(3,[(1,2,4),(2,0,3)]),(3,[(1,2,4),(0,0,3)]),(3,[(2,3,2),(2,1,4)]),(3,[(0,0,1),(2,3,2)]),(3,[(1,2,3),(2,5,4)]),(8,[(0,3,4),(2,0,1)]),(3,[(1,1,4),(2,0,3)]),(3,[(1,1,4),(0,0,3)]),(3,[(1,1,4),(2,0,2)]),(3,[(1,0,4),(2,3,1)]),(3,[(2,0,4),(1,0,3)]),(3,[(2,3,4)]),(3,[(2,1,4)]),(3,[(2,3,1)]),(3,[(2,2,1)]),(3,[(1,0,1)]),(3,[(2,2,1),(2,3,4)]),(3,[(2,3,1),(2,2,4)]),(3,[(2,1,3),(2,2,4)]),(3,[(0,1,3),(2,2,4)]),(3,[(2,1,0),(2,2,4)]),(3,[(0,0,1),(2,2,4)]),(3,[(1,2,4),(2,1,3)]),(3,[(1,2,4),(0,1,3)]),(3,[(1,2,4),(2,1,0)]),(3,[(1,2,4),(0,0,1)]),(3,[(2,1,0),(2,2,3)]),(3,[(1,2,3),(2,1,0)]),(8,[(1,3,4),(2,0,1)]),(3,[(2,3,1),(2,0,2)]),(3,[(0,0,2),(2,3,1)]),(3,[(2,3,1),(1,4,5)]),(3,[(0,1,3),(1,4,5)]),(3,[(2,2,1),(2,0,3)]),(3,[(0,0,3),(2,2,1)]),(3,[(1,0,4),(2,0,3)]),(3,[(1,0,4),(2,0,2)]),(3,[(1,0,4),(0,0,1)]),(3,[(0,0,3),(1,4,5)]),(3,[(2,2,0),(1,4,5)]),(3,[(0,0,1),(1,4,5)]),(3,[(2,0,4),(1,0,3),(1,1,4)]),(3,[(2,2,4)]),(3,[(1,2,4)]),(3,[(2,2,3)]),(3,[(1,2,3)]),(3,[(0,1,3)]),(3,[(1,1,2)]),(3,[(2,3,0)]),(6,[(1,0,3)]),(3,[(0,2,3),(1,4,5)]),(3,[(0,2,3),(1,1,5)]),(3,[(1,1,4),(0,0,2)]),(3,[(1,0,4),(2,2,1)]),(3,[(1,1,2),(1,0,4)]),(3,[(0,1,2),(1,4,5)]),(3,[(1,0,1),(2,5,4)]),(3,[(0,2,3),(1,2,3),(2,1,4)]),(3,[(1,0,1),(0,2,3),(1,2,3)]),(3,[(0,2,3),(1,2,3),(0,0,1)]),(3,[(2,0,4),(1,1,3),(1,1,4)]),(3,[(2,2,0)]),(3,[(2,0,2),(2,3,4)]),(3,[(1,3,4),(2,5,1)]),(7,[(1,1,3)]),(8,[(2,3,4),(2,0,1)]),(3,[(2,2,3),(1,4,5)]),(3,[(1,1,3),(2,1,4)]),(3,[(1,1,4),(2,1,3)]),(3,[(1,1,4),(2,1,2)]),(3,[(1,1,2),(1,1,4)]),(3,[(1,1,4),(2,0,1)]),(3,[(1,1,4),(0,0,1)]),(3,[(1,1,3),(2,5,4)]),(3,[(2,2,1),(1,4,5)]),(3,[(2,0,4),(2,0,3)]),(3,[(2,0,4),(2,1,0)]),(3,[(1,0,3),(2,5,4)]),(3,[(0,0,2),(1,4,5)]),(3,[(0,1,2)]),(3,[(2,1,0)]),(3,[(2,3,4),(2,0,5)]),(3,[(1,3,4),(0,0,5)]),(4,[(2,3,0)]),(3,[(1,2,4),(0,0,5)]),(5,[(2,3,0)]),(3,[(2,1,0),(2,3,2)]),(3,[(2,3,2),(2,0,5)]),(3,[(1,2,3),(0,0,5)]),(3,[(1,1,4),(0,0,5)]),(3,[(2,0,4),(1,1,4)]),(3,[(2,3,1),(2,0,5)]),(3,[(1,1,3),(0,0,5)]),(3,[(2,0,2),(1,4,5)]),(27,[(1,0,1)]),(19,[]),(3,[(2,3,2)]),(3,[(0,1,3),(2,0,5)]),(7,[(2,3,0)]),(3,[(1,0,1),(1,3,4)]),(3,[(1,2,4),(2,5,1)]),(3,[(0,2,3),(2,0,5)]),(3,[(2,0,4),(1,0,2)]),(4,[(2,0,1),(1,4,5)]),(3,[(0,2,3),(1,1,5),(0,0,1)]),(3,[]),(3,[(0,1,2),(2,0,5)]),(3,[(2,3,2),(1,4,5)]),(3,[(2,2,3),(2,0,5)]),(3,[(2,1,4),(2,0,5)]),(3,[(1,1,4),(2,0,5)]),(7,[(2,0,3)]),(3,[(2,1,3),(2,0,5)]),(3,[(2,2,1),(2,0,5)]),(3,[(2,1,2),(2,0,5)]),(3,[(0,2,3),(1,2,3),(2,1,0)]),(3,[(2,0,4),(1,1,2),(1,1,4)]),(3,[(2,0,4),(1,0,2),(1,1,4)]),(4,[(0,0,1)]),(3,[(2,2,3),(1,1,5)]),(3,[(0,2,3),(1,2,3)]),(3,[(2,0,1),(2,1,4)]),(4,[(1,1,4),(2,0,5)]),(3,[(2,0,4),(1,1,4),(0,0,1)]),(27,[(1,0,2)]),(3,[(2,3,4),(1,1,5)]),(7,[(0,0,1)]),(3,[(1,2,3),(2,5,1)]),(3,[(1,1,2),(2,1,4)]),(3,[(1,1,2),(2,5,4)]),(3,[(2,0,4),(2,0,2)]),(3,[(2,0,3),(1,1,5)]),(3,[(0,0,3),(1,1,5)]),(3,[(2,0,2),(1,1,5)]),(3,[(1,0,2),(2,5,4)]),(4,[(1,1,4),(2,0,1)]),(4,[(2,0,4),(1,1,5)]),(8,[(1,3,4),(0,3,4),(2,0,1)]),(1,[(2,0,4),(1,2,3)]),(3,[(2,2,4),(2,0,5)]),(3,[(1,1,2),(0,0,5)]),(3,[(2,0,4),(1,1,5)]),(10,[(1,1,2)]),(5,[(1,0,3)]),(3,[(1,0,1),(1,2,4)]),(3,[(2,3,2),(1,1,5)]),(3,[(0,0,2),(1,1,5)]),(5,[(2,0,1),(1,4,5)]),(4,[(1,0,4),(2,5,1)]),(10,[(0,1,2)]),(10,[(2,2,1)]),(5,[(1,0,1),(2,5,4)]),(7,[(1,0,3)]),(3,[(2,2,4),(1,1,5)]),(3,[(0,0,1),(2,0,4),(2,2,3)]),(3,[(2,0,4),(1,2,3),(0,0,1)]),(3,[(2,0,4),(0,2,3),(0,0,1)]),(3,[(2,0,1),(1,4,5),(2,3,2)]),(3,[(1,2,3),(2,0,1),(1,4,6)]),(1,[(1,0,4),(0,2,3)]),(3,[(0,2,3),(2,0,1),(1,4,6)]),(3,[(0,0,1),(2,0,4),(2,3,2)]),(3,[(1,0,4),(2,5,1)]),(3,[(2,3,0),(1,1,5)]),(3,[(1,0,3),(2,5,1)]),(3,[(2,0,1),(1,4,5),(2,2,3)]),(3,[(1,2,3),(2,5,1),(0,0,1)]),(3,[(1,2,3),(1,0,1),(2,6,4)]),(3,[(0,2,3),(1,0,1),(2,6,4)]),(10,[(2,1,2)]),(3,[(1,2,3),(1,1,4),(2,0,6)]),(6,[(2,0,3)]),(3,[(2,2,0),(1,1,5)]),(1,[(1,0,4),(2,3,2)]),(3,[(2,3,2),(1,0,1),(2,6,4)]),(3,[(2,2,3),(1,1,5),(2,1,0)]),(3,[(2,2,3),(1,0,1),(2,6,4)]),(3,[(0,2,3),(0,0,1),(1,4,6)]),(6,[(0,0,1),(2,0,4),(1,1,4)]),(3,[(2,2,3),(1,1,5),(2,1,0),(1,4,7)]),(3,[(0,2,3),(1,1,4),(2,0,6)]),(3,[(2,0,4),(1,1,4),(2,3,2)]),(0,[(2,3,2),(1,0,5)]),(3,[(2,0,4),(1,1,4),(2,2,3)]),(3,[(2,1,0),(2,0,4),(2,2,3)]),(3,[(0,0,1),(1,4,5),(2,2,3)]),(0,[(2,2,3),(1,0,5)]),(3,[(2,0,4),(0,2,3),(1,2,3),(0,0,1)]),(3,[(1,2,3),(1,1,4),(0,0,6)]),(3,[(2,0,4),(1,2,3),(1,1,4)]),(3,[(2,0,4),(1,2,3),(2,1,0)]),(3,[(1,2,3),(0,0,1),(1,4,6)]),(3,[(2,0,4),(0,2,3),(1,1,4)]),(3,[(2,0,4),(0,2,3),(2,1,0)]),(3,[(1,1,4),(0,0,5),(2,3,2)]),(3,[(2,1,0),(2,0,4),(2,3,2)]),(3,[(1,0,4),(2,5,1),(2,3,2)]),(5,[(1,0,4),(2,5,1)]),(6,[(1,0,1),(2,5,4)]),(3,[(0,0,1),(1,4,5),(2,3,2)]),(3,[(2,1,4),(2,0,5),(2,2,3)]),(3,[(1,1,4),(0,0,5),(2,2,3)]),(3,[(1,0,4),(2,5,1),(2,2,3)]),(3,[(2,0,1),(1,2,3),(2,1,4)]),(3,[(1,2,3),(1,1,4),(2,0,1)]),(3,[(1,2,3),(1,1,4),(0,0,1)]),(3,[(2,0,4),(1,1,5),(1,2,3)]),(3,[(1,2,3),(1,0,4),(0,0,1)]),(3,[(0,2,3),(1,1,4),(0,0,6)]),(3,[(0,2,3),(1,1,4),(2,0,1)]),(3,[(1,0,2),(1,1,3),(1,1,4)]),(3,[(1,1,2),(1,0,3),(1,1,4)]),(3,[(2,0,4),(1,0,2),(1,1,3)]),(3,[(2,0,4),(1,1,2),(1,0,3)]),(13,[(1,1,2)]),(27,[(2,2,0)]),(3,[(0,2,3),(1,2,3),(2,0,1),(1,4,7)]),(3,[(2,0,4),(1,2,3),(1,1,4),(0,0,1)]),(3,[(2,0,4),(0,2,3),(1,1,4),(0,0,1)]),(3,[(1,0,2),(2,5,1)]),(3,[(2,0,1),(2,3,2),(2,1,4)]),(3,[(2,1,4),(2,0,5),(2,3,2)]),(3,[(2,3,2),(1,1,4),(2,0,6)]),(5,[(1,1,4),(2,0,5)]),(3,[(2,0,1),(1,1,4),(2,3,2)]),(5,[(2,0,1),(1,1,4)]),(3,[(0,0,1),(1,1,4),(2,3,2)]),(6,[(0,0,1),(2,0,4)]),(3,[(2,0,4),(1,1,5),(2,3,2)]),(5,[(2,0,4),(1,1,5)]),(3,[(2,3,2),(1,1,5),(2,1,0)]),(3,[(2,0,1),(2,2,3),(2,1,4)]),(3,[(2,2,3),(1,1,4),(2,0,6)]),(3,[(2,0,1),(1,1,4),(2,2,3)]),(3,[(0,0,1),(1,1,4),(2,2,3)]),(3,[(2,0,4),(1,1,5),(2,2,3)]),(3,[(0,0,1),(1,0,4),(2,2,3)]),(3,[(1,2,3),(2,1,4),(2,0,6)]),(3,[(2,0,1),(0,2,3),(2,1,4)]),(3,[(0,2,3),(2,1,4),(2,0,6)]),(3,[(0,2,3),(1,1,4),(0,0,1)]),(3,[(2,0,4),(1,1,5),(0,2,3)]),(3,[(0,2,3),(1,0,4),(0,0,1)]),(3,[(0,0,1),(2,0,4),(1,1,4),(2,3,2)]),(3,[(2,3,2),(1,1,5),(2,1,0),(1,4,7)]),(27,[(2,1,0)]),(3,[(0,0,1),(2,0,4),(1,1,4),(2,2,3)]),(3,[(0,2,3),(1,2,3),(1,0,1),(2,7,4)]),(5,[(0,0,1)]),(6,[(2,3,0)]),(3,[(0,0,1),(1,0,4),(2,3,2)]),(3,[(2,0,4),(0,2,3),(1,2,3),(1,1,4)]),(8,[(0,3,4),(1,3,4),(1,0,1)]),(3,[(2,0,4),(0,2,3),(1,2,3),(2,1,0)]),(3,[(0,2,3),(1,2,3),(0,0,1),(1,4,7)]),(12,[(1,1,2)]),(3,[(2,0,4),(1,0,2),(1,1,3),(1,1,4)]),(3,[(2,0,4),(1,1,2),(1,0,3),(1,1,4)]),(6,[(0,0,3)]),(8,[(2,4,3),(1,0,1)]),(6,[(2,0,4),(1,1,5)]),(6,[(0,0,1),(1,0,4)]),(3,[(0,2,3),(1,2,3),(1,1,4),(2,0,7)]),(5,[(2,0,3),(1,1,5)]),(4,[(0,0,3),(1,1,5)]),(3,[(0,2,3),(1,2,3),(1,1,4),(0,0,7)]),(8,[(0,3,4),(1,0,1)]),(6,[(2,0,1),(1,4,5)]),(8,[(1,3,4),(2,1,0)]),(8,[(1,3,4),(1,0,1)]),(1,[(1,0,4),(1,2,3)]),(0,[(0,2,3),(1,0,5)]),(3,[(2,0,1),(0,2,3),(1,2,3),(2,1,4)]),(3,[(0,2,3),(1,2,3),(2,1,4),(2,0,7)]),(3,[(0,2,3),(1,2,3),(1,1,4),(2,0,1)]),(3,[(0,2,3),(1,2,3),(1,1,4),(0,0,1)]),(3,[(2,0,4),(1,1,5),(0,2,3),(1,2,3)]),(3,[(0,2,3),(1,2,3),(1,0,4),(0,0,1)]),(12,[(2,2,1)]),(3,[(2,0,4),(0,2,3),(1,2,3),(1,1,4),(0,0,1)]),(11,[(2,0,3),(1,0,1)]),(6,[(1,1,4),(2,0,5)]),(6,[(2,0,1),(1,1,4)]),(8,[(0,3,4),(2,1,0)]),(13,[(1,0,3)]),(8,[(2,3,4),(1,0,1)]),(3,[(1,0,4),(2,5,1),(1,2,3)]),(3,[(1,0,4),(2,5,1),(0,2,3)]),(7,[(2,1,0)]),(6,[(1,1,4),(0,0,5)]),(6,[(2,1,0),(2,0,4)]),(6,[(1,0,4),(2,5,1)]),(4,[(1,1,3),(0,0,5)]),(6,[(1,1,3),(0,0,5)]),(10,[(2,2,1),(1,0,4)]),(10,[(2,1,2),(1,0,4)]),(0,[(0,2,3),(1,1,2)]),(11,[(2,0,3),(1,0,2)]),(1,[(1,2,3)]),(7,[(0,0,1),(2,0,4),(1,1,4)]),(1,[(2,3,2)]),(8,[(2,4,3),(2,1,0)]),(8,[(1,3,4),(0,0,1)]),(1,[(2,0,4),(0,2,3)]),(3,[(1,0,4),(2,5,1),(1,2,3),(0,2,3)]),(8,[(0,3,4),(0,0,1)]),(7,[(0,0,1),(1,0,4)]),(6,[(0,0,1),(1,1,2)]),(9,[(1,0,1)]),(10,[]),(8,[(2,3,4),(2,1,0)]),(7,[(0,0,1),(2,0,4)]),(8,[(1,3,4),(0,3,4),(2,1,0)]),(7,[(2,0,3),(1,1,5)]),(6,[(0,0,3),(1,1,5)]),(7,[(1,2,3),(2,1,0)]),(6,[(1,2,3),(0,0,1)]),(4,[(1,1,2),(0,0,5)]),(5,[(1,1,3),(1,1,4)]),(5,[(1,0,3),(1,1,4)]),(5,[(2,0,4),(1,1,3)]),(0,[(1,0,1),(1,3,5)]),(9,[(2,1,0)]),(5,[(2,0,4),(1,0,3)]),(0,[(1,0,1),(1,2,5)]),(5,[(2,0,4),(1,1,3),(1,1,4)]),(5,[(2,0,4),(1,0,3),(1,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,5,7,9,10,11,13,15,17,18,19,21,23,27,29,31,35,40,41,42,43,48,49,50,51],[0,1,2,4,6,8,12,14,16,20,22,24,25,26,28,30,32,33,34,36,37,38,39,44,45,46,47,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 530 530 (Nat.pow 2 39 - 1) 25 39 (Nat.pow 2 39) (mkRep 39 25) (Nat.pow 2 975 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,8,5,7,6,9,10,17,16,18,24,21],[27,14,22,25,23,20,32,26,37,15,35,28,12,13,38,11],[30,33,31,34,19,36,51,52,39,55,54,64,41,43,58,45],[40,48,42,73,47,44,535,53,29,46,116,57,121,49,530,531],[537,541,50,56,78,534,539,545,63,171,533,538,542,544,552,553],[66,231,208,144,298,556,536,540,90,543,546,555,558,68,306,70],[71,110,89,61,532,561,547,554,557,559,550,548,118,325,338,339],[268,62,549,551,560,574,608,609,340,576,575,596,567,566,565,564],[595,82,79,94,381,580,563,568,584,587,586,589,588,598,599,590],[607,573,577,572,401,65,60,166,389,385,562,88,109,569,583,585],[351,600,601,570,603,605,604,571,591,627,610,653,252,579,581,618],[619,341,597,602,430,613,297,593,623,632,612,582,633,624,628,634],[651,652,463,637,141,642,654,301,314,142,474,594,622,631,606,464],[616,614,629,617,578,635,630,636,362,72,669,470,688,689,691,690],[288,670,69,59,267,153,93,75,74,458,417,620,327,376,621,611],[625,615,626,692,694,701,693,484,680,357,364,706,681,485,83,707],[104,709,99,638,374,668,643,645,644,647,646]]
def stop_d_4 : List (List Nat) := [[w18,w113,w367,w407,w464],[w18,w113,w368,w407,w464],[w67,w242,w385,w451,w519],[w96,w242,w451,w456,w519],[w242,w293,w449,w516,w519],[w242,w293,w450,w517,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w18,w108,w198,w346,w464,w547],[w18,w112,w193,w346,w407,w547],[w18,w113,w193,w346,w407,w464],[w18,w113,w198,w346,w407,w464],[w18,w113,w346,w407,w425,w464],[w18,w193,w346,w407,w464,w549],[w18,w193,w346,w452,w464,w547],[w18,w198,w346,w407,w464,w549],[w18,w198,w346,w407,w510,w547],[w18,w346,w367,w407,w464,w547],[w18,w346,w368,w407,w464,w547],[w18,w346,w407,w425,w464,w549],[w18,w346,w407,w425,w510,w547],[w18,w346,w407,w453,w464,w547],[w18,w346,w425,w452,w464,w547],[w30,w193,w346,w407,w464,w544],[w30,w198,w346,w407,w464,w544],[w30,w346,w407,w425,w464,w544],[w67,w242,w293,w346,w451,w519],[w96,w242,w293,w451,w519],[w99,w181,w242,w293,w451,w519],[w113,w242,w367,w407,w464,w519],[w113,w242,w368,w407,w464,w519],[w181,w242,w293,w451,w519,w548],[w181,w242,w346,w451,w456,w519],[w181,w242,w385,w451,w519],[w242,w292,w346,w390,w518,w519],[w242,w293,w346,w388,w516,w519],[w242,w293,w346,w389,w517,w519],[w242,w293,w404,w450,w464,w519],[w242,w293,w407,w449,w459,w519],[w242,w294,w347,w390,w518,w519],[w242,w385,w425,w452,w510,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 18 [0xfeaf40f30f40f30f,0x40f30f1e1dff0f92,0xdbda0f92ffaf5f0f,0xa0fb]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 33 = stop_d_5.length := by decide +kernel
def stop_d_6 : List (List Nat) := [[w3,w242,w291,w346,w390,w518,w519],[w6,w242,w294,w346,w390,w518,w519],[w18,w108,w198,w293,w346,w464,w519],[w18,w112,w193,w293,w346,w407,w519],[w18,w115,w242,w346,w390,w518,w547],[w18,w160,w293,w346,w390,w518,w547],[w18,w181,w242,w293,w346,w390,w519],[w18,w185,w242,w346,w390,w518,w547],[w18,w185,w294,w346,w390,w518,w519],[w18,w185,w346,w390,w518,w547],[w18,w193,w242,w346,w407,w464,w547],[w18,w193,w293,w346,w407,w464,w548],[w18,w193,w293,w346,w452,w464,w519],[w18,w193,w294,w346,w407,w464,w519],[w18,w193,w346,w385,w407,w464,w519],[w18,w193,w346,w407,w464,w547],[w18,w198,w242,w346,w407,w464,w547],[w18,w198,w293,w346,w407,w464,w548],[w18,w198,w293,w346,w407,w510,w519],[w18,w198,w294,w346,w407,w464,w519],[w18,w198,w346,w385,w407,w464,w519],[w18,w198,w346,w407,w464,w547],[w18,w239,w293,w346,w390,w518,w547],[w18,w242,w291,w346,w390,w518,w547],[w18,w242,w293,w346,w390,w513,w519],[w18,w242,w293,w346,w390,w518,w534],[w18,w242,w293,w346,w391,w518,w519],[w18,w242,w293,w347,w390,w518,w519],[w18,w242,w294,w346,w390,w518,w547],[w18,w242,w346,w407,w425,w464,w547],[w18,w293,w346,w367,w407,w464,w519],[w18,w293,w346,w368,w407,w464,w519],[w18,w293,w346,w407,w425,w464,w548],[w18,w293,w346,w407,w425,w510,w519],[w18,w293,w346,w407,w453,w464,w519],[w18,w293,w346,w425,w452,w464,w519],[w18,w346,w385,w407,w425,w464,w519],[w18,w346,w407,w425,w464,w547],[w18,w346,w407,w434,w464,w547],[w18,w346,w407,w441,w464,w547],[w30,w193,w242,w346,w407,w464,w519],[w30,w198,w242,w346,w407,w464,w519],[w30,w242,w346,w407,w425,w464,w519],[w56,w242,w293,w346,w404,w464,w519],[w57,w242,w292,w346,w407,w464,w519],[w57,w242,w294,w347,w407,w464,w519],[w58,w242,w294,w346,w407,w464,w519],[w59,w242,w293,w346,w407,w459,w519],[w81,w242,w293,w346,w407,w459,w519],[w82,w242,w292,w346,w407,w464,w519],[w82,w242,w294,w347,w407,w464,w519],[w83,w242,w294,w346,w407,w464,w519],[w84,w242,w293,w346,w404,w464,w519],[w96,w242,w293,w346,w390,w519],[w99,w181,w242,w293,w346,w390,w519],[w99,w242,w293,w407,w453,w464,w519],[w108,w198,w242,w346,w464,w519,w547],[w108,w198,w293,w346,w464,w519,w544],[w112,w193,w242,w346,w407,w519,w547],[w112,w193,w293,w346,w407,w519,w544],[w113,w193,w242,w346,w407,w464,w519],[w113,w198,w242,w346,w407,w464,w519],[w113,w242,w346,w407,w425,w464,w519],[w181,w242,w293,w346,w390,w519,w548],[w181,w242,w293,w346,w451,w519],[w181,w242,w346,w385,w390,w519],[w185,w242,w294,w346,w390,w518,w519],[w193,w242,w294,w346,w407,w464,w519],[w193,w242,w346,w407,w464,w519,w549],[w193,w242,w346,w452,w464,w519,w547],[w193,w293,w346,w452,w464,w519,w544],[w193,w346,w385,w407,w464,w519,w544],[w198,w242,w294,w346,w407,w464,w519],[w198,w242,w346,w407,w464,w519,w549],[w198,w242,w346,w407,w510,w519,w547],[w198,w293,w346,w407,w510,w519,w544],[w198,w346,w385,w407,w464,w519,w544],[w209,w242,w293,w407,w453,w464,w519],[w242,w292,w346,w390,w407,w464,w519],[w242,w292,w346,w407,w464,w518,w519],[w242,w293,w346,w388,w407,w459,w519],[w242,w293,w346,w389,w404,w464,w519],[w242,w293,w346,w404,w464,w517,w519],[w242,w293,w346,w407,w426,w464,w519],[w242,w293,w346,w407,w453,w510,w519],[w242,w293,w346,w407,w459,w516,w519],[w242,w293,w346,w425,w452,w510,w519],[w242,w293,w346,w452,w453,w464,w519],[w242,w294,w347,w390,w407,w464,w519],[w242,w294,w347,w407,w464,w518,w519],[w242,w295,w346,w407,w425,w464,w519],[w242,w321,w346,w407,w425,w464,w519],[w242,w346,w367,w407,w464,w519,w547],[w242,w346,w368,w407,w464,w519,w547],[w242,w346,w385,w407,w425,w510,w519],[w242,w346,w385,w407,w453,w464,w519],[w242,w346,w385,w425,w452,w464,w519],[w242,w346,w407,w425,w464,w519,w549],[w242,w346,w407,w425,w510,w519,w547],[w242,w346,w407,w453,w464,w519,w547],[w242,w346,w425,w452,w464,w519,w547],[w293,w346,w367,w407,w464,w519,w544],[w293,w346,w368,w407,w464,w519,w544],[w293,w346,w407,w425,w510,w519,w544],[w293,w346,w407,w453,w464,w519,w544],[w293,w346,w425,w452,w464,w519,w544],[w346,w385,w407,w425,w464,w519,w544]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 33) (nx := stop_x_5) (decHints stop_P 222 [0x540f30fa2fa1fa1f,0xacac333b3b350e5b,0xe30efb2e1df2e1df,0xe2e1df302dffbfb0,0xb055b5bbbbb5bbb3,0xfd5f33bd3bb1fbd3,0xb1f44330efbb0fd5,0xf92fbd40f6f1dfbb,0x50f3b056f1df6f1d,0xe5fe5f4450f3b01f,0xf5b44000ed1fc1f,0x94ff0f50f94f01f3,0xfb0f035a2f335b5b,0xf21fe1f11f60fc1,0x11ffbe1fbb21f446,0xe2441e0a0f60f94f,0xe05e3e1df012df1,0xe4f1dffb112df5e2,0x9b2ff1fc0f3e2003,0xb3c3b3b3c3c1e3b9,0xf30f4f2f0e3b73f3,0xf31f3b92f83f3b40,0xf3c0efaf41fa0ff0,0x3c5f2f3c03ffaf73,0x41f0e5c2f3c3c02f,0xe502f53c1e53c93c,0xf01f50fc0fb1fbd1,0x2f093f02a1fa1ff1,0xd2f12f12f0e2f02d,0xfa2fa2f02eaff5f,0xf5ff5f31fc1f83fb,0xb2f21fe1f11f60f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 107 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w3,w18,w242,w293,w346,w390,w518,w519],[w3,w57,w242,w291,w346,w407,w464,w519],[w3,w82,w242,w291,w346,w407,w464,w519],[w3,w242,w291,w346,w390,w407,w464,w519],[w3,w242,w291,w346,w407,w464,w518,w519],[w3,w242,w293,w346,w390,w518,w519],[w6,w18,w242,w293,w346,w390,w518,w519],[w6,w57,w242,w294,w346,w407,w464,w519],[w6,w82,w242,w294,w346,w407,w464,w519],[w6,w242,w294,w346,w390,w407,w464,w519],[w6,w242,w294,w346,w407,w464,w518,w519],[w18,w57,w115,w242,w346,w407,w464,w547],[w18,w57,w160,w293,w346,w407,w464,w547],[w18,w57,w185,w242,w346,w407,w464,w547],[w18,w57,w185,w294,w346,w407,w464,w519],[w18,w57,w185,w346,w407,w464,w547],[w18,w57,w239,w293,w346,w407,w464,w547],[w18,w57,w242,w291,w346,w407,w464,w547],[w18,w57,w242,w293,w346,w407,w464,w534],[w18,w57,w242,w293,w347,w407,w464,w519],[w18,w57,w242,w294,w346,w407,w464,w547],[w18,w58,w242,w293,w346,w407,w464,w519],[w18,w82,w115,w242,w346,w407,w464,w547],[w18,w82,w160,w293,w346,w407,w464,w547],[w18,w82,w185,w242,w346,w407,w464,w547],[w18,w82,w185,w294,w346,w407,w464,w519],[w18,w82,w185,w346,w407,w464,w547],[w18,w82,w239,w293,w346,w407,w464,w547],[w18,w82,w242,w291,w346,w407,w464,w547],[w18,w82,w242,w293,w346,w407,w464,w534],[w18,w82,w242,w293,w347,w407,w464,w519],[w18,w82,w242,w294,w346,w407,w464,w547],[w18,w83,w242,w293,w346,w407,w464,w519],[w18,w115,w242,w293,w346,w390,w518,w519],[w18,w115,w242,w346,w390,w407,w464,w547],[w18,w115,w242,w346,w407,w464,w518,w547],[w18,w142,w293,w346,w390,w518,w519],[w18,w160,w293,w346,w390,w407,w464,w547],[w18,w160,w293,w346,w407,w464,w518,w547],[w18,w181,w242,w293,w346,w407,w464,w519],[w18,w185,w242,w293,w346,w390,w518,w519],[w18,w185,w242,w346,w390,w407,w464,w547],[w18,w185,w242,w346,w407,w464,w518,w547],[w18,w185,w293,w346,w390,w518,w519],[w18,w185,w294,w346,w390,w407,w464,w519],[w18,w185,w294,w346,w407,w464,w518,w519],[w18,w185,w346,w390,w407,w464,w547],[w18,w185,w346,w407,w464,w518,w547],[w18,w193,w242,w293,w346,w407,w464,w519],[w18,w193,w293,w346,w407,w464,w519],[w18,w198,w242,w293,w346,w407,w464,w519],[w18,w198,w293,w346,w407,w464,w519],[w18,w225,w346,w407,w464,w547],[w18,w233,w346,w407,w464,w547],[w18,w239,w293,w346,w390,w407,w464,w547],[w18,w239,w293,w346,w407,w464,w518,w547],[w18,w242,w291,w293,w346,w390,w518,w519],[w18,w242,w291,w346,w390,w407,w464,w547],[w18,w242,w291,w346,w407,w464,w518,w547],[w18,w242,w293,w294,w346,w390,w518,w519],[w18,w242,w293,w346,w390,w407,w464,w534],[w18,w242,w293,w346,w390,w518,w547],[w18,w242,w293,w346,w391,w407,w464,w519],[w18,w242,w293,w346,w407,w425,w464,w519],[w18,w242,w293,w346,w407,w464,w513,w519],[w18,w242,w293,w346,w407,w464,w518,w534],[w18,w242,w293,w347,w390,w407,w464,w519],[w18,w242,w293,w347,w407,w464,w518,w519],[w18,w242,w294,w346,w390,w407,w464,w547],[w18,w242,w294,w346,w407,w464,w518,w547],[w18,w281,w293,w346,w407,w464,w519],[w18,w293,w303,w346,w407,w464,w519],[w18,w293,w346,w407,w411,w464,w519],[w18,w293,w346,w407,w425,w464,w519],[w18,w293,w346,w407,w434,w464,w519],[w18,w293,w346,w407,w441,w464,w519],[w18,w293,w346,w407,w464,w467,w519],[w18,w346,w407,w437,w464,w507,w547],[w18,w346,w407,w445,w464,w502,w547],[w21,w115,w242,w346,w390,w518,w519],[w28,w242,w293,w346,w390,w518,w519],[w29,w242,w293,w346,w407,w425,w464,w519],[w57,w185,w242,w294,w346,w407,w464,w519],[w82,w185,w242,w294,w346,w407,w464,w519],[w94,w242,w293,w346,w407,w464,w519],[w95,w242,w293,w346,w407,w464,w519],[w96,w242,w293,w346,w407,w464,w519],[w99,w181,w242,w293,w346,w407,w464,w519],[w99,w193,w242,w293,w346,w407,w464,w519],[w99,w198,w242,w293,w346,w407,w464,w519],[w99,w242,w293,w346,w407,w425,w464,w519],[w108,w137,w242,w293,w346,w464,w519],[w108,w146,w242,w293,w346,w464,w519],[w108,w181,w242,w293,w346,w464,w519],[w108,w198,w242,w293,w346,w464,w519],[w108,w242,w263,w293,w346,w464,w519],[w108,w242,w281,w293,w346,w464,w519],[w108,w242,w293,w346,w423,w464,w519],[w108,w242,w293,w346,w434,w464,w519],[w112,w128,w242,w293,w346,w407,w519],[w112,w143,w242,w293,w346,w407,w519],[w112,w181,w242,w293,w346,w407,w519],[w112,w193,w242,w293,w346,w407,w519],[w112,w242,w263,w293,w346,w407,w519],[w112,w242,w293,w303,w346,w407,w519],[w112,w242,w293,w346,w407,w440,w519],[w112,w242,w293,w346,w407,w441,w519],[w115,w242,w346,w390,w518,w519,w547],[w134,w242,w293,w346,w390,w518,w519],[w143,w242,w293,w346,w452,w464,w519],[w146,w242,w293,w346,w407,w510,w519],[w157,w242,w293,w346,w407,w510,w519],[w160,w242,w293,w346,w390,w518,w519,w547],[w163,w242,w293,w346,w452,w464,w519],[w177,w242,w293,w346,w452,w464,w519],[w177,w242,w346,w385,w407,w464,w519],[w179,w242,w293,w346,w407,w510,w519],[w179,w242,w346,w385,w407,w464,w519],[w181,w242,w293,w346,w390,w519],[w181,w242,w293,w346,w407,w464,w519,w548],[w181,w242,w346,w385,w407,w464,w519],[w185,w242,w294,w346,w390,w407,w464,w519],[w185,w242,w294,w346,w407,w464,w518,w519],[w185,w242,w346,w390,w518,w519,w547],[w185,w293,w346,w390,w518,w519,w544],[w193,w242,w293,w346,w407,w464,w519,w548],[w193,w242,w293,w346,w452,w464,w519],[w193,w242,w346,w385,w407,w464,w519],[w193,w242,w346,w407,w464,w519,w547],[w193,w293,w346,w407,w464,w519,w544],[w198,w242,w293,w346,w407,w464,w519,w548],[w198,w242,w293,w346,w407,w510,w519],[w198,w242,w346,w385,w407,w464,w519],[w198,w242,w346,w407,w464,w519,w547],[w198,w293,w346,w407,w464,w519,w544],[w209,w242,w293,w346,w407,w425,w464,w519],[w226,w242,w293,w346,w407,w510,w519],[w226,w242,w346,w385,w407,w464,w519],[w226,w242,w346,w407,w464,w519,w547],[w238,w242,w293,w346,w390,w518,w519],[w239,w242,w293,w346,w390,w518,w519],[w239,w242,w293,w346,w390,w518,w519,w547],[w242,w243,w346,w407,w445,w464,w519],[w242,w246,w293,w346,w452,w464,w519],[w242,w246,w346,w385,w407,w464,w519],[w242,w246,w346,w407,w464,w519,w547],[w242,w247,w346,w407,w464,w507,w519],[w242,w260,w293,w346,w452,w464,w519],[w242,w261,w293,w346,w407,w510,w519],[w242,w281,w346,w385,w407,w464,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 107) (nx := stop_x_6) (decHints stop_P 2190 [0xa3f0430f0d13f5b5,0xc3f30f02b3f27f04,0x1d1df0e0d5b0d30f,0x3f3b333b0e23f50e,0x23f1d1df0e0d13f1,0x1df23f1e1d1df23f,0x681dfd2fd3fd3faa,0xf540f02fc2f38a1f,0x27f037ff3fa3f0e3,0x3f40f0247fb3fa4f,0xbbbb0404540f57fc,0x304400c1f5bb0241,0x5c3340403b0e1f3b,0xefbc0ffbfb05c,0x6f1df0ebb0e1c1df,0x1df1c1df4116f1df,0x2dffbfb0e3fb661c,0x94f0ebb3e1c1df10,0x4330204bb0206b,0x3030204045f3f404,0xb040490e035e3f30,0x400f1f55b02415b5,0x340403b073f3b604,0xe8d83f8d5b06c6c3,0x94f0e5b0eeb1df01,0xeb1dfeb1df41194f,0xf8f1df8d338d1e5b,0x6b94f0e5b3eeb1d,0x4040043302045b02,0xf404030204045a4f,0xd35d3fd3f0e04537,0xbb5a0f13f13f5b50,0x41e5b9a0f4114304,0xc0efb7c1df14a0f0,0xb8c1df8c1df5b0ea,0xc1df33acac0e3fbf,0xe8c1dffbfb8c1df8,0xbb3b3bfbfbd1ffb3,0xbd020e5bbd411241,0x30d35b1f13e5b014,0xeac302fb1f3504f,0x3b4040360e2f550f,0xf3b404033550f41,0x1ffbfb5b5b33b3b5,0xdf681df1eac0efb0,0xf31efb0e30efb681,0xd1f0efb681df681d,0x81df5b5bb0f5bd1f,0xb025b0ebb5bbb3e6,0x31201f3b2001f213,0xdf5a1df7c7c40403,0xfbfb14ffbfb05a1,0xbfb0e3fbfb660efb,0xebb7e5a1df6e1dff,0xf5b44bb0e10e94f0,0x403394f94fb0f94,0x64a1df4a1df8c8c4,0xdf67f67f3e5b0336,0xf94f5b7e4a1df7d1,0xb1445bbbbb1e5bb0,0x5f30577f30304115,0xd5ffbe1f33c1f0ed,0xf1e30efb93f00d5f,0xfbbbbc0fbbfbfb21,0xb60ff0f202dfbb11,0x587f4040202dfbbb,0xd73f44f1f0ee5f40,0xed1fa2f00e5fe5f8,0x3f5b8d8df2f22000,0x2f97f03f92f0e5b8,0x3001e60efe00e5bb,0xe06e12e600fe06e1,0xfe03e11e32e060ef,0x11206bbb7e11e300,0x50d1431f2e5b31f4,0x4341f3acfbfb330f,0xf41f0204341f020,0x3ac12fac301f50d4,0x12f53302f2112043,0xfb50f55acac5541f,0x1df6c1dffba0fb0f,0xfbd3b3b31f33886c,0xdf1e3886c1df6c1d,0x440403388383e6c1,0xf8f404040a1f21e1,0x200c2f2e5b021e2f,0x45547f1202f0431,0x90557fd2f2112044,0x2f0204312d2f0449,0xe06f5e212f020431,0xe46e27e06f1e300,0xe13e16f3e316f16f,0x8ff8f441e300fe03,0xbbb14fbb1efb24ff,0x7fb4ffb44fbb34fb,0x2fbfb2000ebbf5f9,0x2df22c4f0e21e45e,0x6e29c20e05e06fb0,0xbe02df2226f23efb,0x12fbfb21e03e16ff,0xbc1df3e43e3de03e,0x1e2c4f243362007e,0x6007ecc1df46e200,0x2001e426f4230e26,0xbd1dfbd1df1e13f2,0xdfbd1df550d990e5,0x51ebd1df1e355bd1,0x1df3c30d0d335539,0xe3b333b0efd50e2c,0xdf2c1df1eacfbac0,0xfd3e2c1df0d0d2c1,0xbf3b3bfdfd261df,0x77f4d1b50a7f5599,0xb1b02200440087f0,0xcd3b0ecd2116e3b1,0x1202206e9004401e,0x400e00f990e00f21,0x3b211203306e9004,0x3b3b36f3b4e3c3b,0xdf502c0d4f0e3b99,0x1df902c02f1df2f1,0x46f502c01f1df1f,0x3e0c1df6ee02e3b,0x1e3b991e50e03b3b,0xebebaa3e161df1e9,0xdf50c1df0c1df3b6,0x1e591e50161df161,0xeb960e504e3c3e3b,0xe50e3c1e900ce3c6,0x2fe4f3b3b6ebeb61,0xe503c3c5f4f3c3c9,0x3b900e53e3b091,0xb1e951df6eb960e5,0xf006f3b51e70f2e3,0xf6ebeb606604e70,0x1df6ee06e3b991e7,0x6f50500505990e0c,0x70f3b3b3e70f06f0,0x660062e70f0d02df,0xa1dfee02e3b6ebeb,0xf1e3b0e03b3b04e2,0x471df003302e471d,0x2a1df3b3ebeb883e,0xe3b00e471df2a1df,0x38e3c3e3b1eab1b1,0x7e22f01e3c3ebeb,0xb31eab0e22f00330,0x2ff0f05f3b3b3ebe,0x22f22f1b15f22f2,0x3304e951df1e3b,0x3ebeb0e3b2e951df,0x1ed0f2e3b1e951df,0xd0fdd3b3b016f3b8,0xfd0f3ebeb303303e,0xdf3ee06e3b1b1bd0,0x8008081b1b0e2a1,0x1dfd0fd0f16f16f8,0xed0f1e1dfd0f3e1e,0x1df553ebeb303033,0xe333f33fdd1dfdd,0xfd3f30e0d330d0d,0x3edd1df0d3b0d0da,0x3b33f33fca1df33f,0xf3c1e13f2eac553b,0x333b0e56f53c0d13,0xf0d3e13f0ed3f33b,0xfd3f3b3b56f56f13,0x91df56f1ebf1dfd3,0x5b7f1e5002c2c00,0x2df0e53eb7f65e9,0xeab002c2c0471df6,0xe1bf4e1b1e161df1,0x32cde03b1e161df4,0xfeaf001e1bf2c2c3,0x5b3553ab0e01bf1b,0xf662c9e00d0dbd0d,0xb7f60e0161df161d,0x660e0500eb7f001e,0xaa003ecd00dddd00,0xff1df0ecd6ebeb60,0x7ecd00e20cdcd55,0x1b2ecd441e20e70,0xe00f00efaf0033,0xf3ebeb30330088,0x3b00f00ffaffaf0e,0xe20e704e00f00e20,0x936fae91e00f0e95,0x3bd4f3b3c5e9552e,0x54f553bb1f3b5b2e,0x3cc7f5b0e509fce5,0xc7f9114c0e55b5b,0x120e1b04e3c04e3c,0xb1b54f1b1e3c1e91,0xdf0d504f2004f021,0xe50e30e5ed1dfed1,0xb50f5b5b302df531,0xd1df3b0d0d3bb0f5,0xdf3b3b1e955953ee,0xe30ee0f0e1df0e1,0xe1dface0f3e0fe0f,0xc0e5b0ee0f0e1df0,0x5bbb1e0e1df0d0ea,0x525f60f4c115ac5b,0x5e90e22f1e500aa0,0x2f1df2f1df6ebeb6,0x535f22f22f11f66f,0xe22f004401e22f0e,0x3b3b2111e1b2e503,0x25f1e22f5521f76f,0xe519f0022f22f86f,0xc1fbbbb0e40e5330,0xf1b535f3b3bc0fbb,0x9f001e1b45f25f15,0xf76f221e30ee0f2,0xdfbb66f3b3bbbbbe,0xdf1dfdf1df05fdf1,0x96fb2f4c119d5fbb,0x1b4e3c1eab008805,0x1df1f1df3ebeb31e,0xfb6f3c3c03fa6f1f,0x440554d3c3cfaffa,0x125001e9003e3c00,0xc0e9f2f39f3b3b21,0xf003c3cc6f96f0e3,0xb5b0e40e9110e9d7,0x4f93b3b83f5bf1f5,0xe5abd6f96fabb6ff,0x3e20e7e1dfe7f000,0x5b3b3b5b5b2bf39f,0x5b5b49f49fa6fe4f,0x802df55993bfe5f,0xaf00330055f4d1b5,0x33080080e00f1ee,0xfeaf0e00f3ebeb3,0x54e00f00e20ab0e0,0xf0022e00f444e22e,0xf3e9c1e21100f00,0x1df13f3c3e5225e0,0x3f31e91e5cd1dfcd,0xcd1dfd3fd3f550ed,0x51ecd1df1e5cd1df,0xd1df3c50e5b0d0d9,0xb0d0d5e5b1ebb0e4,0xbbb4d1df4d1df5b5,0xb51e5bbb1e4d1dfb,0xe4c110d0d31f0d3,0xdddd990605e4c2e5,0xbaa00a06600ecd00,0xd55ff1df0ecd6ebe,0xe204ecd00e20cdc,0x20022ecd441e21e7,0xecd1e9c22111ecd2,0xe4c2eab0e4c11225,0x7f61e02c662c9e05,0xc332c00fe05001eb,0x3e23b1e01e1bf2c2,0x41e20e70206e70f0,0x1e70f4]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w242,w292,w346,w407,w464,w519],[w242,w293,w294,w346,w390,w518,w519],[w242,w293,w346,w367,w407,w464,w519],[w242,w293,w346,w368,w407,w464,w519],[w242,w293,w346,w375,w407,w464,w519],[w242,w293,w346,w377,w407,w464,w519],[w242,w293,w346,w384,w407,w464,w519],[w242,w293,w346,w386,w407,w464,w519],[w242,w293,w346,w390,w518,w519,w527],[w242,w293,w346,w390,w518,w519,w531],[w242,w293,w346,w390,w518,w519,w534],[w242,w293,w346,w390,w518,w531],[w242,w293,w346,w403,w407,w464,w519],[w242,w293,w346,w404,w464,w519],[w242,w293,w346,w407,w409,w464,w519],[w242,w293,w346,w407,w420,w510,w519],[w242,w293,w346,w407,w425,w464,w519,w548],[w242,w293,w346,w407,w425,w510,w519],[w242,w293,w346,w407,w453,w464,w519],[w242,w293,w346,w407,w454,w464,w519],[w242,w293,w346,w407,w455,w464,w519],[w242,w293,w346,w407,w459,w519],[w242,w293,w346,w407,w460,w464,w519],[w242,w293,w346,w407,w463,w464,w519],[w242,w293,w346,w420,w452,w464,w519],[w242,w293,w346,w425,w452,w464,w519],[w242,w294,w347,w407,w464,w519],[w242,w299,w346,w407,w464,w531],[w242,w303,w346,w385,w407,w464,w519],[w242,w304,w346,w407,w464,w531],[w242,w346,w385,w407,w425,w464,w519],[w242,w346,w385,w407,w434,w464,w519],[w242,w346,w385,w407,w441,w464,w519],[w242,w346,w407,w425,w464,w519,w547],[w242,w346,w407,w434,w464,w519,w547],[w242,w346,w407,w441,w464,w519,w547],[w293,w346,w407,w425,w464,w519,w544]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 107) (nx := stop_x_6) (decHints stop_P 605 [0x7fa3fc3fb3f24fe0,0xc1df30e0d04f5e12,0xffd1df0e0dfb51e7,0xfd1df3c7c1df7c1d,0xf33b333b0e43f50e,0x43f1efd1df0e7c1d,0x2f1df2f1df0b1df,0x201e22f93f29f404,0x301e51e22f0e519f,0xdf1f1df1b5211203,0xe3ca2fe7f40401f1,0xeab4e3c1e9d7f201,0xf02df40409921121,0xe51e00f0e500f2e5,0x2df4040211202201,0x1ecd0eabcd2eabc0,0xe3b021121eab0220,0x3e70f3b4e70f06f1,0xf1e3b02112033020,0xb00ed0f994ed0f16,0xd3fe0fe0f21124e3,0xf3a1df3a1df2e13f,0xe3a1df3e13f32f32,0xf0e32f5e51df32f7,0xdf7eac0d0d1ee51d,0x590df5e5590df590,0xb02f5b7e95e5959e,0x9c1df9c1df30d5b5,0x91e5955e9c1df5e5,0xe590df5504feac3e,0xe5955be590dfbe51,0x4fe07e408fe01e91,0x5e108f65ff7f4bf2,0xf4e061df7e408fe0,0x4e061df2e1b1bf1b,0xe6ff5f0e1bf36e1b,0xb4f18f80804c1155,0xf59f1b38f2e1b28f,0x1b01eab069feafea,0x4046f55f3ebeb33e,0x9f2e55bf44f48f40,0x1e5ab69f0e589f57,0xf06f404021121eab,0xab70fabab3e70f06,0xeab02e70fab0e70f,0xf16f16f404021121,0xf1df5d0f3e5d0fd0,0x21e5d0fd0f0e5f,0x6bff6f24fe021122,0xe404fe05e199f75f,0x2e16e3b04fe07e11,0xe5b7fb7f3e3f1df5,0xe061df0e5b7fb7f3,0x9f50a00eb7f62e92,0xf55b9f2e57bf34fa,0xe9702df59f0e5089,0xf47f26fe06ebeb65,0x8fe25e1a4ff3f57,0x7e25e5bee71dfde5,0xe94e21e904ed0f0,0xf01fe908fe20ed0f,0x40401e25e98efb1d,0x5bf557bf5524fc9f,0x6f200eef1df28f50,0x4e21129002e585fe,0xe73e23b3b9e70f44,0xe20e55ed0f447e21,0xe2fbbbb004e22e52,0x8f579fbbb9f14fbb,0xe51e1052dfe6fab3,0x2dfc4f3e2550e40,0x41e9c220e15e70f9,0xd0f5a02df26f7e24,0x9f3e9c2e20e5113e,0xfbba9fbbbb0ed9fc,0xbb5e249f18fe0f48,0xf8f]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 187 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w242,w293,w346,w402,w407,w464,w519],[w0,w242,w293,w346,w407,w410,w464,w519],[w0,w242,w293,w346,w407,w458,w519],[w1,w242,w293,w346,w402,w464,w519],[w1,w242,w293,w346,w407,w458,w464,w519],[w1,w242,w293,w346,w407,w464,w466,w519],[w2,w242,w293,w346,w407,w464,w519],[w3,w18,w57,w242,w293,w346,w407,w464,w519],[w3,w18,w82,w242,w293,w346,w407,w464,w519],[w3,w18,w242,w293,w346,w390,w407,w464,w519],[w3,w18,w242,w293,w346,w407,w464,w518,w519],[w3,w57,w242,w293,w346,w407,w464,w519],[w3,w82,w242,w293,w346,w407,w464,w519],[w3,w242,w291,w346,w407,w464,w519],[w3,w242,w293,w346,w390,w407,w464,w519],[w3,w242,w293,w346,w407,w464,w518,w519],[w4,w242,w293,w346,w407,w464,w519],[w5,w242,w293,w346,w407,w464,w519],[w6,w18,w57,w242,w293,w346,w407,w464,w519],[w6,w18,w82,w242,w293,w346,w407,w464,w519],[w6,w18,w242,w293,w346,w390,w407,w464,w519],[w6,w18,w242,w293,w346,w407,w464,w518,w519],[w6,w242,w294,w346,w407,w464,w519],[w7,w242,w293,w346,w407,w464,w519],[w8,w242,w293,w346,w407,w464,w519],[w9,w242,w293,w346,w407,w458,w464,w519],[w9,w242,w293,w346,w407,w464,w466,w519],[w9,w242,w293,w346,w410,w464,w519],[w10,w242,w293,w346,w407,w464,w519],[w11,w242,w293,w346,w407,w464,w519],[w12,w242,w293,w346,w407,w464,w519],[w13,w242,w293,w346,w402,w407,w464,w519],[w13,w242,w293,w346,w407,w410,w464,w519],[w13,w242,w293,w346,w407,w466,w519],[w14,w242,w293,w346,w407,w464,w519],[w15,w242,w293,w346,w407,w464,w519],[w16,w242,w293,w346,w407,w464,w519],[w17,w242,w293,w346,w407,w464,w519],[w18,w38,w242,w293,w346,w407,w464],[w18,w42,w293,w346,w402,w407,w464,w519],[w18,w42,w293,w346,w407,w410,w464,w519],[w18,w42,w293,w346,w407,w458,w519],[w18,w42,w293,w346,w407,w464,w547],[w18,w47,w242,w346,w407,w464,w547],[w18,w57,w115,w242,w293,w346,w407,w464,w519],[w18,w57,w142,w293,w346,w407,w464,w519],[w18,w57,w185,w242,w293,w346,w407,w464,w519],[w18,w57,w185,w293,w346,w407,w464,w519],[w18,w57,w242,w291,w293,w346,w407,w464,w519],[w18,w57,w242,w293,w294,w346,w407,w464,w519],[w18,w57,w242,w293,w346,w407,w464,w547],[w18,w69,w293,w346,w402,w464,w519],[w18,w69,w293,w346,w407,w458,w464,w519],[w18,w69,w293,w346,w407,w464,w466,w519],[w18,w69,w293,w346,w407,w464,w547],[w18,w71,w293,w346,w407,w464,w519],[w18,w73,w242,w346,w407,w464,w547],[w18,w82,w115,w242,w293,w346,w407,w464,w519],[w18,w82,w142,w293,w346,w407,w464,w519],[w18,w82,w185,w242,w293,w346,w407,w464,w519],[w18,w82,w185,w293,w346,w407,w464,w519],[w18,w82,w242,w291,w293,w346,w407,w464,w519],[w18,w82,w242,w293,w294,w346,w407,w464,w519],[w18,w82,w242,w293,w346,w407,w464,w547],[w18,w115,w242,w293,w346,w390,w407,w464,w519],[w18,w115,w242,w293,w346,w407,w464,w518,w519],[w18,w115,w242,w346,w407,w464,w547],[w18,w116,w293,w346,w407,w464,w519],[w18,w117,w293,w346,w407,w464,w519],[w18,w126,w293,w346,w407,w464,w502,w519],[w18,w130,w293,w346,w407,w437,w464,w519],[w18,w142,w293,w346,w390,w407,w464,w519],[w18,w142,w293,w346,w407,w464,w518,w519],[w18,w160,w293,w346,w407,w464,w547],[w18,w185,w242,w293,w346,w390,w407,w464,w519],[w18,w185,w242,w293,w346,w407,w464,w518,w519],[w18,w185,w242,w346,w407,w464,w547],[w18,w185,w293,w346,w390,w407,w464,w519],[w18,w185,w293,w346,w407,w464,w518,w519],[w18,w185,w294,w346,w407,w464,w519],[w18,w185,w346,w407,w464,w547],[w18,w192,w293,w346,w407,w464,w519],[w18,w195,w293,w346,w407,w464,w519],[w18,w220,w293,w346,w407,w464,w519],[w18,w225,w293,w346,w407,w464,w519],[w18,w230,w293,w346,w407,w464,w519],[w18,w233,w293,w346,w407,w464,w519],[w18,w239,w293,w346,w407,w464,w547],[w18,w242,w291,w293,w346,w390,w407,w464,w519],[w18,w242,w291,w293,w346,w407,w464,w518,w519],[w18,w242,w291,w346,w407,w464,w547],[w18,w242,w293,w294,w346,w390,w407,w464,w519],[w18,w242,w293,w294,w346,w407,w464,w518,w519],[w18,w242,w293,w346,w390,w407,w464,w547],[w18,w242,w293,w346,w390,w518,w519],[w18,w242,w293,w346,w405,w464,w519],[w18,w242,w293,w346,w407,w461,w519],[w18,w242,w293,w346,w407,w464,w518,w547],[w18,w242,w293,w346,w407,w464,w520],[w18,w242,w293,w346,w407,w464,w521],[w18,w242,w293,w346,w407,w464,w523],[w18,w242,w293,w346,w407,w464,w525],[w18,w242,w293,w346,w407,w464,w534],[w18,w242,w293,w346,w407,w464,w537],[w18,w242,w293,w346,w407,w464,w540],[w18,w242,w293,w346,w407,w464,w545],[w18,w242,w293,w346,w407,w464,w546],[w18,w242,w293,w346,w407,w464,w550],[w18,w242,w293,w346,w407,w465,w519],[w18,w242,w293,w346,w408,w464,w519],[w18,w242,w293,w347,w407,w464,w519],[w18,w242,w294,w346,w407,w464,w547],[w18,w242,w346,w407,w445,w464,w547],[w18,w242,w346,w407,w464,w507,w547],[w18,w293,w346,w407,w437,w464,w507,w519],[w18,w293,w346,w407,w437,w464,w547],[w18,w293,w346,w407,w445,w464,w502,w519],[w18,w293,w346,w407,w464,w502,w547],[w19,w242,w293,w346,w407,w464,w531],[w20,w242,w293,w346,w407,w464,w531],[w21,w57,w115,w242,w346,w407,w464,w519],[w21,w82,w115,w242,w346,w407,w464,w519],[w21,w115,w242,w346,w390,w407,w464,w519],[w21,w115,w242,w346,w407,w464,w518,w519],[w21,w225,w242,w346,w407,w464,w519],[w21,w233,w242,w346,w407,w464,w519],[w21,w242,w293,w346,w390,w518,w519],[w21,w242,w299,w346,w407,w464,w519],[w21,w242,w304,w346,w407,w464,w519],[w21,w242,w326,w346,w407,w464,w519],[w21,w242,w329,w346,w407,w464,w519],[w21,w242,w346,w407,w442,w464,w519],[w22,w242,w293,w346,w407,w464,w519],[w23,w242,w293,w346,w407,w464,w519],[w24,w242,w293,w346,w407,w464,w519],[w25,w242,w293,w346,w407,w464,w519],[w26,w242,w293,w346,w407,w464,w519],[w27,w242,w293,w346,w407,w464,w519],[w28,w57,w242,w293,w346,w407,w464,w519],[w28,w82,w242,w293,w346,w407,w464,w519],[w28,w242,w293,w346,w390,w407,w464,w519],[w28,w242,w293,w346,w407,w464,w518,w519],[w31,w36,w242,w293,w346,w407,w464],[w31,w242,w293,w346,w407,w464,w531],[w32,w35,w242,w293,w346,w407,w464],[w32,w242,w293,w346,w407,w464,w547],[w33,w242,w293,w346,w407,w464,w519],[w35,w242,w293,w346,w407,w464,w531],[w36,w242,w293,w346,w407,w464,w547],[w43,w242,w293,w346,w407,w464,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 4177 [0x1e14056608bf48e0,0x33401fe0440e00e4,0x9bf40a668e02e188,0x43381100fe05e144,0xcde14abf403fe02e,0xf4ee09e40afe0be2,0x6fe004fe2cee1bb,0x30eb2df4048e09e4,0x440e00e4000e3b3,0x3048e04e144a64ee,0xade05e1fb2df4083,0xe82ea04fe05e1644,0x59e80efe006fe16,0xfec404064fbb304,0x4074f5b40405044,0xf4040ebb0492ffc4,0x112044040f0fcc51,0xbc42f43305b530f2,0x301230f044040a0f,0xbec330eec0423f43,0x56650e3b1df0eecb,0x20044064f64f8338,0xf0e23f0e3b1df002,0xb1df0eec21161f61,0xf4660cbf0e23f2e3,0xfc5bfc660efc04cb,0x33856650e9a1df0e,0x220044074f74f8,0x1f0eaa1df0e9a1df,0x9a1df0efc21171f7,0xf3e0cbf0eaa1df2e,0xff0f27fe2cde0db,0xcbbcc5e2c92f40fa,0x3f45500ef71df0ec,0x3385660e50ecc042,0xf4040fbfb51f51f8,0xf0ecc20f71dff71d,0xe23f4ef71df02023,0xcbf23f21181f81f0,0xebc5bbccbfcbfbd,0x833856650e571df,0x42f43b4330330ebc,0x571df4040bcbc42f,0x5e571df2020571df,0xf1eaa1dfbdcbf23f,0x4404fe0211223f23,0xefe008fe15e84400,0x40e02ea04fe09e80,0x9ea0efe00afe4004,0xbf73f53f3083f0ec,0x550f404003f83a6e,0x93f81f60f5f0fc04,0x1f4040e2f83a6fbf,0x1df04f71f71f0450,0x5f83a680052df076,0xf21120440455b0f4,0x661df77f61f61fb1,0xc1f54f09f33083a6,0xf3e012b1f0449905,0xe2c00fe00cf1e0db,0xc01f50fc1fb0f27f,0x1e050e0604fe05e2,0x9e810fe006fe15e8,0x80e030e04ea05fe0,0x8e09ea10fe007fe1,0x3b118330fb2df404,0xe14e3bee0440e04e,0xeb2df40833048e02,0x5e1644505fe0411,0xefe00bfe1bbf4ee,0xe16e82e604fe09e4,0x4fe09e618fe01e69,0xfe400440e02e60,0x2e605fe09e61afe0,0x1e6ae180e031e50,0xb09bf48e09e61afe,0x2e3b0e00e40e13e3,0x68e02e12e3b00fe0,0xfe045e1448bf40a6,0x303fe02e43381101,0xe30efe006fe13abf,0x3de16e32ea04fe09,0x404fe09e310fe05e,0x5e300fe15e344004,0xe0604fe09e310fe0,0xe05e3de13306e350,0xe32e604fe09e312f,0x310fe07e31e69e16,0xe31e60eebae102fe,0x11eeb5e19eeb8e18,0x5e11eeb113e31e61,0x1e40e04001e39eeb,0x1e087f41e02e41e0,0x33404fe00e144066,0xe00e42e04002e188,0x4002e40066002e40,0xe43381104fe00e14,0xe49e05e402fe02,0x2e311fe09e418fe,0xe0223e00e1ae366e,0x6fe11e300fe04e31,0xe10e32e066e02e31,0x3e11e31e0443e00,0x3f40405e11e300fe,0xb0404405ec3553f5,0xdf404060f64f64fb,0x2fbfb0e5c0efb8e1,0xfbfb22fbfb00e5c2,0x1df0efb0e381df00,0xdffbfb2117d1df7d,0xc5c0e366381df381,0xbfb381df381df335,0xe1df0efb3e381dff,0xf05f7f3ec355040d,0x5c803f8304400399,0xfbfb1ebb040e1f0e,0xfbfb05c5c0efb21f,0xebf0022000efb27f,0xc5c2115b5b0ebb0e,0xfb0e3fb66ebfebf5,0xc0fbbfbebfebf31e,0x97f0ebb3eebfbbbb,0x2200440f5ec4040,0x40b2f35cfbfb302,0xf022002045ec50f4,0xe304035cf2f5c321,0x555c5c55b2ff2f50,0xe030e230e030e430,0x411330ea0e281df0,0x1dffb60fc0ffbe1f,0x3bf1f3366281df28,0x6281df281df11f3b,0x36333e281df1e36,0xe41efe045e09e4de,0xe02e13e42e03009,0xe10e31e039f4044,0x3004e144a6402fe0,0x3340e04e400442e0,0x44a02fe02e12e400,0x66e02e611fe05e16,0x221e0223e0ae130e,0xe06e12e600fe02e1,0x7e1882e05ae02e81,0x2fe04e16e81ea3e0,0x26e02e60cfe19e81,0x44001e63e05e1300,0x401e15e600fe05e1,0x4409fc3581f81f40,0x4031f74f74f5b040,0xf0e6c0e8dec1df40,0x1fd1f1e8d22d1fd1,0xf0ee81df00e8d22d,0x116e1df6e1df0ed1,0x6e81dfe81df8d8d2,0xfe81df336c6c0e36,0x2ee81df0ed1fe81d,0x399040de1df0ed1f,0x44006a4f05a7f3fc,0x40c2f0e6cae2fa60,0xe8d02f8d8d1e5b0,0x5e8d37f8d5b06c6c,0x11bbbb0e5b0efbf0,0xd1e5bfbffbf6c6c2,0xdfbffbf38d8d0e38,0xb2efbf0e5ba1f5b8,0x92f5fc404097f0e5,0x36c8d8d302022004,0x2045fc01f404012f,0x6ca2f6c302f02200,0x5512fa2f50e60403,0x60e060e460996c6c,0xe60e081df0e060e2,0x1fa1f8dc2f411880,0x366081df081df8d3,0x81df41f3b3bd2f3,0xe081df1e366081df,0x5cc3571f71f30e63,0xe51f404bbbb4045,0x1f61fb4f2144f020,0x43305b49909bc356,0x12b4f34f2000e42f,0xe0445e0db1e70efe,0xe0441e02e77e1441,0x4f44f00fe07e1441,0x2e81e05e131f60f3,0x1e0441e0be401fe0,0xe09e812fe04e14e8,0xa1e000fe4ce02ea1,0xea12fe09e144001e,0x1e16f0e22e44e29,0x21e476f422e48332,0x8e16f6d6d0e42244,0x6f0e24e44e20066,0x3e466f422e4a661e,0x6f0e41e26d6d0e42,0xefb5d1df1e3005e0,0xfc81dfbb0e7c4041,0x660e7c02fb20c81d,0xdfc81df337c7c0e3,0xb6ec81df3efb0c81,0x1fb8f1df8f1df0ef,0xde1dffb0e6e1df0e,0x1dfde1dfde1df24f,0xb0e8c40400e67f8d,0x3366981df981df5,0xf981df333e8c0332,0xe981df3ed1f0981d,0x1ed1f24fde1dffb6,0x2113b1e7d1dffbfb,0x4111e41e1db11fe1,0xc221e122ae4c111e,0x1f11fc4f14f05fe4,0x45558f3cc355e4c4,0x845f83a684c7f440,0x1c6f027c40407c7c,0x990568f3bc3586f2,0x8c8c354f26f3344,0xe1286f85f208c404,0xe132e063e03e70ef,0x44004400445e06,0xc6f00fe01e1773e4,0xbbb35e1c2fe1f85f,0xc4041efba3ffbfbb,0xfb0761df761df1e7,0x660efb0fbfb96ffb,0x61df31efb0e3fbfb,0xf1df02bb20761df7,0x61df0ebbe3fbb1ea,0xf0e10e97f0ebb6e7,0x7f65f97f5b0ecf1d,0xf67f67f5b5b397f9,0xf1e8c40400e67ff3,0x5b03366661df661d,0x1df661df31e67f3e,0x5b67f25b2e67f066,0x5b6e661df0e5b75f,0xdfbbbb1e5b65f97f,0x7fe0215b5b1e9f1,0xf04fe07111fe03e1,0x5e102f21ff3fa3,0xe40404042e0300db,0x1e641df0e6d1170,0xf0e6d3031e6d066d,0x5fe3f00fe641df10,0x41144114a1fc0f7,0x7e18803fe02e81e,0x2fe04e14e82e063e,0xe15ee02ea1e09e81,0xfe0ae13001ea3e0c,0xe67e02e61e09ea12,0x81e63e07e1882e01,0x1e09e612fe04e16e,0x63e0de11e6ae02e6,0x108f1ce0ae13001e,0xae06e39e600fe01e,0x6e31ea3e07e14e35,0xee003fe312fe04e1,0x4e32e063e09e11e3,0xfe01e136f1ce04e1,0xe01edb0ffe09e300,0xe0223e05e132e067,0xf46fd4f05fe4c221,0x5f0f5cc5e4cd2ff1,0xf37c2020041efb04,0x990a0f5bcf4f21e4,0x5f38c20201ed1f34,0x44ae030afe12f4f1,0x1e0223e07e1441e0,0x15fe4f00fe02e122,0x5ccb0f5e112fb2f,0x2025f047c3a3f404,0x5bcc1f05f2133b20,0x35f048c3f3f4040,0x5f5331205f33b202,0x557c7c540405e4f2,0x1dffb44fe3ffbc6f,0xea0804840b81dfb8,0x1df14f3b3bd4f330,0x620802820b81dfb8,0xe8336eb81df01e36,0xe363d6f364480e11,0xbd30f1cf05f5b1f0,0xdf681df681df5f4f,0xfacac6e35e83e570,0xf24facb4fac65f86,0xeac6e33e83e570d,0x6f3e31e83e570df3,0x383de570df880e3d,0x2ea04fe0335e80e,0x1ea1e0be400440e,0xe09ea12fe08e1440,0x7e15e844004404f,0xfe03e14e81e0443e,0x515f35f5339e812,0xd1f85f998c8c5433,0xdf881dfd1f34f75f,0xb46f43e303366881,0x881df881dfc4f3b3,0x81df0e623e303366,0x40e36633d6f366e8,0xe11e302fe0311314,0x14e31e06b6bbe036,0x303fe09e312fe04e,0x4e31e0441e0de74e,0xe6de09e312fe04e1,0xb6b001e6be03ae11,0x6ee09e612fe09e16,0x1e61e08e79e11e,0xfe19e612fe09e144,0x1441e0441e08e70d,0x3f54f45f12fe09e,0x39e1500fe05e1e2f,0x9e16b6b001eabe0,0x11e804fe09ea12fe,0x4e81e06b6bbe032e,0xfe09e812fe04e1,0x44001ea1e08e7ae4,0xea0afe01ea3e09e1,0x41e08e76e404fe09,0x3e87e04e14e81e04,0x82e15de19e804fe0,0xa111eeb5e172e11e,0xbbe11eeb4e16e81e,0x4404fe09e800fee,0xe0443e07e15e3440,0x9e312fe03e14e31,0xe400440e02e604fe,0xe08e144001e61e0b,0x72e00cf5e09e612f,0x40044004400448e0,0x8e1441e0441e0be,0x93f73f77f04f12fe,0x447e01e84f11fe1,0x21e0223e07e1441e,0xf35f25f00fe05e12,0x1df0ffe25e1a2ff2,0xf4e208f204e61ef3,0xfef31df1e606e2b3,0xafe236e22e60e001,0x2e255f201e701df1,0x1df08e236f202e3,0xe2002e266e305fe7,0x2255f2e23e428e4a,0x433622a009ef91df,0x41df16fe422b6f2,0x455f4e46d404e61e,0x601fe041df1e603e,0x1e422e44e28e43ce,0x9e0a1df22b3f4e2,0x6e4a6f422328660,0x1e4f0df0bfe4220,0x36d302e31e40b3f2,0x466e306fe4f0df5e,0xeeb01fe12e44e32e,0x9fe1ab0e11b1e54,0x6fe17e5deebbe122,0xfe141150e195eeb0,0x12e3bdeebbe12209,0xdf0e64f1e5011b5e,0x64fecec52b1df2b1,0xe2b1df00440e051e,0x2b1df55211290e50,0xe2b1df1e3662b1df,0xa1df4e74f01b0e51,0x1e74ffcfc97a1df7,0x90e7a1df00440e09,0xdf7a1df55211250e,0x91e7a1df1e3667a1,0xdf9b1df1e51f1b0e,0x5cc1ee9f025209b1,0x45409b1df9b1df5,0x1df550401e30e505,0xf1b5211290e54e9b,0xf691df1e42f51bc3,0xc9292e5f1df0691d,0x366691df691df55b,0x91df49903343e903,0x5991b1bc3f1b55e6,0x3e03e10afe021125,0x8fe1c1e6ce133e5,0xb63e03e10afe09e6,0x59e3de07e38e1bea,0x1df3e5f9f0e5ac0e,0xf1e5353e38e52e40,0x5e31e51e401df5c3,0x87e95e51e401df55,0xe26e353be401df0e,0x37e50afe22e37e5a,0x2ae9ae29e3dedd7e,0xe6dedd7e87e90cfe,0xe50cfe23e502fe09,0x2fe09eade05e1227,0x221e00cfe21e0220,0xe57e29e8eeddaeab,0x88e509fedd08fe2d,0x5e322002209fe0be,0xe0be1b223e008fe1,0x5e55eeb01fe19e3d,0xb5e19edd06fe13e3,0x225e909fe09e3dee,0x6fe0227e90cfe200,0x5e95eeb01fe19e60,0xb9e15edd06fe13e8,0x225e509fe09e6dee,0x9ea0efe00cfe200,0xfe15e822002209fe,0xfd23309e810fe008,0xcec33550e320fd02,0x856650eb71df3c3e,0xe2fd004400e3b33,0xefd0eb71df0e0fd,0xdf1e5cfb5c21128c,0x71dfececb71dfb71,0x5f266095f0efd3eb,0xc33990e62095f029,0x6650e971df3c3fcf,0x95f004400e3b3385,0xe971df0e095f0e2,0x21195f95f0e261df,0x1df971df1e6c8d6c,0x1df3e971dffcfc97,0xcccc3355395f0e26,0xfd25500e371df3c3,0xe3b3384efd0fd02,0x1df371df5e7cfb7c,0xe371dfcccc202037,0x2fd0e1fd26c0efd7,0x395f95ff6f95ffd2,0x271df3c3bcbc3399,0xdf03b0833856650e,0x67f0e8c23b23e261,0x20271df271df5e8c,0xffd7e271dfbcbc20,0xfdfd1e261dff6f95,0xce15e32113b1223b,0xeb07fe106fe33eeb,0x1fe11e39eeb5e11e,0x1ab0e11b1e54eeb0,0xb9e11eeb06fe177e,0x4fe1666e18e5dee,0xfe14e63eebee166,0x11e69eeb5e11eeb0,0x6111eeb09fe710fe,0xfeeb2e10c0c111e,0xeeb03fe10e417e60,0xfedd08fe13e85e55,0x195eeb01fe19e810,0x6fe135e10e41150e,0x2e3bdeeb9e11eeb0,0xeb09fe711fe136e1,0xeb4e31e10c0c111e,0x34e10e411e300fe,0xe32200228e05e38e,0x9e1b223e00afe1c,0x9e3de]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w47,w242,w302,w346,w407,w464,w519],[w48,w242,w293,w346,w407,w464,w519],[w57,w115,w242,w346,w407,w464,w519,w547],[w57,w134,w242,w293,w346,w407,w464,w519],[w57,w160,w242,w293,w346,w407,w464,w519,w547],[w57,w185,w242,w346,w407,w464,w519,w547],[w57,w185,w293,w346,w407,w464,w519,w544],[w57,w238,w242,w293,w346,w407,w464,w519],[w57,w239,w242,w293,w346,w407,w464,w519],[w57,w239,w242,w293,w346,w407,w464,w519,w547],[w57,w242,w293,w294,w346,w407,w464,w519],[w57,w242,w293,w346,w407,w464,w519,w527],[w57,w242,w293,w346,w407,w464,w519,w531],[w57,w242,w293,w346,w407,w464,w519,w534],[w57,w242,w293,w346,w407,w464,w531],[w60,w242,w293,w346,w407,w464,w519],[w61,w242,w293,w346,w407,w464,w519],[w65,w242,w293,w346,w407,w464,w531],[w70,w242,w293,w346,w407,w464,w519],[w71,w293,w346,w407,w464,w519,w544],[w72,w242,w293,w346,w407,w464,w519],[w73,w242,w298,w346,w407,w464,w519],[w74,w242,w293,w346,w407,w464,w519],[w75,w242,w293,w346,w407,w464,w519],[w77,w242,w293,w346,w407,w464,w519],[w82,w115,w242,w346,w407,w464,w519,w547],[w82,w134,w242,w293,w346,w407,w464,w519],[w82,w160,w242,w293,w346,w407,w464,w519,w547],[w82,w185,w242,w346,w407,w464,w519,w547],[w82,w185,w293,w346,w407,w464,w519,w544],[w82,w238,w242,w293,w346,w407,w464,w519],[w82,w239,w242,w293,w346,w407,w464,w519],[w82,w239,w242,w293,w346,w407,w464,w519,w547],[w82,w242,w293,w294,w346,w407,w464,w519],[w82,w242,w293,w346,w407,w464,w519,w527],[w82,w242,w293,w346,w407,w464,w519,w531],[w82,w242,w293,w346,w407,w464,w519,w534],[w82,w242,w293,w346,w407,w464,w531],[w85,w242,w293,w346,w407,w464,w519],[w86,w242,w293,w346,w407,w464,w519],[w87,w242,w293,w346,w407,w464,w531],[w89,w242,w293,w346,w407,w464,w519],[w90,w242,w293,w346,w407,w464,w519],[w115,w242,w293,w346,w390,w518,w519],[w115,w242,w346,w390,w407,w464,w519,w547],[w115,w242,w346,w407,w464,w518,w519,w547],[w127,w242,w293,w346,w407,w464,w519],[w128,w242,w293,w346,w407,w464,w519],[w131,w242,w293,w346,w407,w464,w519],[w133,w185,w242,w346,w407,w464,w519],[w134,w242,w293,w346,w390,w407,w464,w519],[w134,w242,w293,w346,w407,w464,w518,w519],[w137,w242,w293,w346,w407,w464,w519],[w142,w242,w293,w346,w390,w518,w519],[w142,w242,w299,w346,w407,w464,w519],[w142,w242,w304,w346,w407,w464,w519],[w143,w242,w293,w346,w407,w464,w519],[w146,w242,w293,w346,w407,w464,w519],[w155,w242,w346,w407,w464,w507,w519,w547],[w156,w233,w242,w293,w346,w407,w464,w519],[w157,w242,w293,w346,w407,w464,w519],[w159,w242,w346,w407,w445,w464,w519,w547],[w160,w242,w293,w346,w390,w407,w464,w519,w547],[w160,w242,w293,w346,w407,w464,w518,w519,w547],[w161,w242,w293,w346,w407,w464,w519],[w162,w225,w242,w293,w346,w407,w464,w519],[w163,w242,w293,w346,w407,w464,w519],[w164,w242,w293,w346,w407,w464,w519],[w175,w192,w242,w293,w346,w407,w464,w519],[w177,w242,w293,w346,w407,w464,w519],[w178,w195,w242,w293,w346,w407,w464,w519],[w179,w242,w293,w346,w407,w464,w519],[w181,w242,w293,w346,w407,w464,w519],[w185,w242,w293,w346,w390,w518,w519],[w185,w242,w294,w346,w407,w464,w519],[w185,w242,w298,w346,w407,w464,w519],[w185,w242,w302,w346,w407,w464,w519],[w185,w242,w326,w346,w407,w464,w519],[w185,w242,w329,w346,w407,w464,w519],[w185,w242,w346,w390,w407,w464,w519,w547],[w185,w242,w346,w407,w442,w464,w519],[w185,w242,w346,w407,w464,w518,w519,w547],[w185,w293,w346,w390,w407,w464,w519,w544],[w185,w293,w346,w407,w464,w518,w519,w544],[w186,w242,w293,w346,w407,w464,w519],[w187,w242,w293,w346,w407,w464,w519],[w188,w242,w293,w346,w407,w464,w519],[w189,w242,w293,w346,w407,w464,w519],[w190,w242,w293,w346,w407,w464,w519],[w191,w242,w293,w346,w407,w464,w519],[w192,w242,w293,w346,w407,w430,w464,w519],[w192,w293,w346,w407,w464,w519,w544],[w193,w242,w293,w346,w407,w464,w519],[w194,w242,w293,w346,w407,w464,w519],[w195,w242,w293,w346,w407,w464,w497,w519],[w195,w293,w346,w407,w464,w519,w544],[w198,w242,w293,w346,w407,w464,w519],[w219,w242,w293,w346,w407,w464,w519],[w220,w293,w346,w407,w464,w519,w544],[w221,w242,w293,w346,w407,w464,w519],[w223,w242,w346,w407,w464,w519,w547],[w224,w242,w293,w346,w407,w464,w519],[w225,w242,w293,w346,w407,w464,w500,w519],[w225,w242,w346,w407,w464,w519,w547],[w225,w293,w346,w407,w464,w519,w544],[w226,w242,w293,w346,w407,w464,w519],[w229,w242,w293,w346,w407,w464,w519],[w230,w293,w346,w407,w464,w519,w544],[w232,w242,w346,w407,w464,w519,w547],[w233,w242,w293,w346,w407,w435,w464,w519],[w233,w242,w346,w407,w464,w519,w547],[w233,w293,w346,w407,w464,w519,w544],[w238,w242,w293,w346,w390,w407,w464,w519],[w238,w242,w293,w346,w407,w464,w518,w519],[w239,w242,w293,w346,w390,w407,w464,w519],[w239,w242,w293,w346,w390,w407,w464,w519,w547],[w239,w242,w293,w346,w407,w464,w518,w519],[w239,w242,w293,w346,w407,w464,w518,w519,w547],[w242,w243,w293,w346,w407,w464,w519],[w242,w244,w293,w346,w407,w464,w519],[w242,w246,w293,w346,w407,w464,w519],[w242,w247,w293,w346,w407,w464,w519],[w242,w260,w293,w346,w407,w464,w519],[w242,w261,w293,w346,w407,w464,w519],[w242,w263,w293,w346,w407,w464,w519],[w242,w275,w329,w346,w407,w464,w519],[w242,w276,w293,w346,w407,w464,w519],[w242,w277,w293,w346,w407,w464,w519],[w242,w281,w293,w346,w407,w464,w519],[w242,w283,w326,w346,w407,w464,w519],[w242,w284,w293,w346,w407,w464,w519],[w242,w293,w294,w346,w390,w407,w464,w519],[w242,w293,w294,w346,w407,w464,w518,w519],[w242,w293,w300,w346,w407,w464,w519],[w242,w293,w301,w346,w407,w464,w519],[w242,w293,w303,w346,w407,w464,w519],[w242,w293,w305,w346,w407,w464,w519],[w242,w293,w323,w346,w407,w464,w519],[w242,w293,w324,w346,w407,w464,w519],[w242,w293,w325,w346,w407,w464,w519],[w242,w293,w328,w346,w407,w464,w519],[w242,w293,w330,w346,w407,w464,w519],[w242,w293,w331,w346,w390,w518,w519],[w242,w293,w346,w390,w407,w464,w519,w527],[w242,w293,w346,w390,w407,w464,w519,w531],[w242,w293,w346,w390,w407,w464,w519,w534],[w242,w293,w346,w390,w407,w464,w531],[w242,w293,w346,w390,w518,w519,w544],[w242,w293,w346,w390,w518,w519,w547],[w242,w293,w346,w392,w407,w464,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 4633 [0xe0b14fe0223e9ee0,0x8e31e15e900fe02,0xde0ce344004401fe,0xe302fe2c00fe05e3,0x4400eec0e433f09,0x61f0e33f0e4b1df0,0x4b1df52eec21161f,0x33ecec0e3664b1df,0xbecec60f53f30eec,0xf0e33f3e4b1dfec3,0xeec3e64f223552c,0xe591df002200440,0x53f1161f61f0e56f,0xe591df3c1e64f3e,0x4f0e53f883385665,0x53f591df591df3e6,0xf0e56f1e591df53f,0x534114124113ee1d,0x550ecec11fecbb35,0xdf0044110e5292df,0x114211290e50e5b1,0xe55b1df5b1dfec54,0xbb102df531e50e30,0xecec3bc0fbbe1fbb,0xe1b0e53e5b1df3b,0xee0f392dfe0fe0f0,0xbb0e7b1df0022110,0xb3b21122115b5b0e,0xe0f667b1df7b1df3,0xf5ce0f3e0fe0f0e3,0xe5cbbbb7b1df7b1d,0x9f0ebb1e7b1dfec0,0xe01e5441e55cbb4,0x50e391df00220044,0x91df3c3e5211290e,0xe53f31e1b1e50e3,0x1df391df53f53f55,0x1b0e51e391df5539,0x40e01ebb6b6b1ebb,0xbb0e491df0022004,0xebbecec2115b5b0e,0x81ebb0e491df3c50,0xfbbbbecec3558833,0xce1df0ebb3e491d,0x50ebb41140206b6b,0x440ececf1fec3b,0x243f0030043f1eec,0xe6b1df0e043f2232,0x8d1df8d1df0e43f0,0x8e1df30eecf7f211,0xdf6b1df0eecfb51e,0xe6b1df3c8e1df8e1,0xf35c5c8833856650,0x4078f0e43f1e6b1d,0x2f0e071df0022004,0xf22321161f61f0e3,0xfe0f2232f1131132,0xf071df2e64f53fe0,0x7e071df3e64f071d,0x383865650af0e32f,0x155225500440ecec,0x5112e1b0e50e3cf0,0x5c441e5111e5221e,0x9e3cf5e53cf3cf7e,0x4407e1b5e51b0e5,0x90e50e481df00220,0x3fbb221e5115ebb,0x81df481df3ecbbbb,0x1b0e55e481df3e54,0xcf2e55e5c3e1b1e5,0x2e52e3cf0e572e54,0x504fe5c40e511e1b,0xe5be3cfbe51e3cf5,0x2c0ee41e1b1e51b3,0x2c3e3de4de34ea4e,0xee29e3de2c9e43e,0x6fe2ae38e50550e2,0x1fe49e3deddde1b0,0xe2c0e150e495e4c0,0x6e41e1b0cfe4c0ff,0x25e98e05e68e011b,0xfe0227e915fe2002,0x81ea3e1c5e19e604,0x2fe1c00fe12200ce,0xe90afe05e800fea0,0x10fe00efe160e025,0xe0be1b2ee01e15e9,0xd1df00fe06e0b09f,0xe601fe08e61e15e2,0xfe005fe400440e02,0x9fe09e602fe2c0a,0xe00bfe18e1b30e02,0x9fe01e15ea5f10f,0xfe160e020e030e02,0xf01e15e5d0efe00e,0xdf004400efc0e42c,0xf71f0eca1df0eba1,0xfba1df92efc21171,0xc33fcfc0e366ba1d,0x3bfcfc31f81f30ef,0xeca1df3eba1dffc,0xefc3e74f226992cf,0xef81df0022004400,0x1171f71f0e091df0,0x81df3c1e74f3e81f,0xe81f8833856650ef,0xf81dff81df3e74f0,0x1df1ef81df81f81f,0x4124114ee1df0e09,0xfc41ffc5b3993411,0x4110e9792df990fc,0x1250e90eda1df004,0xdfda1dffc9411421,0x1df933eab1e5bda1,0x3ba1f5bc2f5b5b8f,0xe93eda1df3bfcfc,0xf892df2bf5b00e1b,0xe5b0e5c1df05e2b,0xf3b3b2112211bbbb,0x2bf1e5b5c1df5c1d,0x1df5c1df6c2bf1e3,0xf7e1df0e6c5b5b5c,0xf0e5b0e5c1df7e1d,0xe01e9441e96c5b49,0xe8a1df002200440,0x1df3c3e9211250e9,0xe81f31eab1e90e8a,0xdf8a1df81f81f550,0xe90e8a1df0e98a1,0xe01e5b6b6b1e5b1b,0xed81df002200440,0xbfcfc211bbbb0e5b,0xe5b0ed81df3c50e5,0xb5bfcfc399883381,0xe1df0e5b3ed81df5,0xe5b41140206b6b0c,0x440fcfcd2ffc3b50,0x8f0060078f1efc00,0xa1df0e078f226227,0xf5d1df0e0b1df0ef,0xf30efca7f2115d1d,0xfa1df1efc51eec1d,0xa1df3cec1dfec1df,0x6c6c8833856650ef,0xf0e0b1df1efa1df3,0x861df00220044078,0x171f71f0ee51df0e,0xaf116110af22621,0x2e74f81f2bf2bf22,0xf3e74f861df861df,0xaf0ee51df7e861d,0x440fcfc38386565,0xe90e5cf019922990,0x11e9221e9112eab0,0x5cf5cf7e6c441e91,0x5e91b0e98e5cf6e9,0x1df0022004407eab,0xe9115e5b50e90e29,0xf3fc5b5be2f5b221,0x91df4e9291df291d,0xc3eab1e91b0e94e2,0xe972e96cf2e95e6,0xe911eab2e92e5cf,0xe91e5cf9904fe6c4,0xab1e91b3e98e5cfe,0xde84e64e2c0ee41e,0xde2c9e4be2c669e4,0x8e90990e20ee29e6,0xedd03fe906fe2ae8,0xe414e4c01fe49e68,0x4c0ffe2cab0e41b0,0x1fe21e417e90cfe,0x8fe2de830e215e1c,0x49e8de1c9e21c1c0,0x4de81ea15e4c01fe,0xe59e80efe4c08fe,0xedc5e2d5e7cf0eac,0xd0d1af13fd3fd3f5,0xcf51eac55d3fd3fb,0xacd3f1edc1e2d1e7,0xdc3e2d3e7cfacb4f,0xcf0dc3f588f0d53e,0xedc1e2ddc2d2dde7,0xf40c91dfc91df551,0xccc0e3660ecc0433,0xf71f404030ecc33c,0xec91dfcc3bcccc44,0xc21181f81f0e33f7,0x8f2cf33f4433f2ec,0x791df99552cf2cf8,0xbc033403366791df,0x61f404030ebc333e,0x791dfbc3bbcbc34f,0xca1df88f2cf33f7e,0x443b211233f33f1e,0x3e2c01fe2991ebc1,0x911fe2c2244225e9,0x1fe29ea8e2c01fe,0x2990e23227e92299,0x98f080f03fe90ffe,0x5fe25e9211079f1e,0x27e1b2244223e2c0,0xe29e8de2cde40dfe,0x91e171df03fe2998,0xdf2e900fe25e1b5e,0xf2e7c1e25e98e171,0x1f51fcc51f3c1e51,0xe50ecc0e51f1555,0x51f0e71f88338566,0x51f0ecc0e51fcc7e,0x4eae1df071f71f0e,0x6f21181f81f0e56f,0xdfee1df8cfee1df5,0x2f3c1e42f2e8cee1,0xbc2833856653cbc4,0xf342f42f1332330e,0x4e42fbc7e42f0e61,0xe1df091df61f0ebc,0xdf8cfee1df56f4e9,0xe211256f56f1e091,0xe90e20221b1b02f,0x5f0de1b0ffe28e1b,0x109cf1e1b03bf1eb,0xe52eac1e25eb5f21,0xaf6e98e52ee31df1,0xc5ac2e5331e93af2,0xee31df55ac24fdea,0xe5955bee31dfbe51,0xf24e1b7e57e21e91,0xea71dfde50efe24c,0x6cf2e2ae9be25e5b,0xe1b1df01fe90efe2,0x550e2003fe25e98,0xfde50dfe25e1b8e5,0xe2b9f2e1b0e5f72d,0x990e2003fe25e51,0x1fe90dfe25eab8e9,0xeab082dfabab19f0,0xecd0e41e25e91e20,0xa2df242e28334110,0x2df445e20c0c4423,0x41166ecd2e20e44a,0x60fe1df1e245e24,0xe1df3e08e11eabbe,0xbab4e1abab551e0f,0xe20ee2abab7e1ca,0xe510fe23228e5055,0x90f050e63f501e2b,0xe521100e90f182df,0x56640e00f0e41e25,0xc440e2acf241e25,0x22e40a2df445e20c,0x230e244115e00f0e,0xbb351415531e233e,0x8f411410ecc14fcc,0xc4fbc5b39131493a,0xcee14114a8f10ebc,0x8fe1ce81144117e4,0xf1df9e80efe4c0,0x3e51e08e13e59e03,0x559e1c556e10f1df,0x9ead0abab0e20ee2,0x1e2beab0efe21e0,0xb1ec5f00eadbcfad,0xcee11e25ead2110a,0x144114410ea117e4,0xb3b9ea0efe4c11fe,0xb3e07e12e3bbe063,0x3b3b5e11e1b000e3,0x9f0e1bcdcdde74e0,0x9c1e49e20f50e1b6,0x1b6e7ccfee74e21e,0x1b0e20fdcf20f55e,0x20f29c9c24c1df2e,0x99e033b3b0e1b25e,0x10e3b3e91e08e13e,0xe909de74e01e3b5e,0x9223e52f88e96bf0,0x92e7ecfee74e210e,0xfcf52f52fe11dfee,0xf25e929c9c20e52f,0x6e93e941df090e52,0x925e1b8e959f0e90,0xe3b89f3b3c3e910e,0x82df993b26f3b5b6,0x29f2e1bd7f02fe9a,0xf1b555b3c982df5b,0x51e1b1e92e1b882d,0x9e52e601df3e5dc5,0x4af0e9882df2e933,0xe601df2e5ac530e9,0x6fb8fac5b1e91e51,0x51e601df55ac65f8,0x1df550e907f0e98e,0xfe01e91e5955be60,0x7f68f58f32fe2c04,0x2d1dfbe05e2ca7ff,0xfe1cbe006fe1ce1b,0xf3e9be04e12e3b02,0xfe1cbe00ffe1402d,0xdf3e5ee01e15e902,0x2fe1cbe00efe1502,0x3d1dfee01e15e50,0x1cbe00cfe10eab2e,0xdfcc55e11e4d02fe,0x9c2df550bb1dfbb1,0x1e50e355660e5155,0xfbbbb40406e1df53,0x3bcccc3be3fbbc6,0x13ebb90e56ebb1df,0xe51b07f1b54450e,0xeabbe51e331df2e2,0x2fe331df550afe20,0x91dfbc95e200fe50,0x93e5b03366891df8,0xb5b49907d1df931e,0xbbcbc3b75f5b85f5,0x1b07f1b57e891df3,0x191449211255991b,0x1dfdb1df3b3b0e91,0x9f0cc2dfbbd9f0db,0xf0e3d9fd9f0e61ed,0xdb1df7cd9f3d9fd9,0xed9f02bb20db1df,0xdfe0fe0f0e7cbbbb,0x2115b5b0ebb4edb1,0xf49fb8f49f5b2112,0xfa91df3b3b7cbb49,0x1df3e5b03366a91d,0xf8c9d1df39d1df9d,0xe9d1df0a91dfa91d,0xdfbc0e8c5b5b25b2,0xe5bb8f49f5b5ea91,0x8c5b21122110ebb1,0xfe0de850e0604fe0,0x802fe1cbe06e6b01,0x180e035e904fe09e,0x2fe1cbe0ae6b05fe,0xe035e504fe09ea0,0xcbe09e11e602fe18,0xe0604fe09e602fe1,0x1cde07e3de0de350,0xb5e904fe09e302fe,0x5e90efe00dfe15e1,0x5e5ae01e0b5e01e1,0xfe1cbe00ffe15e1b,0x50e3bde01e15e502,0xbee03b3b9e11e1b0,0xe82e163e1c9e11e3,0x2fe1c02fe12200a,0x3e141df2e19e25e8,0xe500e5aa2df8e505,0x5d5f5520e515e1b8,0xe5d5f47fd5f22f0e,0xf392dfd5fbb1e1b1,0x5192df55d5f27f99,0x5092df2e5292dfae,0xf82dfbbe7f2e1b0e,0xb1e51b1e5bbbb22f,0x5e9ae01e0b5e01e1,0xfe1cbe00ffe15eab,0x3b6e98e01e15e902,0x3e9ce05e3b4e180e,0xbe13111e73e1c9e1,0xfea02fe1c02fe122,0xdf8e9093e4d4e100,0x915eab8e900e9ba2,0xe5f3c0e9e5f9920e,0xf5b1e4d1e9e5f57f,0xe5f37fa4f892dfe5,0x9792dfae9692df99,0x4d592df4d4d28f5e,0x7e95b3c492df5b0e,0x225e509fe01e4d,0x5e19ea0cfe013fe2,0xe12200ce81e63e1c,0xe800fe602fe1c00f,0xe180e025e50afe05,0x5de03e1c5fae00ef,0x44111e63e1c6e15e,0x4fe1cde11e602fe1,0xb5e504fe04e1de60,0x2fe1cbe00dfe15ea,0x1df6e58e01e15e50,0xc3e05e1553e11e0f,0x1e63e1c6e15e57e1,0x8f8e11e605fe1311,0xfe16e604fe1c4e10,0x2be13111e73e1c06,0xfe602fe1c04fe12,0x5ca2df0e5de74e10,0xe9c2280e528e500e,0xfae7b92dfee74e21,0x90f50e5af550e7ac,0x9c20e90fa92df90f,0x9fe00e90f25e529c,0x828fe0ce82200220,0xbe14e5c3e1c5e19e,0xfea02fe1c00fe122,0x43e1c2e11e22e100,0x5e15e3de17e31e14,0xfde0ce15e304fe1c,0x8e1abab9901efe1d,0xeab9e1c3e011abab,0x16e32e163e1c6e13,0xc4e136f116e301fe,0xe1c07fe15e304fe1,0x4fe12200ae32e163,0x1e2ae15e302fe1c0,0x1dfab1df51f3c3e5,0xab4e5050454550ab,0x1f4040e50e71f31e,0x20ab1dfab1df71f7,0x4eab1df02ee9f025,0x1bf9f1b5211290e5,0xdf8b1df42f3c3e95,0x3e90901e1b1e98b1,0xf4990550e61f3494,0x98b1df8b1df61f61,0xbf9f1b54e8b1df4e,0xbcccc211255991b1,0x5500eb91df3c50eb,0x384ebb0bb06bbb6b,0xbb4040cccc355883,0xbb20b91dfb91dfbb,0xbb4eb91df020bb02,0xce1df5b2115b5b0e,0xebbce1dfce1df6af,0xccd4fcc3b58806b0,0xbcbcf92df411400e,0x5b0e781df3c50e5b,0x6b3e5b05b083381e,0x4040bcbc1e5b6b5b,0x20781df781df5b5b,0xce1df5b5e781df20,0x392110ebb1e5b6af,0xbc46fbc3b536b330,0x18fe4114f92df00e,0x5e4cde850e465e4c,0xe09e809fe4c0a2df,0xe404e63f0e021ff,0xfde07e163f6e05e1,0xeab12fe71e15e63,0xe49ead00eabda2df,0xe72a2df77221e9c3,0xa2dfad50e73a2dfa,0xab0ec8fabab0ead1,0x40eab25ead29c9c2,0x30e41ea15e4c17fe,0x4a2df7e4c8e6b0e4,0x1b15fe29ea05fe4c,0x7e1b0e260e20221b,0x5a2df20f0be1b8e2,0xdc1df1e1b00e20f,0x29919fe25e20f211,0x98e2990e23227e92,0xf6a2df52f0ed01fe,0x1bfe25e921100e52,0xe98e25e1b7e92299,0x1e218f2e1b5bf01f,0xb2e0213fe01e25e9,0xf09fe063e03e10ea,0xea1ffe01e15e3d1d,0xcfe0ce2c00440e02,0xe80f5e017fe19ea0,0x2e80f4e04e16e1b4,0xfe71e15e80f06fe0,0xa2df0e1b6e766f0a,0x1b1e21e17f00e1be,0x77a2df7720e1b18e,0xe1b7bf0eb5f93bce,0x25eb5f29c9c217f2,0xe1220e516fe00e1b,0x1e15e505fe037e04,0xe0ce84400441ffe0,0xdf30ecc58f9e812f,0xecc4040fb51e5d1,0x5d1dfcc2020cb1df,0xecc25500ecb1df3c,0x83385660e52043f0,0x3f4ecb1df037c7c8,0x211ec1dfec1df0e4,0xf78f78f1cf78f43f,0xc51e8d1df30ebc68,0x20991df0ebc4040b,0x991df3c8d1dfbc20,0x3203b0833856650e,0xf38c8c3bcbc23303,0xf1cf78f43f5e991d,0x211243f43f1e0b1d,0xc5e1c01fe1b17fe,0x8de1cce80c0c220c,0x2e9cf8e016fe19e,0x3e10e20e035e9ce,0x76f0afe71e15e9de,0xdf0e9ce74c2df8e7,0x9c3e238e900e9fa2,0x8f1b3b7af2e9221e,0x25e929c9c248f0e9,0xc01fe916fe20e98f,0x1c6e0c0e235e95e1,0x200e92ffe09eade,0xe7dde05e180e020e,0xe408eed2ffe01e15,0xe01e15eedde03e10,0x3e10e20e035e52ff,0x5c2ffe01e15e5de0,0x5e5dde05e120e06e,0xe0200e931fe01e1,0x15e7dde05e120e03,0xacdc06feac5ac51e,0x1e92e51e501df0d5,0x5e5d5e501df0d50d,0xacf6f0eac3ac5e7d,0x7d5d5dce501df5ac,0x40e0fe0f1e7d1e5d,0xfb61df2e51f71f40,0x6e51f0232f20b61d,0x61df0e32fbeb61df,0x1151132f22521128,0xaf1af0af32f2232f,0xcccc383865650af0,0xe5050df050dfbe7c,0x12eab0e5ce050dfa,0x441e5111e5221e51,0x7eab6e51b2af1b5,0xf3ccbbbb45fbb404,0xe9f2520c71dfc71d,0xebb90e59ec71df7e,0x1b4af1b5221e5115,0xf550cfe7c3eab2e5,0x50df05fe51e050d,0x40e511eab2e503fe,0xab3e51b1b3af1b55,0x6c0df5eacb8fac1e,0xf3eac7e33e86c0df,0xc5ac5e31e83e6c0d,0x4fe6c0df888cf2ea,0xf5ac7e39e82e3830,0xf1d1df588f0d0d07,0x3d6f5e31e80e5c0d,0xbd0dac0d6aff92df,0x3e82e5c0df5aca8f,0x4fe5c0df4e857e3,0xfe2c57e39e82e383,0x4ea06fe2c02fe411,0xafe8]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w242,w293,w346,w393,w407,w464,w519],[w242,w293,w346,w401,w407,w464,w531],[w242,w293,w346,w407,w412,w464,w519],[w242,w293,w346,w407,w413,w464,w519],[w242,w293,w346,w407,w420,w464,w519],[w242,w293,w346,w407,w423,w464,w519],[w242,w293,w346,w407,w424,w464,w519],[w242,w293,w346,w407,w425,w464,w519],[w242,w293,w346,w407,w434,w464,w519],[w242,w293,w346,w407,w436,w464,w519],[w242,w293,w346,w407,w440,w464,w519],[w242,w293,w346,w407,w441,w464,w519],[w242,w293,w346,w407,w443,w464,w519],[w242,w293,w346,w407,w444,w464,w519],[w242,w293,w346,w407,w457,w464,w531],[w242,w293,w346,w407,w464,w471,w519],[w242,w293,w346,w407,w464,w472,w519],[w242,w293,w346,w407,w464,w494,w519],[w242,w293,w346,w407,w464,w501,w519],[w242,w293,w346,w407,w464,w505,w519],[w242,w293,w346,w407,w464,w506,w519],[w242,w293,w346,w407,w464,w511,w519],[w242,w293,w346,w407,w464,w512,w519],[w242,w293,w346,w407,w464,w514,w519],[w242,w293,w346,w407,w464,w515,w519],[w242,w293,w346,w407,w464,w518,w519,w527],[w242,w293,w346,w407,w464,w518,w519,w531],[w242,w293,w346,w407,w464,w518,w519,w534],[w242,w293,w346,w407,w464,w518,w531],[w242,w293,w346,w407,w464,w519,w524],[w242,w293,w346,w407,w464,w519,w530],[w242,w293,w346,w407,w464,w519,w535],[w242,w293,w346,w407,w464,w519,w536],[w242,w293,w346,w407,w464,w519,w538],[w242,w293,w346,w407,w464,w519,w539],[w242,w293,w346,w407,w464,w519,w541],[w242,w293,w346,w407,w464,w519,w542],[w242,w293,w346,w407,w464,w519,w543],[w242,w293,w346,w407,w464,w531,w551],[w242,w293,w346,w407,w464,w531,w552],[w242,w293,w346,w407,w464,w531,w553],[w242,w293,w346,w407,w464,w531,w554],[w242,w293,w346,w407,w464,w532,w547],[w242,w293,w346,w407,w464,w532,w553],[w242,w293,w346,w407,w464,w533,w547],[w242,w293,w346,w407,w464,w533,w551],[w242,w346,w407,w437,w464,w507,w519,w547],[w242,w346,w407,w445,w464,w502,w519,w547]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 1109 [0xe87e51dfedd10fe2,0xe2c10f4117ce407f,0xfe4c741110f4207f,0xe4ab0e41b0e4118,0xc9e29e67e26e43e5,0xe609fe1c02fe21c1,0x63e4c0cfe402fe8a,0x2fe8ae611fe4c9e,0x50c2df06fe512fe2,0xb7b2dfabab51e23e,0x25eab00fe52e20ea,0x1e8af004feab19fe,0xed8f0eab2e200e6f,0xe22eab2e232e2ab0,0xe4c12fe16e27eab2,0xe60ffe4c2211ce63,0xdf1e5ae14411441a,0x44e5f8f0bff8f992,0xcc2dff8fbb3e4d05,0x6c2df55f8f96fc7f,0x2df2e59c2df03fe5,0x4d5505ab2df3e51c,0x2dfbb0e4d9b2df4d,0x5eabee50ebb4bf8b,0x6f0afe71e4d20e51,0xab02fe77c2df0e7b,0xf970f0eabac2df0e,0xbb2df0eab38f0e8a,0xab0e361df1eab0ab,0x3e402fe8af29c9c2,0x10fe40eab0e21e9c,0xae611fe4c9e63e4c,0x10fe2ae6b0e430e4,0x1e21e50ea5f06fe5,0xfe52e2a9f1e9af05,0xa6f0afe7be232200,0xdfce55e78c2df0e7,0x1e50ea51df2e5bc2,0xaf1bd0f5505cb2df,0x1fe529c9c2c9f0e9,0xe9af0e21e9c3e230,0xc08fe49e2ae66e00,0x7ae24422de509fe2,0xfe1c04fe704fe29e,0xfe4ae0c0e23de50d,0x400fe2c10f411701,0x915fe4c741110f6e,0x11b1e413e43eab54,0xc1c1e2de3be2440e,0x3dea06fe1c02fe21,0xde37e4c0cfe402fe,0xe102fe3dea06fe4c,0x1fe31e1223e4c12f,0x1e14411e306fe4c0,0x37e4c10fe4ee35e4,0x6b0e41e306fe4cde,0xfe2de4ee35e41e,0xe41e306fe2c08fe4,0xfe2de7ee35e41e20,0x1e30afe1c04fe700,0xfe2ee35e21e0c0e2,0x6fedd01fe37e910,0xfe3669e401fe3ee9,0x6fe2c02fe43e2c03,0x31e67e202fe3de60,0x2fe21c1c3e203fe,0xe402fe3de606fe1c,0xc03fe31e63e4c10f,0x1df02fe3de606fe4,0x2f61f40407e1df7e,0x20961df961df2e4,0x961df0e42f3bcbc2,0xe51df1af0af32fbe,0x2112383832f32f5e,0xc2230e42f113223b,0x50df450dfbe8cbcb,0xaf1b5ce450dfae94,0xe9228e1b7e91b1b2,0x2e9111e9441e9111,0x3bc5b5b54f5b4990,0x1df8e9a81dfa81df,0xe91b1b4af1b58ea8,0x11e922921123e1b3,0x50df990cfe8c2e91,0x1fe450df07fe91e4,0xb4e92e1b3af1b550,0x20efe19910e944e1,0x2fea08feeb04fe12,0x1b5edd0efe107e80,0x302fe606feeb04fe,0xeb04fe1220ffe17e,0x5e21e12215e806fe,0xfe1220efe11e21e1,0x22102fea06feeb04,0x2fe11e67e11e21e1,0xe606feeb04fe1220,0xfe11e67e107e802f,0x606feeb04fe12202,0xbe11e21e122102fe,0xeeb04fe1229e15e3,0x3be107e302fea06f,0xfeeb04fe1229e15e,0xe15e21e12215e306,0x9e17e31e67e11e21,0xfe606feeb04fe122,0x11eeb0efe107e302,0x4e13e906feeb02fe,0x70e11b2e1ab2e122,0xfeeb04fe12215fe1,0xab1e10e43e13e906,0xe11eeb11fe11b2e1,0x2e11e1b06feeb02f,0x1711e44e18192e15,0x6feeb04fe12215fe,0x1b192e152e11e1b0,0xfe11eace1443e1,0x10c0c111ea111eeb,0x2e100fea04feebae,0xbde11ea7e13e71e4,0xea04feeb00fe11ee,0x15e8ee17ea1e101f,0x81e10c0c111eeb7e,0xe15e804feeb3e16e,0x5e8be13e72e16e42,0xfeeb00fe11eeb5e1,0x21102fe81e16e804,0x119ed91df55f6e42,0x6e2ac2df24433862,0x11e245e244115e9c,0xee91dfb3f4e4220e,0xf4230e2446445119,0xe9c5e236e244bc2d,0x7]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 348 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w18,w242,w293,w346,w407,w464,w519],[w1,w18,w242,w293,w346,w407,w464,w519],[w3,w18,w242,w293,w346,w407,w464,w519],[w3,w242,w293,w346,w407,w464,w519],[w6,w18,w242,w293,w346,w407,w464,w519],[w9,w18,w242,w293,w346,w407,w464,w519],[w13,w18,w242,w293,w346,w407,w464,w519],[w18,w42,w242,w293,w346,w407,w464,w519],[w18,w42,w293,w346,w407,w464,w519],[w18,w47,w242,w293,w346,w407,w464,w519],[w18,w57,w242,w293,w346,w407,w464,w519],[w18,w69,w242,w293,w346,w407,w464,w519],[w18,w69,w293,w346,w407,w464,w519],[w18,w73,w242,w293,w346,w407,w464,w519],[w18,w82,w242,w293,w346,w407,w464,w519],[w18,w115,w242,w293,w346,w407,w464,w519],[w18,w126,w242,w293,w346,w407,w464,w519],[w18,w130,w242,w293,w346,w407,w464,w519],[w18,w142,w293,w346,w407,w464,w519],[w18,w185,w242,w293,w346,w407,w464,w519],[w18,w185,w293,w346,w407,w464,w519],[w18,w218,w242,w293,w346,w407,w464,w519],[w18,w228,w242,w293,w346,w407,w464,w519],[w18,w242,w275,w293,w346,w407,w464,w519],[w18,w242,w283,w293,w346,w407,w464,w519],[w18,w242,w291,w293,w346,w407,w464,w519],[w18,w242,w293,w294,w346,w407,w464,w519],[w18,w242,w293,w346,w390,w407,w464,w519],[w18,w242,w293,w346,w402,w407,w464,w519],[w18,w242,w293,w346,w407,w410,w464,w519],[w18,w242,w293,w346,w407,w445,w464,w519],[w18,w242,w293,w346,w407,w458,w464,w519],[w18,w242,w293,w346,w407,w464,w466,w519],[w18,w242,w293,w346,w407,w464,w507,w519],[w18,w242,w293,w346,w407,w464,w518,w519],[w18,w242,w293,w346,w407,w464,w547],[w18,w293,w346,w407,w437,w464,w519],[w18,w293,w346,w407,w464,w502,w519],[w21,w42,w242,w293,w346,w407,w464,w519],[w21,w57,w242,w293,w346,w407,w464,w519],[w21,w69,w242,w293,w346,w407,w464,w519],[w21,w82,w242,w293,w346,w407,w464,w519],[w21,w115,w242,w346,w407,w464,w519],[w21,w218,w242,w293,w346,w407,w464,w519],[w21,w228,w242,w293,w346,w407,w464,w519],[w21,w242,w293,w346,w390,w407,w464,w519],[w21,w242,w293,w346,w407,w464,w518,w519],[w21,w242,w346,w407,w445,w464,w519],[w21,w242,w346,w407,w464,w507,w519],[w28,w242,w293,w346,w407,w464,w519],[w31,w42,w242,w293,w346,w407,w464,w519],[w31,w47,w242,w293,w346,w407,w464,w519],[w31,w115,w242,w293,w346,w407,w464,w519],[w31,w130,w242,w293,w346,w407,w464,w519],[w31,w142,w242,w293,w346,w407,w464,w519],[w31,w159,w242,w293,w346,w407,w464,w519],[w31,w185,w242,w293,w346,w407,w464,w519],[w31,w228,w242,w293,w346,w407,w464,w519],[w31,w242,w283,w293,w346,w407,w464,w519],[w31,w242,w293,w331,w346,w407,w464,w519],[w31,w242,w293,w346,w407,w464,w502,w519],[w31,w242,w293,w346,w407,w464,w507,w519],[w32,w242,w293,w346,w407,w464,w519],[w34,w242,w293,w346,w407,w464,w519],[w35,w69,w242,w293,w346,w407,w464,w519],[w35,w73,w242,w293,w346,w407,w464,w519],[w35,w115,w242,w293,w346,w407,w464,w519],[w35,w126,w242,w293,w346,w407,w464,w519],[w35,w142,w242,w293,w346,w407,w464,w519],[w35,w155,w242,w293,w346,w407,w464,w519],[w35,w185,w242,w293,w346,w407,w464,w519],[w35,w218,w242,w293,w346,w407,w464,w519],[w35,w242,w275,w293,w346,w407,w464,w519],[w35,w242,w293,w331,w346,w407,w464,w519],[w35,w242,w293,w346,w407,w437,w464,w519],[w35,w242,w293,w346,w407,w445,w464,w519],[w36,w242,w293,w346,w407,w464,w519],[w37,w242,w293,w346,w407,w464,w519],[w38,w242,w293,w346,w407,w464,w519],[w42,w69,w242,w293,w346,w407,w464,w519],[w42,w73,w242,w293,w346,w407,w464,w519],[w42,w115,w242,w293,w346,w407,w464,w519],[w42,w126,w242,w293,w346,w407,w464,w519],[w42,w185,w242,w293,w346,w407,w464,w519],[w42,w218,w242,w293,w346,w407,w464,w519],[w42,w242,w275,w293,w346,w407,w464,w519],[w42,w242,w293,w346,w407,w445,w464,w519],[w42,w242,w293,w346,w407,w464,w519,w547],[w42,w242,w293,w346,w407,w464,w519,w551],[w42,w293,w346,w407,w464,w519,w544],[w47,w69,w242,w293,w346,w407,w464,w519],[w47,w218,w242,w293,w346,w407,w464,w519],[w47,w242,w293,w346,w407,w464,w519,w551],[w47,w242,w346,w407,w464,w519,w547],[w57,w115,w242,w293,w346,w407,w464,w519],[w57,w142,w242,w293,w346,w407,w464,w519],[w57,w185,w242,w293,w346,w407,w464,w519],[w57,w242,w293,w331,w346,w407,w464,w519],[w57,w242,w293,w346,w407,w464,w519,w544],[w57,w242,w293,w346,w407,w464,w519,w547],[w66,w242,w293,w346,w407,w464,w519,w547],[w69,w115,w242,w293,w346,w407,w464,w519],[w69,w130,w242,w293,w346,w407,w464,w519],[w69,w185,w242,w293,w346,w407,w464,w519],[w69,w228,w242,w293,w346,w407,w464,w519],[w69,w242,w283,w293,w346,w407,w464,w519],[w69,w242,w293,w346,w407,w464,w507,w519],[w69,w242,w293,w346,w407,w464,w519,w547],[w69,w242,w293,w346,w407,w464,w519,w553],[w69,w293,w346,w407,w464,w519,w544],[w71,w242,w293,w346,w407,w464,w519],[w73,w228,w242,w293,w346,w407,w464,w519],[w73,w242,w293,w346,w407,w464,w519,w553],[w73,w242,w346,w407,w464,w519,w547],[w82,w115,w242,w293,w346,w407,w464,w519],[w82,w142,w242,w293,w346,w407,w464,w519],[w82,w185,w242,w293,w346,w407,w464,w519],[w82,w242,w293,w331,w346,w407,w464,w519],[w82,w242,w293,w346,w407,w464,w519,w544],[w82,w242,w293,w346,w407,w464,w519,w547],[w88,w242,w293,w346,w407,w464,w519,w547],[w115,w218,w242,w293,w346,w407,w464,w519],[w115,w228,w242,w293,w346,w407,w464,w519],[w115,w242,w293,w346,w390,w407,w464,w519],[w115,w242,w293,w346,w407,w464,w518,w519],[w115,w242,w293,w346,w407,w464,w519,w551],[w115,w242,w293,w346,w407,w464,w519,w553],[w115,w242,w346,w407,w464,w519,w547],[w116,w242,w293,w346,w407,w464,w519],[w117,w242,w293,w346,w407,w464,w519],[w126,w159,w242,w293,w346,w407,w464,w519],[w126,w228,w242,w293,w346,w407,w464,w519],[w126,w242,w293,w346,w407,w464,w502,w519],[w126,w242,w293,w346,w407,w464,w519,w544],[w126,w242,w293,w346,w407,w464,w519,w553],[w129,w242,w293,w346,w407,w464,w519],[w130,w155,w242,w293,w346,w407,w464,w519],[w130,w218,w242,w293,w346,w407,w464,w519],[w130,w242,w293,w346,w407,w437,w464,w519],[w130,w242,w293,w346,w407,w464,w519,w544],[w130,w242,w293,w346,w407,w464,w519,w551],[w132,w242,w293,w346,w407,w464,w519],[w133,w242,w293,w346,w407,w464,w519],[w134,w242,w293,w346,w407,w464,w519],[w135,w242,w293,w346,w407,w464,w519],[w136,w242,w293,w346,w407,w464,w519],[w142,w242,w293,w346,w390,w407,w464,w519],[w142,w242,w293,w346,w407,w464,w518,w519],[w142,w242,w293,w346,w407,w464,w519,w551],[w142,w242,w293,w346,w407,w464,w519,w553]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 348) (nx := stop_x_8) (decHints stop_P 8384 [0xa0e0601fe02e80e0,0x1fe00e338f1e300,0xe31e030f0e040f,0x6b6b3e07e1392f3,0x9e312fe03e14e31e,0x31e600fe02ea0e0,0x66e0be1b9f0e180e,0xf0e0bd0e0f0f600e,0xb001e63e06e100a0,0xe09e612fe08e16b6,0x440044be0db0e070,0xb5e071e4004400,0x4400448e0e1f0e,0x41e0441e0be40044,0xfc1fb0f12fe08e14,0xb0db0b05e101f50,0x46064a02e931df2e,0xe0b0e7184303480a,0xb03e40404042e02,0x9e0b931df931df0b,0x60fc0f21fde931df,0xb0e02112211211f,0xe0082df5e062f0e0,0x1e0f72df61e0aaf2,0xf81e08cf31e05bfa,0xe131f3e1e7f0e17b,0x44004400448e072,0xe1441e0441e0be40,0xf03f83ff2f12fe08,0xfe02e60e05e173,0xe118f0e180e031ea,0xe0aa0066d2f64e0b,0x6e10002f0e0a1f0,0xe08e16b6b001ea3e,0x601fe05e39ea12f,0xe00e848f1e800a0e,0xf300a2f0e0f5f01f,0xb3e07e10e80033b4,0x2fe03e14e81e06b6,0x8e8cb00330e09e81,0xe380f0e0a5f01fe0,0xa0e065e0ee1cb306,0x1fe0db2e338f5e3,0xe2b0e02b2b002b2b,0x9e314fe01e2b1e13,0x6f6e00e30cb3db00,0x2b33c6f2e3026f08,0xe611df006d1e302b,0x1e611df00be36301,0x1df0e385f3e32020,0x330e09e300fe61,0x1e30e034f0e01cf,0x2e15e344004401fe,0x3a0e06ce0331e033,0x44be0db2e379f5e,0x110e3be03e14e31e,0x34ee300fe01e165f,0x3f4e344f3037b2df,0x9f60f50f4af27f50,0xa3e650dfebfebf59,0x32b41e35c5c6e35e,0xe300e320e36bf01e,0x3f6e32ea2e650df0,0xdff3f5ca3f5c75fe,0x30e5c6e33ea3e650,0xa4f3e31ea3e650df,0x62e3de650dfaa0e3,0x8ea7b00660e06e3,0x8f0e07b602e602fe,0x1e64e0ee19cf0e0d,0xdb2e1b9f2e180e03,0x2b2b003e2b02fe0,0x4fe01e2b1e12b2b0,0xe607b6db009e61,0x8f036f0637f2e66e,0xdf006d1e602b2b10,0xdf008e632e61ed41,0xf0e202020201ed41,0xe6aed41df3e622d4,0xe0eb2df00770e09,0xe601fe01e60e0e2f,0x1e0664e400440e02,0x2e180e031e6be066,0x1e6be0db2e129f,0x1f4f5e167e08e144,0xc2df64ee600fe01e,0xdf973f4e612f606e,0x6f11f01f9c2df052,0x63e160dffbffbf9d,0x62b41e66c6c6e85e,0xe600e620e6a7f01e,0x5f6e82e62e160df0,0xdf15f6ce4f6c45f0,0x30e6c6e83e63e160,0xc7f3e81e63e160df,0x3e6ae160df2e60e8,0x770e02e62f0e06e8,0x48e072e00b5e0300,0xdb4e400440044004,0x4004400440044be0,0x441e09e71e1773e,0xe104f1ce08e1441e,0xfa3f54f09f00fe01,0xd2df22aa2005e1e4,0x8e21ea0e2c2f0e26,0x209b60e202e770df,0x52f22098f220aa0e,0xdf3e2f7f2e22b5e2,0x80e230e20e02e770,0x202ea01e770dfde2,0x770df770dfbe235f,0xde770df607e263e2,0x28d2df22882009ea,0xaf8e21e80e241f0e,0x20f220b5f2202eb,0xe22b4e24e88b30e2,0x60e22ebaf3e24bf2,0x1ebaf5e28e8a0e2,0xbaf5e24e82e266f2,0xfebaf2e2337e2baf,0x2e04e6d84f09e800,0xf1e6d0e744040404,0xb31e2b06201e711d,0xd1e711df00db37e2,0xf76f00fe711dfbe6,0xe05e10f15ff3f87,0x3edb0e00b0e02edb,0x48e072e02f2df0e0,0xe0ae400440044004,0xe180e030e0a0e065,0x2b2b0e0db2e1e7f2,0x4400447e02b2b1e0,0x1ce03e73e4004400,0x6fb6f00fe01e139f,0xedb005e105fe3fa,0x42e02e6dc3f2e6d0,0xaaf002e2b4404040,0x7e6d31e6d066d01e,0x6fdb8e6d1eaaf003,0xf55f00feaaf1edbf,0xa0e05edb45f75fb3,0x9b602fe08e69b00a,0xdf0e0c5f0e0aa1e0,0x31ea00fe063e1dc1,0xdb2e118f2e180e0,0xe08e12b2b002eabe,0x38b00880e09ea12f,0xed0e063f01fe08e,0x32e10e81e08b31e,0x848f5e8a0e0601fe,0xe81e02b2bbe0db2e,0x73e09e812fe03e15,0xe0b2f0e0623df007,0x440e02ea8e06e70,0xade025f0e02b6e40,0x31ea4e0ce144001e,0xdb2e1a9f2e180e0,0x3e09ea0afe02ea5e,0xf1f0e0a23df0077,0xe84400448e06e70e,0x4de077f0e02b4e15,0xe065e07e14e81e04,0x9e0db2e8c9f5e8a0,0xb3e09e804fe04e8,0x448e0e1f001e70e0,0xe034e40044004400,0x1441e0448e04e6d4,0x22002200225e0ce,0xf1ee0db2e12b3e20,0x57f47f00fe01e10b,0x31f3e05e1d6f99f,0x400448e072e00b0e,0x5e4c3f4e40044004,0x445e02b0e02e84f,0x182df1ce0be1441e,0x22002200225e04e1,0xfe0db2e173e200,0xe1052df27f19f3bf,0xb23df3bf5f2f0e35,0xf761df547f21fb0f,0x842e83e150df761d,0xea1e8b1f808d33df,0x7c55fb6f7c7c6e85,0x83e150df76f7c09f,0xea8846f8082b840e,0x3e150df30e7c6e83,0x8d7f3e83ea0820e8,0xe82ea05fe150df3e,0x328f366db2e888f3,0xea0067e2c9e47e83,0x30f0e4a2f0f0f602,0x5e4db40064e2cce4,0xe2c7e426f2e437f6,0xe4007fe2c06fe44,0xe2c9e404fea80e43,0x4f5f00ea4e6d2f66,0x1e65e2cce440f0e,0x1e2c7e486f2e46e6,0x48ae609fe2c06fe4,0x2e490dfbe2be430e,0xe293f2007b626e6,0x9af0e2a43df223e6,0x1e490df8e290f220,0xf202b4e269f204e6,0x490df490dfbe2fc,0xe601e2a8f7e23e60,0xe289e603fe490df1,0xc02f5e2c9e4be230,0x2e80032e2ca0f0e2,0xc08f3e2cae492f30,0xc6f35e4db40033e2,0x60bfe2c06fe4be2c,0x1f5e2c9e409fe8a4,0x3b4f31e2cbd0e2ca,0xc36f3e2cae40e84e,0xe4be2c6e301e34e2,0x2e3a2e308fe2c06f,0x2e550dfbe203fe36,0x326e3ad2208af220,0x223e30e224f200cb,0x1e550df8e2153df,0x259f202e32e2dcf2,0x50df550df8e22b4e,0x1e2bcf3e23e33e25,0x2e2a2e308fe550df,0x3df19f983f04fe36,0x61df957fc0fc1fc2,0x5e63e750df661df6,0x3df346e314f306e3,0xf8cb3fa6f8c8c345,0xe63e750df87f8c54,0xe8c0e346e304e33,0x302e31e63e750df3,0xdf2e60e3e6f3322e,0x2e328f36603fe750,0x33c4f2e3db6e34e6,0xf00182df070dbdb0,0xe7440404042e070b,0xf6d39f04b4b2b110,0x21df006d004f00f6,0xf404d4f0ccf401e5,0x7117489f4485f0ec,0x8f201e521df0796f,0x265f0bcf202f4f0a,0xd7fee521df0e91f2,0x1144114c7fa4fe6f,0xb46baa4e61e2c2e4,0x2e62e131df0e7446,0xf4466f4dcf41e66d,0x1fe131df3e644cc,0x6b1e2c1e48e63ce6,0xd0df1e7884e346b4,0xd1e3435f4fcf42e5,0xe5d0df0e3ecf3e36,0xe70e0ee366e306f,0xe0300e70e07a2df0,0x75e15e322002204f,0xe350e069e033001e,0x1b225e04e302fe08,0x8b2df32ee3de01be,0xf0e55c0e51e37303,0xe52e190df3e5fa2d,0x1e300e341e353e38,0xdf0e3701e3192df2,0xdf1e56e32e52e190,0xe31e51e190df5a82,0x4e35e51e190df555,0x2e3be190df0ea0e5,0xab2df00e70e06e36,0x5e904fe0600e70e0,0xe066001e77e20022,0xe706fe180e031e68,0x6de06e1223e97e06,0x7f1df06fc2df62ee,0xc2df0e96c0e9661e,0xe88e92edc0df3e96,0x2df2e900e641e693,0x2edc0df0e672e929,0xdf958f1e96e82e6,0xc0df995e81e61edc,0xdf3e67eab5e91ed,0x1df8e76e83e68edc,0x41df4e70b7e71e44,0x432e760e70441df4,0x8fde441df02fe734,0x211258fa82df07f6,0x903df00e70e02112,0x5e504fe0a00e70e0,0x72e2392df9e20022,0x2fe180e031e57e0,0xe06e1223e5de02e5,0x213df00e70e09ead,0x2204fe0800e70e0,0xe1492df7e15e8220,0xde08e850e068e072,0xde01beab225e06e8,0x813df0e57c0e59e8,0xf522e82e170df3e5,0x856e89ea70e5e33d,0xe51e170df568f1e5,0x70df555e83e50540,0x9f0e5592df2e51e1,0xdf1e87eab3e52ee,0xdf367e82e503fe17,0xe98c0e97e833092,0x92e390df3e9913df,0x3df326e37303e38e,0x90df907f1e939335,0xe342e302e31e61e3,0xe1b5e91e390df991,0xe390df3e64e93e36,0xe62e3092df36601f,0x1eb41df271e2be34,0xe6727263e4baa4e6,0xdf6e672721e6b8f2,0x71e28e63ce6eeb41,0x21e86e4b1ee01df2,0xf2e3727272720b0b,0x4fee01df5e3f82d,0xb0704e2b0ee366e3,0x1df0002df0300e0,0x3280a26062a02e3,0x5fe2b6d2b0e71823,0x2020201e301df000,0xe301df0b110b0e20,0x9facff92df6af00f,0x11330e121122112f,0xdf01fe130e1a0e16,0x8b0dfde19e32e8b0,0xfe18e32e80f0e12e,0xe11e8b0df114e300,0x3e3114e3de8b0df9,0x30e1a0e1611330e1,0x19e32edd0df01fe1,0x16e37e52edd0dfde,0xe37e11edd0df04fe,0x5e17e5bedd0df554,0xfe160e170e170e1a,0xc0e12112eab0df01,0x2eab0df9e12d0e1d,0x6b0e130e12e9d0e1,0xdfbe11eab0df10fe,0xc8824e17e9ddeab0,0x1fe9c1e8a81160c0,0xfde9c9e82ecd0df0,0xe82e20f8822ecd0d,0xd0dfcd0df06fe9c8,0xfdecd0df2e87e0cc,0x160e170e12e37e20,0xd0df01fe170e1a0e,0x1ab0e11b1e5112ef,0xe138e52efd0df9e,0xe162e9c1a2df3e9c,0xf559e11efd0df09f,0x60e84e17e5befd0d,0xf01fe6b1e8a81168,0xdfde6b9e82e1a0d,0xb8e850e860e82e1a,0x2e1a0df12e800fe6,0xe11dfde1a0df9e6b,0xe160e170e12e37e,0xdf01fe1700e141df,0xd0e11b1e5112e0e0,0x138e52e0e0df9e14,0x11e0e0df11fe180e,0xe17e5be0e0df55be,0xe160e1a0e1611885,0xde19e82e9b0df01f,0xe82eed0e12e9b0df,0x1e9b0df116e8be18,0xe17eedde9b0df9e1,0xe170e1a0e161188d,0x12fe19e82eed0df8,0xf116e87e52eed0df,0xdf556e83e11eed0d,0xe1a06fe17e5beed0,0xdf0e160e170e170,0xe1e8f0e12112ebb,0x11ebb0df10fe172f,0x2e5d0e12ebb0dfce,0xbb0df6e0c0e130e1,0xf01fe6b2e17e5dde,0x66e3a319e32e280d,0xdf7e6b3e3ee6b63,0xe280df02fe6b1e28,0xe168e300fe7af06f,0x1fe9c330a2df330,0x6e3a319e32e0a0df,0xa0df11fe9c60c0c,0xf5e0c3e33e50a0df,0xe300fead06fe0a0d,0xf6610b661715e2bd,0xe60e151df0e6002d,0x104fe2b2e630e686,0xc10c10e612e151df,0xf3e60c0c3a2df0e0,0x162a2dfbe6ae151d,0xea6617661766193f,0xe60ec41df6623d10,0x41df2e12e6366286,0x23e6b16b10e610ec,0xe2121e511ec41df,0x1be68ec41df5e60b,0x130e180e1311660e,0xe19e62e901df01fe,0xe131e6112e901dfd,0x19c9c9e1604fe180,0x66118e6de901dfbe,0x30e180e1311660e1,0x19e62e0b0df01fe1,0xab1e6112e0b0dfde,0xe11e0b0df09fe15e,0x18e6de0b0df7e163,0x170e130e180e1661,0x12e5b0df01fe130e,0x9e12119d0e182f0e,0x1a0e160e12e5b0df,0x5b0df0ffe12e2d0e,0x1e2dde5b0dfbe11e,0x93aa21162f62f6e1,0xdf01fe9c1ea89113,0xd0dfde9c9ea2ebd0,0x9c2e52faa20e12eb,0x11bd0dfbd0df0efe,0xdebd0df5e0c61e0c,0xe170e1aa0c0c8ea,0xdf01fe130e180e13,0x21150e190e12e4b0,0xe160e12e4b0df9e1,0x32e15a2df19eaba0,0xf9e11e4b0df09fe1,0x10f5e12e3bde4b0d,0xa8a113a30ea1110f,0xa2e2b0df01fe6b1e,0xe12e2b0dfde6b9e,0xb604fe6b80ea30ea,0xdf9e6b1e2b0df7e6,0xe140ec8f8eade2b0,0x1300e4d0e130e170,0x190e12e7b0df01fe,0x2e7b0df9e121150e,0xefe18eaba0e160e1,0x7b0dfbe11e7b0df0,0xe1dbdb6e11e4dde,0xfe130e180e1311aa,0xfde19ea2e3b0df01,0x80e131ea112e3b0d,0x3b0df7e12ea00fe1,0x18eade3b0df9e11e,0x180e1311aa8e1aa1,0x9ea2e1b0df8e130e,0xea112e1b0df12fe1,0x11e1b0df4e15eab1,0xeade1b0df5e12ea1,0x130e1801fe1aa118,0xe6b0df0e130e170e,0xe12115d0e17d0e12,0xdfce11e6b0df10f,0xc0c110c0c0e12e6b,0x6b0df5e12e72f110,0xb84f84f5e12e3bde,0x16e62ea70df01fe6,0x6b1e63634e61e17f,0x1ea70dfbe6b3e69e,0x606fea70df02fe6b,0x660e132e630e689e,0x9c40e17f2e62a2df,0x616e62ee90df01fe,0x11fe9c0e23636e68,0xc3e611e90dfe90df,0x89e606fee90df9e0,0x15e2b66ae0c3e90f,0xdf0e33d3310b3317,0x2bae360e3a10e811,0x10c12e811df104fe,0x1df0e36a2df3e30c,0xe30a2df5e300fe81,0x3317331733124f14,0xe411df0e33d10e8,0x11df2e1ae360e3a1,0xdf215e36b16b10e4,0x110b3e321211e411,0x114f1be3de411df3,0xd3310b3317331733,0xe36e60efc0df0e33,0x30e610efc0df2e17,0x612efc0df13c4f5e,0xe600fefc0df5e30e,0xe07b0e030e01e39,0xa1e06605fe060e03,0xe074e004fe17007b,0x2b04fe1cb81e0331,0x5f12fe02e2b2e02b,0x2df00770e01e15ea,0xbf4e0770e030e0fb,0x40050e068e072e0a,0x18e1b24e002fe10e,0x7e180fbe02e705fe,0x730e01e15ea5fde0,0x2e00b2e01e2d006e,0xe4009d0e082f8e07,0xe07700775e0ce10,0xe70afe10e70e00e7,0x1edc02fe1c00fe02,0x27d2df0e232005e1,0xece0dfbe2a0e230e,0x22aa0e209b60e202,0xece0df01fe21e98f,0x8fe280e230e20e02,0xe0dfce0df7e252f0,0xece0df5e280f3e2c,0x770e01e25e80fd,0xdf4e0770e030e0cb,0x50e098e072e03f2,0xe0a5f5e0ce10e40,0xe1cb81e0331e080f,0x2fe1c00fe02e70bf,0xb0e030e05e11e1b0,0xb605fe080e030e09,0xe004fe1700aa1e09,0xe1cb81e0332e80f4,0x2e2b3e02e80f00f,0x73e01e15e80f12fe,0x9e730e0723df007,0xefe10e4002e80f8e,0x4e18e1b2ce02e70,0xe80f06fe02e80f3e,0x204b2e20b5e21e15,0x20660e202eaa0df2,0x226ea5f32007b50e,0xdfe21e9af22843df,0xa0dfaa0df7e290f0,0xaa0df9e23ea5f00a,0xe286ea5f0e006fe,0xe1331e1333e1be23,0xa0e160e12e1d0df1,0x3df10e30e10b1ee3,0x185f113e302fe1f4,0x15e31e1221e1228e,0xf15e306fe1d0df3e,0x3cb132e1a5f2e180,0xe12ebc0dfbe107e,0xe30e161ee3a0e16,0xc9c7e14e300fe1a1,0x306febc0df04fe19,0xf3172e31de31e15e,0xf218be36311eee0d,0x1e15e321211eee0d,0x21125e302feee0df,0x2df00e70e02b8e32,0x904fe0600e70e0cb,0x72e1dbfbe10e24e,0x704fe180e031e97e,0xde03e1d8f00fe06e,0x3df00e70e01e15e9,0x504fe0a00e70e0b0,0x1e54e002fe10e24e,0xfe02e500fe180e03,0xe15e5de03e1c5f06,0xce37e92e1e0df00f,0xf0cfe1a10e30e161,0x95e14e37e11e1e0d,0xe15e301fe1e0df2e,0xf33413df2e31de31,0x1418be36311ef01d,0xf1e1365f5e341414,0x441145e304fef01d,0xb03edc773edc78e3,0x2525050dc1e5c050,0x11edc2e9d5ecaf05,0xecaf0e5c0e52dc15,0xf53f53f5edc5e9d5,0x53f53f60fec3af64,0x1e9d1ecaf51e5c55,0xaf5ca3f5c53f1edc,0xa2dfec1e1b2e53ec,0x9ddecafeca82df5a,0x30e51edc1e9ddc3e,0x9e5c30e50e2df0e5,0xf0e572e5ed2df2e5,0xe511e1b2e52e5e0d,0x2e5e0df1e52e5c20,0xe1b9bf8bf6e1b8e5,0xf3fde5c55c2e5331,0xdfbe51e5e0df555c,0xe1b1e51b3e5be5e0,0xe5403df53e141df1,0xe500e540e570e530,0x11e1b2e52e290df8,0x290df3e5dc5520e5,0xe5cb81e5339e52e,0xdf2e55c530e5bbf,0xf5cbb1e1b1e51e29,0xdf555c75fe3fea2d,0x2e5da2df7e51e290,0xb1e54d3e5be290df,0x5d0b21e5d5e5c1e1,0xf05d4e5c3e5d701e,0xd2e680df5d05433d,0xc525d1511ee8f2e5,0x80df5cdc06fe5c55,0xfec5ec1e1b2e53e6,0xc5ee8f5e5d5e680d,0x5d55c5cacf0e5c35,0x5d72f3e5dbe680df,0x3df136e5c1ee8f1e,0xdf0e310e320e331,0x33e5c1ce32ea2ea6,0xe5cea2df5cd43df2,0xe33eaa60dfa60df5,0x31ea3ea60df3e5c7,0xaaba2df2e5c55c5e,0x2e362e304fea60df,0x10e340e35c7e39ea,0xf0e34b11e30b21e3,0x30b1ce32ea2e260d,0xecda2df5e43df43e,0xa1e260df5aa2dfec,0xc1af2af3a4f5e31e,0x55cca2df60fec5ce,0xea57e33ea2e260df,0xe362e304fe260df4,0xe0b338e457e39ea2,0x488ae3a0e368e4c4,0x32e40b0b3e4c12fe,0xb0e45e311fe4c2e,0x760e0445e0b7e41e,0xe072e00b5e0a006e,0xee12d0e0dc0e047,0x77000e70e00e76e,0xfe06e706fe1770,0x5e199d99d02fe1c,0x260e2cd2df0e2620,0xb5f2e8e0dfbe280e,0x4fe2880e208b34e,0xa20e90e22e8e0df,0xdfbe220f04fe20e,0x1e1d8f7e28e0df8e,0x1e25eb5fde8e0df,0x70e060e07b00770e,0x7e072e04f2df4e07,0x6e0ee14d0e01b1e9,0xe0d8f0e07b91e066,0xfe06e707fe19cf0,0xe01e15e902fe1c0,0xeed0e030e08b0e06,0x1e08b31e0700fe01,0xa1e0666e004fe188,0xe12e2b04fe17007b,0xe01e15e63f0efe08,0xe760e0e23df00773,0xcfe180e031e97e09,0x5e10e24e9de06e70,0x5e902fe02e9cf7e0,0x2204b2e20b5e21e1,0x20334e8af2e8a0df,0x226ed8f6200cb80e,0x4fe2ad04fe2343df,0x8f3e28a0df8a0df0,0xf06fe8a0df5e23ed,0x1663e19e20e0de8a,0x112e3d0df1e1661e,0xb10e68e180e131e6,0xde1443df10e60e10,0x21e1228e1d4f8e16,0xfe3d0df9e1221e12,0x19cf19e67b17e606,0xac0dfbe10e0d8f2e,0x68e180e131e6112e,0x6be1810e60e1310e,0xdf04fe19c9c02fe1,0x21e102fe606feac0,0xefe0df6171e61e12,0xfe0df21a8e632e61,0xe0df6e212121211e,0xb62e2b00fe602fef,0xd0700b00b0708802,0xb04e7b02e031df03,0x1b1f1b53df1304ec,0xf112ecb02e7b6e03,0x31df01146f1bb2d,0xf7b02e202020201e,0xe01e84e7bce031d,0xe70e0f13df00e7,0x1fe18eab203fe08,0xfe10e40050e065e0,0xe07e1edde02eab02,0xb70df00fe15e63fd,0xe65e15e1b1e6112e,0xcfe1810e60e1310,0xfe163e11eb70df,0xe102fe606feb70df,0x66c03df1e6111e61,0x1a8e632e61e011df,0xf0e6441410e61414,0x604fe011df1e16f4,0x73e2d774411400fe,0x2d1e6c090b03e2d7,0x2f5edaf092929090,0xe922d1911e2d2e8,0x2d5e82f5edaf0e6c,0xac2df74f81f81f5e,0xe6c9981f81f11ffc,0x1e2d1e82f1edaf91,0x93edaf6ce4f6c81f,0x8f91c2dffc1eab2e,0xfdc3e82fdedaffc5,0xf0e970e91e2d1e82,0xf2e99e6c60e91e2d,0x121df0e972e9fd2d,0x6c20e911eab2e92e,0xb8e92e121df1e92e,0xeabdc2dfbc2df6ea,0x15fde6c96c2e9661,0xdfee91e121df996c,0xeab1e91b3e98e121,0x960e9803df93e4d1,0xdf8e900e940e970e,0xe911e4d2e92eec0,0x92eec0df3e92d992,0xeab7b991e3c1df2e,0xe96c930eabcc2df8,0xb1e4d1e91eec0df2,0x996c45f05f6cf6c5,0x94c2df7e91eec0df,0xe94d3e98eec0df5e,0xb21e7d5e6c1e4d1,0x7d4e6c3e7d701e7d,0xe960df7d09133df0,0x27d1911e72f2e7d2,0xdf6c2d06fe6c96c9,0xc9fc1eab2e93e960,0xe72f5e7d5e960dff,0xf6c6cf9f0e6c36c5,0xe7d72f3e7dde960d,0x3df166e6c1e72f1,0x80df0e610e620e6a,0x263e6c1ce82e62ef,0xdf5e6c6cf6c043df,0x6c7e83e6f80dff80,0xc5e81e63ef80df3e,0x80df2e60cf2e6c96,0xe89e62e83e601fef,0xb21e610e640e66c7,0xe580df0e64b11e60,0xdf43e60b1ce82e62,0x2dffcfc4c2df9143,0x5e81e61e580df91c,0xfc7c2df8c2df8c7f,0xdf96c4cf11ffc6c,0xdf7e697e83e62e58,0x9e62e83e601fe580,0xe4c4e0b668e497e8,0xe4a8e480e430e417,0xb0b0e42e64e4c12f,0x40b100fe612fe4c0,0xe0a0e01e41e0b4e,0xe00e78e08e7600e7,0xbce1770077000e70,0xe0dc0e047e072e00,0xc09fe07703fe12d0,0xe01e14e9d502fe1,0x77e08e7300e70e08,0xe70e00e70e077007,0x82f8e072e00bce10,0xd05fe10e4009d0e0,0x2d02fe1c02fe02e2,0x40df0e7c0e55e11e,0xdcccc72d42e2d5ed,0x1f71f5e2d9e9d0b2,0x1f21fcc733df51f7,0xd40df51e7c5571f7,0xe9d4502d7c7c051e,0xf7c09f7c71f1e2d1,0x50b2d25053ed40d,0x2dfcc2eab3e9d72d,0x6fed40dfcc68f54d,0xd22d1511e2d2e9d0,0x9ddcdc3d2dfdc9d9,0xdf0e8c0e91e2d3e,0xdc06edc5e82f5ec4,0x61f61f7dc46edc0b,0x61fc0fbc753df42f,0xec40df91e8c9961f,0x42edc02edc1e82f1,0xec40df8c54f8c61f,0x2edc7dc01e1b2e93,0x7f95d2dfbc90bdc2,0x9d9d06fec40dfbc0,0x4e82f2edc3d2dfdc,0xf6e1291dc1924edc,0xe1a10e90e12e480d,0x82f0e1a9e6b0e130,0xe480df0ffe17113e,0xf06fe480df04fe11,0x12d1e10e23e13e82,0xe12e080df9e1dc2e,0x8e12edc0e1a0e160,0xffe17113edc0e18,0x80df04fe11e080df,0xe19d2e11edc06fe0,0x1221e10e62f182f2,0x11e211df414b4b1e,0xe0b37e0b31e0b164,0x441414141e1c12b5,0x2e0b162f04f0e62f,0xd2df04fe211df0b7,0x1c2dfaa2df5d2df4,0x2e0b21121e0b2112,0xec21df7703dbe7,0x71304ecb0e760e7a,0xf77112ecbee7f1f7,0xf9e71ec21df0e777,0x2e81121ecbdec21d,0xe531df7703d9e7,0x7130e730e7804e7b,0x5f5e72e7bae7b2f7,0xb08e72e531df0e72,0x21125e7bbe531df7,0x11df27fe2df792e7,0x1df25af5af8e71ee,0xe42e0c0dfe11dfe1,0xe40e6b2325e52f0,0xe760e72e0c0dfae7,0xfae74e21e9c2e250,0xf0e71e0c0df3e752,0xfde0c0df7e75af5a,0x82200e52f25ee11d,0x8220a0e2323df0e2,0xe20e02ede0dfbe2,0x4b2e20bde280e23,0x224eed02ede0df22,0x22e52f01fe21e52f,0xd3e2de0dfde0df5e,0x25eeddede0df5e2e,0x2a51dfa51df6e71e,0xe42ea80df7af7af,0x1e7af2283b1e1b82,0xe6b232f23df794e7,0xf3e73e98f7e73e40,0xf0e71ea80df0e735,0x20b4e74b6e77af7a,0xde7af06fea80df1e,0x220c0e721e98f1e2,0x1df3e2703df226e7,0xa80e230e20e12e00,0x75e2033df224e7be,0xe7de20e711ea1e27,0xfe001dfaaee70e22,0x1e21e70e202fea04,0xa20e12ef90dfbe9c,0x82ea131bea8a323a,0x90dff90df0efe9c8,0x90dfde0c61e0c11f,0xc4e98f02fea06fef,0xb0b770b0b9e70c0,0x30e730e7824e9b77,0xb0b07fe70b0b0e7,0xb772e0b3e70e61e7,0xc25e9b8e6a1df2e9,0x7de2df71b2e720c0,0x8fc8f8e71e4c1df2,0xb0df4c1df4c1df2c,0xe6b22e45e20f2ee,0xe22eeb0dfae70e4,0xe21e9c2280e730e7,0xeeb0df7e720f6e74,0xdf3e7c8fc8f4e71,0xe4c1df25e20fdeeb,0xe2223df0e282200,0x22e9e0dfbe2a2208,0xe20bde21e50e260e,0xf222e9e0df2204b2,0xf00fe2822031e20,0x9e0df9e0df9e22e2,0xde9e0df1e1c5f7e2,0x361df6e71e25e20f,0x80df17f17f2361df,0x2220f20f1e9a22e8,0x823df71b4e71e17f,0x3e73e40e6b2420e7,0xdf0e766f7e73eb5f,0x70b4e74b4e71e880,0x880df3e717f17f0e,0xe730e789eb5f06fe,0x70e17f0e20c0e720,0xd0df3e2303df226e,0xe7ee8a0e260e22e4,0x1e2775e2d23df224,0xe26e77e25e81e277,0x5e806fe4d0dfae70,0xe9c24e85e21e70e2,0xa80e98822e2a0dfb,0xefe9caa2e8161ee8,0x87e0c2a0df2a0df0,0x806fe2a0df5e0c2e,0xb9e70cbe83eb5f5e,0x60e7a770b0b770b0,0xb0b0e7324e8b0e7,0x2e0b4e70b0b07fe7,0xf61dfdd770b0b1e7,0xb22e30c0c21e8bce,0xe0b2003df27270b0,0x5e8b5e9b2ea41df2,0xf230b0b2c53df232,0xa41df20b0b229d2d,0xb1e28b3329b6620e,0xe9ba41dfa41df1e0,0x41df2e9b1e23e8b3,0xe76e2b1e35e9b8ea,0x71a770b0b770b0b3,0xf137713771877167,0x9e70b0b0afe72e62,0xdfced61df1c1e62f,0xcfba2dfbd2dfad2,0xfaa17aa121122112,0xef21df1e0baadf2d,0xf2e15ea813238ea2,0x6b16b10ea10ef21d,0x21dff21df0b0b23e,0x21df1ea5e0b2ea1f,0x2df88178819eabef,0x22ea01df1e0b88cf,0x1df2e1de8a882688,0xb215e86b16b10ea0,0xe0ba01dfa01df0b0,0x7c9e8dea01df5e85,0x3e7c2ecb0df1e52e,0xe580e570e5243df5,0xba33df833df6eab8,0x6fe7c57c2e5831ea,0x51ecb0df557c76f0,0x2e503fecb0df05fe,0x2df1b5520e511eab,0xe8c1eab3e51b1bdd,0x1b8e92e6e0df1e92,0x23df93e8c30e975e,0xe9a53df853df1e94,0xf06fe8c98c2e9331,0xfe91e6e0df998c87,0xf1b5501fe6e0df07,0x24e1b4e92e1bdd2d,0x2e3e0df6e19910e9,0x463df3e9c0e138e9,0xe160e170e162e9c,0xe3e0df11fe1a0e17,0xfe3e0df2e902fe11,0xab1e10e23e13e901,0x12ef70df9e11b2e1,0x63df19e1ba0e160e,0xe1df0e170e132e16,0xf70df11fe18113eb,0x6fef70df02fe11e,0x10f192e152e11e1b,0xe1221e10e]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w155,w242,w293,w346,w407,w464,w507,w519],[w155,w242,w293,w346,w407,w464,w519,w547],[w155,w242,w293,w346,w407,w464,w519,w553],[w159,w242,w293,w346,w407,w445,w464,w519],[w159,w242,w293,w346,w407,w464,w519,w547],[w159,w242,w293,w346,w407,w464,w519,w551],[w160,w242,w293,w346,w407,w464,w519,w547],[w185,w218,w242,w293,w346,w407,w464,w519],[w185,w228,w242,w293,w346,w407,w464,w519],[w185,w242,w293,w346,w390,w407,w464,w519],[w185,w242,w293,w346,w407,w464,w518,w519],[w185,w242,w293,w346,w407,w464,w519,w551],[w185,w242,w293,w346,w407,w464,w519,w553],[w185,w242,w346,w407,w464,w519,w547],[w185,w293,w346,w407,w464,w519,w544],[w192,w242,w293,w346,w407,w464,w519],[w195,w242,w293,w346,w407,w464,w519],[w218,w228,w242,w293,w346,w407,w464,w519],[w218,w242,w283,w293,w346,w407,w464,w519],[w218,w242,w293,w346,w407,w464,w507,w519],[w218,w242,w293,w346,w407,w464,w519,w547],[w218,w242,w293,w346,w407,w464,w519,w553],[w220,w242,w293,w346,w407,w464,w519],[w223,w242,w293,w346,w407,w464,w519],[w225,w242,w293,w346,w407,w464,w519],[w228,w242,w275,w293,w346,w407,w464,w519],[w228,w242,w293,w346,w407,w445,w464,w519],[w228,w242,w293,w346,w407,w464,w519,w547],[w228,w242,w293,w346,w407,w464,w519,w551],[w230,w242,w293,w346,w407,w464,w519],[w232,w242,w293,w346,w407,w464,w519],[w233,w242,w293,w346,w407,w464,w519],[w235,w242,w293,w346,w407,w464,w519],[w236,w242,w293,w346,w407,w464,w519],[w237,w242,w293,w346,w407,w464,w519],[w238,w242,w293,w346,w407,w464,w519],[w239,w242,w293,w346,w407,w464,w519],[w239,w242,w293,w346,w407,w464,w519,w547],[w240,w242,w293,w346,w407,w464,w519],[w241,w242,w293,w346,w407,w464,w519],[w242,w275,w293,w346,w407,w464,w519,w553],[w242,w283,w293,w346,w407,w464,w519,w551],[w242,w293,w294,w346,w407,w464,w519],[w242,w293,w296,w346,w407,w464,w519],[w242,w293,w297,w346,w407,w464,w519],[w242,w293,w298,w346,w407,w464,w519],[w242,w293,w299,w346,w407,w464,w519],[w242,w293,w302,w346,w407,w464,w519],[w242,w293,w304,w346,w407,w464,w519],[w242,w293,w317,w346,w407,w464,w519],[w242,w293,w319,w346,w407,w464,w519],[w242,w293,w326,w346,w407,w464,w519],[w242,w293,w329,w346,w407,w464,w519],[w242,w293,w331,w346,w390,w407,w464,w519],[w242,w293,w331,w346,w407,w464,w518,w519],[w242,w293,w331,w346,w407,w464,w519,w551],[w242,w293,w331,w346,w407,w464,w519,w553],[w242,w293,w346,w390,w407,w464,w519,w544],[w242,w293,w346,w390,w407,w464,w519,w547],[w242,w293,w346,w390,w518,w519],[w242,w293,w346,w406,w407,w464,w519,w547],[w242,w293,w346,w407,w437,w464,w507,w519],[w242,w293,w346,w407,w437,w464,w519,w547],[w242,w293,w346,w407,w437,w464,w519,w553],[w242,w293,w346,w407,w442,w464,w519],[w242,w293,w346,w407,w445,w464,w502,w519],[w242,w293,w346,w407,w445,w464,w519,w544],[w242,w293,w346,w407,w445,w464,w519,w553],[w242,w293,w346,w407,w462,w464,w519,w547],[w242,w293,w346,w407,w464,w502,w519,w547],[w242,w293,w346,w407,w464,w502,w519,w551],[w242,w293,w346,w407,w464,w507,w519,w544],[w242,w293,w346,w407,w464,w507,w519,w551],[w242,w293,w346,w407,w464,w518,w519,w544],[w242,w293,w346,w407,w464,w518,w519,w547],[w242,w293,w346,w407,w464,w519,w520],[w242,w293,w346,w407,w464,w519,w521],[w242,w293,w346,w407,w464,w519,w522],[w242,w293,w346,w407,w464,w519,w523],[w242,w293,w346,w407,w464,w519,w525],[w242,w293,w346,w407,w464,w519,w526],[w242,w293,w346,w407,w464,w519,w527],[w242,w293,w346,w407,w464,w519,w528],[w242,w293,w346,w407,w464,w519,w529],[w242,w293,w346,w407,w464,w519,w531],[w242,w293,w346,w407,w464,w519,w532],[w242,w293,w346,w407,w464,w519,w533],[w242,w293,w346,w407,w464,w519,w534],[w242,w293,w346,w407,w464,w519,w537],[w242,w293,w346,w407,w464,w519,w540],[w242,w293,w346,w407,w464,w519,w545],[w242,w293,w346,w407,w464,w519,w546],[w242,w293,w346,w407,w464,w519,w550],[w242,w293,w346,w407,w464,w531],[w242,w346,w407,w445,w464,w519,w547],[w242,w346,w407,w464,w507,w519,w547]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 348) (nx := stop_x_8) (decHints stop_P 5028 [0xdf0e74b2e70b5e7,0x780e730e70e22e98,0x22023dfab3e7323e,0xfe7ad6e74e21e9c,0x8fc8f7e71e980df0,0xf7722e2df22c8f7c,0xf1e4dead06fe980d,0xb6e420e6b241ec8,0x12e4a0df0e44b2e4,0x3df2e480e430e40e,0x3e70b13e7db2e486,0xf02fe46de4123df4,0xe2df212ea11e4a0d,0xa04fe4a0dfaaae42,0x6b1e41e6b0e402fe,0x30ea0e12ed70dfbe,0x32ea963df2ea80ea,0x6be6b882ea1313ea,0xe6b1ed70df00fe6b,0x2fea06fed70df02f,0xe70b5e76ba4ec8f0,0xe72eb80df0e74b2,0xdf53e7623e750e76,0xfe74e21e9c2e2113,0x71eb80df3e790f03,0xf3e75af75af5af3e,0x6feb80df0e75e2d,0x323e90f86e5af0e4,0x5e40e90f0e40e6b2,0xe780df0e44b2e40b,0xf2e40e1a0e460e42,0x70b13e7db2e4a63d,0x2e802fe4e13df43e,0xe2df211e780df9e4,0x780df3e45e81e415,0xe41e6b0e45e806fe,0x2e380dfbe6b44e85,0xdf2e80e1a0e860e8,0x2e81613e862e8b63,0xf7e6b2e800fe6baa,0x80df02fe6b1e380d,0xbe83e5af5e806fe3,0xe4c4b111e0b5e16b,0x3e14411441144118,0xb4e1db0e1db2e14b,0xb3e196f01fe10b0,0xfe4c221e1221e16e,0xa2df7e2df6e2df12,0xe15e41e14e4c4cfc,0xe09b00e70e01e41,0x1e09b600fe0a00e7,0xdc1df0e0c5f0e0aa,0x57e072e15f2dfde1,0xe503fe14d0e01b1e,0x5e502fe1cbe09e12,0x70e08b00e70e01e1,0xed0e063fee0800e,0x2dfde1881e08b31e,0x50e098e072e16f,0x5e12e4d05fe10e4,0x55e11e4d02fe1cbe,0xe9f2e370df3e52d5,0x41df70e5543df53e,0xb31e5a2e59b554e1,0xe5933df0e5881e58,0x51e370df2e57c530,0x7cbb1e4d3e50540e,0xf557c55fb6faf2df,0xe58f2df2e51e370d,0xee9f7f2dfaee9f0,0xd2e503fe370df0e5,0xf2df4d5520e511e4,0xdc991e4d1e51e4d1,0xe1b8e92e3a0df3e9,0xf2df996e941df75,0x98c930e9953df0e9,0x1b1e90e3a0df3c2e,0xbf2df8c5b42e902e,0xe3a0df998cb3fa6f,0xf999d2df4e978e91,0x1fe3a0df5e99f2d,0x4e1b9e91f2df4d55,0xe4e0df6e19910e92,0xe178e180e138e92,0xf11fe1a113e3c1df,0xdf2e904fe11e4e0d,0xe23e13e901fe4e0,0xdf9e11b2e14d1e1,0x8e1ba0e160e12e18,0x113e941df0e175e1,0xfe11e180df11fe18,0x11e1b06fe180df04,0x21e10edb192e152e,0x311df4c10b0b1e12,0x7e4b31e4b164b11e,0x14141e1c110f4b13,0xf6fdb39f1edb4414,0x11df710e0b71dbdb,0xf9f2df7f2df04fe3,0x11421124c2dfda2d,0x1e71774411421144,0x731e716711e0f0df,0xe71e0f0df1e7135e,0x2fe0f0df4e72edb7,0xea2dfbf2dfaf2df0,0x22112211221126cf,0xe0b0708807db2211,0xa02e621df03d0700,0xb0ace2df606203df,0x141f1d53df1304ec,0xcb07073e00e0b003,0x114bf1303df112e,0xe202020201e621df,0x81121ecbde621df2,0xd0700e0b070aa02e,0x804e7b02ec31df03,0x308ee2df303603df,0xb0031c2f1e53df1,0xf1170702e7b3e00e,0xc31df011f7f1703d,0x1df902e2021e901e,0x80e021125e7bbec3,0xfe060e030e08b0e0,0xe1881e08b32eed03,0xaa1e09b66e004f,0x2b2b002eed00fe17,0x73e01e15eed17fe0,0x70e0a0e0333df007,0x7e072e0923df001e,0x2e508fe180e031e5,0xe05e10e24e504fe0,0x5e502fe02edc1df7,0xd222e9a0dfbe21e1,0x6ec5fa203ec5f1ea,0x2ead00fe2ae2df22,0x29a0df9a0df02fe2,0xe9a0df5e23ec5f3e,0x5e19e20e0dead06f,0xeff0df0e14b2e10b,0xea8e180e131ea112,0xbe2df10ea0e10b10,0x1e12202fe12ea9e1,0xf0df609e1221e122,0x2e19b100fea04fef,0xe10e0c5f2e1dc1df,0xe131ea112ee70dfb,0xea0e1310ea8e180,0xdf00fe12ea7e181,0xfee70df02fe11ee7,0xe1221e102fea06,0x3d0700b00b07066,0xecb04e9b02e221df,0x3112f1f53df1304,0xdf112ecb09b1e66e,0xe221df011a7f1a03,0x221df2e202020201,0x703d9e71e85e9bde,0x7804e9b00ed31df7,0xde7e2f77130e730e,0xdf7e71ed31df8e76,0xe9bded31df0e7c03,0xe0b07066021125,0xe9b02e751df03d07,0x9e2df303e03df804,0x3193f1063df1308,0x707071e63e00e0b0,0xdf01169f1013df11,0xdf0e2021e501e751,0x1df1e9b02b8f2f03,0x73e021125e9b8e75,0x70e080e0233df007,0x8e072e0523df001e,0xab0afe10e4002eed,0x3e04e18eab2ee02e,0x1e15eed06fe02eed,0x2062202ec80dfbe2,0x2df226e63f820052,0xf09fe21e90f224e,0xc80dfc80df5e22e9,0xec80df9e23e63f00,0xe285e63fab0e006f,0x14b2e10b5e1be230,0xe160e12e2d0df0e,0xdf10e80e10b1ee8a,0xe1229e16e8de18e2,0xd0df3e15e81e1221,0x3f2e1ed15e806fe2,0xdfbe10e08b1be86,0x1ee8a0e160e12ecc,0x16e8be1a10e80e16,0xcc0df04fe19c9c7e,0x301de81e15e806fe,0xf03d0700b00b0703,0x4e8b04e7b02e731d,0xe03144f1163df130,0x3df118b1e302e7b6,0x1e731df0116bf131,0x1df7b02e20202020,0x3d9e71e35e7bbe73,0x60e7a00eb31df770,0x734f771304e8b0e7,0x71eb31df4e7302fe,0xeb31df0e7413df7e,0x703302e31121e8bd,0x721df03d0700e0b0,0xe2df606513dfa02e,0x1263df1304e8b0a3,0x73e00e0b003124f,0x9f1713df1171e307,0x20201e721df0115,0xf82df2613df0e202,0x31121e8bde721df2,0x700b00b0703302e,0x4e9b02e321df03d,0x14f1363df1304e8b,0x8b1e309b1e66e031,0x20201e321df02e1,0x5e9bde321df2e202,0x73300b3308301e3,0x33063302ec11df33,0x9e36b06b6e0de3a,0xf5e320201ec11df0,0xb660aa09e3dec11d,0x62e651df66076600,0x2e66e05e6866038e,0x1df001e60e6b06b0,0x602e202020201e65,0xd9e79e68e651df1e,0xe7a00e831df7703,0x77130e730e780e76,0x62f62f04fe70e62f,0x31dfbe71e831df00,0x2df913df813dfde8,0x211221126c2dffa,0xf03d0702edb00b0b,0xa6b6066ba02e421d,0xb06edb86b3036b80,0xb0e40404043e00e0,0x20201e421df001ed,0x3dfde421df2e2020,0xb7c2df1afc13dfa1,0x16ae4c4edb3e15ed,0xdb1e6b0e130e1a0e,0x1fe10b0b3e17e71e,0x4c0e13e0b1e189f0,0xf12fe4c221e1223e,0xc2df2afd13dfb13d,0xe41e15e41e14e4c8,0xaa07aa00baa06601,0xa8a3038ea2ef11df,0xe6b06b02ea6e05e,0x20201ef11df001ea,0x9eadef11df2e2020,0xf88078800b880330,0xe8a88068802ed11d,0xdf009e86b06b6e0d,0x11df5e820201ed11,0xc70df18fe19e8ded,0xea5e15e1b1ea112e,0xdf11810ea0e1310,0x70dfde12ea111ec7,0x1ea1e102fea06fec,0x87e92e2e0df19fe1,0xdf11a10e80e161ce,0xe95e16e83e11e2e0,0x1e15e801fe2e0df2,0x4f4e0b2f2df01de8,0x404042e00b704e8,0x51df851df3e0b3e4,0xb03d084f84f9e0b8,0x6062a00e851df0b0,0xf00e7082303280a2,0x23dfce851df00e84,0x4f9c2df4afc23dfb,0x71e61ef2df2e15e8,0x6b16b10e616b16b1,0x461df461df3e0b3e,0xf6623d0e65e0b3e6,0xe6366286e60e461d,0xdf2e19e68e461dfc,0xb16b16b171e31ff2,0x841df3e0b6e36b16,0xe33dae32121841df,0xe360e3a10e841df0,0xdf09e3de841df00f,0x1e0b0cb0e0b003f2,0xb2e173307072e07,0xb20e41dfe41df3e,0x3d02e232e0babf0b,0x62a00ee41df0b0b0,0xb0b1304e8b0a260,0xdee41df0b0b692df,0xe0b222e31121e8b,0x2e0b103df0bed2df,0x320e7b20e241df27,0xf241df3e0b2e28b3,0xb223e8b3e7b241d,0xb23d0b0b192df0b,0xe8b5e7b0e241df0b,0xb0b792df0b0b2325,0x35e7bbe241df7b50,0x7b0e0b004f2df01e,0x70707662e071e0b0,0x51df051df3e0b2e1,0x3e0bdbf2e0b1e600,0xb00e051df0b0b03d,0xb130823032804e9,0x51df0b0b892df0b,0xe0b0e21125e9bde,0x2e0b503df0bfd2df,0xb29b6620ec51df27,0xfc51df3e0b2e20ec,0xb223ecb3e9bc51d,0xb23d0b0b292df0b,0xecb5e9b0ec51df0b,0xb0b992df0b0b2325,0x5e9b8ec51df2e9b0,0xb4e70b0b11fe71e8,0xb0b2e70b0b1e72e0,0x730e74e7b0b0b770,0x7b53770b0b0e780e,0xc0c25e7bbe771df,0xb0b1e70b0b11fe72,0x70b0b2e72e0b4e70,0x5ecba0e76770b0b7,0x61dfdd3770b0b0e7,0x2e80c0c21ecbcee,0xb09b0e0b005f2df,0x2e170707072e071e,0xb0d51dfd51df3e0b,0x2df5e0b923df02e7,0x1df0b0b03d0b0b39,0x23032804e7b00ed5,0xb0ba92df0b0b1308,0x25e7bbed51df7b00,0xb0e0b006f2df0211,0x707072e071e0b08,0xdff41df3e0b1e188,0xecb2e0b523df0f41,0xb0b492df0b0b112,0xa00ef41df0b0b03d,0xb1304ecb0a26062,0xf41df0b0bb92df0b,0x57c52e81121ecbde,0xdfcc57c2d0efe7c,0xab3e5d0525051e27,0x5d5e270dfcc5cc2e,0x5d0c2df5d1e7c22e,0x30e7c30e7cabab9e,0xdf057c7c6af0e7c,0x5d256c2e5d04fe27,0x3df72f5d5d25d151,0x1e72f1e5d1e72f63,0xc98cdc0efe8c98c9,0x1e1b2e91e460dfb,0x460dfbc9bc922e7d,0x1e1b72f72f5e7d5e,0x26e7d533df7d1e8c,0x8cf92df0e8c30e8c,0xf5d5d06fe460df8c,0xb5d5d9e7d633df72,0xe12913b1921ee8f3,0xc0c07fe10c0c15f,0xc0c10e9110c0c11,0x7d0e1a9e0c0e1311,0xfeb51df2e7d7113e,0xf1e10e23e13e7d01,0xc0c18fe1e8f2e172,0xc0c110c0c07fe10,0x13110c0c110c0c11,0x13ee8f0e189e0c0e,0x1ee8f06fee21df71,0xe172f17d2e15d2e1,0xe7caf2df7c0e1223,0x85e7cc50dfc50df5,0xe7c7e83ea88bb2df,0xea1820e83ec50df3,0xad2df2e7c57c5e83,0x82ea0bfec50df0e8,0x661d2df283e7c1ce,0x7e800fea33b33df3,0xd2dfcccc7f2df57c,0xe80eb50dff71df54,0xdf8d7f5e83ea1840,0x1fcc7ccca13dfb13,0x2eb50df57c6e2df2,0x85ea4b8150b820e8,0xa0bfeb50df5e857e,0xd2df43e80b1ce82e,0xfea33c33df3662,0xdf633df1f2df57e8,0x341df7cfdd2df3d2,0xb33df31e8b1e7b0e,0x7b2e341df7cf328f,0x92dfc33df31e8b1e,0x7b7bbe341df7b830,0xe4c1afe40e32e88b,0x40e0b2211e60e0b6,0xe411cfe4c0b0b2e,0xe0b19ea68e480e43,0xad7e71e41e0b5e43,0x660df0e7dcf05fe7,0xdf221e17f00fe71e,0x20efe660df772c63,0xa262adad9ad9ad0e,0x1e730e78729c9299,0x22e7323e7643dfab,0x1e361df22e70c0e7,0xae43e6ae420e6b24,0x4e61e5a0df8e4ccf,0xc63df210b4e44b41,0x609fe5a0df2e6ae4,0xe1db2e430e4802fe,0x743df2e43a2df440,0xb0e45e60b10e70e4,0x3e62e6b2e11e41e6,0xe6b1ef50df04fe6b,0x2fe60efef50df0af,0x313e6889e630e680,0xdf26b64e361df5e6,0xeef0df20b0b228f2,0xe0b2d03df20e7b20,0xdf1e0b1e20ecb271,0x3ecb6e7bef0dfef0,0x7b50b592df0b0b22,0xecbde7b04feef0df,0xb0b4a2df0b0b2325,0xf8e790f04fe71e80,0xf3e71e760df0e7fc,0xf0e7d63dfbe71e7a,0x1b90f0e40efe760d,0x9c9c262e75790f1b,0x7821b1b3290f90f2,0x2326726e7943df75,0x721e9af1e2320e6b,0x12e61e27e7220c0e,0x7de22e74e2013df2,0xe101df2e604fe25e,0xae230e2802fe609f,0xe24e63e70e2b43df,0xdf16fe9c1e21e70,0xfe0c3e611f60dff6,0x2fe60efef60df02,0x6313e68ae0c36628,0x1afe40c0c4e9af5e,0x30e0b4e40b0b3e4c,0x1efe4c0b0b32211e,0xe41e0b0e47e8a46,0x45e0b220e11e38e8,0x8e4ecf6e43e302fe,0x41d63df211e560df,0xe40b4e44b312e31e,0xe3a2e30efe560df7,0xdbee3441e6b4e462,0xdf41e36a2df330e1,0xb4e70b10e30e4053,0x60df00fe6b3e3be6,0xfe060df0afe6b1e0,0xfe33e6bbea51df0e,0xe76b3e3613e3aa09,0xdf212e31e2771e27,0x29e79e20e74e2713,0x30dfe7a0dfdd00fe,0x3221e74e262e2a2e,0x3e70e2253df206fe,0xf070df16fe9c22e3,0xfde0c3e32e91070d,0xe0cbe8af0efe070d,0x3e3613e3aa09fe33,0xdf5e8cbf2df8c0c,0xe314e33e6c60dfc6,0x3ec60df3e8c1e346,0x8c1e322e312e31e6,0xdf2e6bd2df2e8c9,0xe3b33df36609fec6,0x3553df206fe3ce62,0xc9f2df98c3e3713e,0xdf571df95d2dfbcb,0x42e312e31e60eb60,0x13dfd13df3e6f1e3,0xc7e2dfc0fbc8cbcc,0x14e33e62eb60df98,0xb60df7e691e326e3,0x62e3c33df36609fe,0x3e3653df406fe3ce,0x6b1e1c2e193e30b1,0xe8171e338f5e36b1,0xe321211e3c0df210,0x8fe3c0df31710b8,0x142e101fe3a168e3,0x171e379f5e341414,0xb1efb0df0c77134f,0xe308fefb0df04fe4,0xb16b2e101fe3a168,0x13144f178e30ea1e,0x8e30ea11ed01df0c,0x4fed01df0ea1710b,0x1e1c2e1ce302fea0,0x9f0e66b6b16b10e6,0x821df210ea171e6b,0xb663e212121211e,0xe603fe821df4e671,0x14142e12e681307f,0xe629f0e6441410e6,0x1c0df0c771e2f171,0x8fe1c0df04fe4b1e,0xb2e12e681307fe60,0x12f178e80e61eb16,0xe611e631df0c171,0xe631df4e6710b8e8,0x10fe7ae804fe601f,0xc0df04fe71e4c0df,0xf753df733df08fe4,0xe71a22112ac2df3a,0xb131e7182211261,0xb10ea1eb16b2e10b,0x171c2f17aa3e6b16,0x21212ea11e511df2,0xea17161ea110b0e,0x1307fea04fe511df,0x16b1eb16b2e12ea8,0xdf217141f178e86b,0x110b5e821211eae0,0x6feae0df817131e8,0xfe2b01fe8a168e80,0x6fe4b1e340df2110,0xf833df0afe340df0,0x10f2bc2df8bf853d,0x1a2df10f463df10f,0xf264a161a410f10f,0x2df10f663df10f10,0x3481318410f10f5a,0x100fe2baa9e2b771,0xc10ea11e2f0df0c,0xea0c0c863df0e0c1,0xfe2f0df0ea1710b1,0x33ea963df02fea06,0x9e2b1e8de2b2ea81,0xc10c11e2c0df0c1,0x710b3e8a63df2e81,0xdf3e808fe2c0df81,0xe101fe8a163e8b63,0xedb441414141e1c2,0xf27710b12edbe7f0,0xf0df04fe4b1e3f0d,0xf953df933df06fe3,0x161a22112cc2dfbb,0x132813182211262a,0x16b12ea1e1c2e177,0x6171ea18f0ea6b6b,0x121211e911df210e,0xf0ea1710baa3e212,0x81307fea04fe911d,0x86b16b1e1c2e12ea,0xf210e3171e848f7e,0x10b8e821211e1f0d,0x68e806fe1f0df817,0xea14142e101fe8a1,0x71eaa9f0ea441410,0x2e201df0c771b2f1,0x201dfaa00fe4b2ea,0x12ea81307fea04fe,0x8c9f5e841414142e,0xe0df0c771f1f171e,0xf7e4b5e82e4b11eb,0xe8a168e806febe0d,0x80ea1eb16b2e101f,0x171b1f171e888f5e,0x8e80ea11edf0df0c,0x5fedf0df0ea1710b,0x704fe2bae803fea0,0xdf9e4b1e340df4b,0xbfa53dfa33dfde34,0x563dff33dfdc2df9,0xfc43df0d2df882df,0xf29b2df982df763d,0xe6f03df2e60e111d,0xe625e2df2d63df21,0x111df2e61e26a8f0,0xb8e637e0bae605fe,0xdf20b62e0b6e6dbd,0xe2df2c63df20edb0,0xbcf5e3613df1e322,0x309fedb0dfdd1e23,0xe0b5e32e0b1e366e,0xb4e3dbdb5e35]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 246 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w18,w242,w293,w346,w407,w464,w519],[w21,w242,w293,w346,w407,w464,w519],[w31,w242,w293,w346,w407,w464,w519],[w35,w242,w293,w346,w407,w464,w519],[w42,w242,w293,w346,w407,w464,w519],[w47,w242,w293,w346,w407,w464,w519],[w57,w242,w293,w346,w407,w464,w519],[w69,w242,w293,w346,w407,w464,w519],[w73,w242,w293,w346,w407,w464,w519],[w82,w242,w293,w346,w407,w464,w519],[w115,w242,w293,w346,w407,w464,w519],[w126,w242,w293,w346,w407,w464,w519],[w130,w242,w293,w346,w407,w464,w519],[w142,w242,w293,w346,w407,w464,w519],[w155,w242,w293,w346,w407,w464,w519],[w159,w242,w293,w346,w407,w464,w519],[w185,w242,w293,w346,w407,w464,w519],[w218,w242,w293,w346,w407,w464,w519],[w228,w242,w293,w346,w407,w464,w519],[w242,w275,w293,w346,w407,w464,w519],[w242,w283,w293,w346,w407,w464,w519],[w242,w293,w331,w346,w407,w464,w519],[w242,w293,w346,w390,w407,w464,w519],[w242,w293,w346,w407,w437,w464,w519],[w242,w293,w346,w407,w445,w464,w519],[w242,w293,w346,w407,w464,w502,w519],[w242,w293,w346,w407,w464,w507,w519],[w242,w293,w346,w407,w464,w518,w519],[w242,w293,w346,w407,w464,w519,w544],[w242,w293,w346,w407,w464,w519,w547],[w242,w293,w346,w407,w464,w519,w551],[w242,w293,w346,w407,w464,w519,w553]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 246) (nx := stop_x_9) (decHints stop_P 1976 [0xd2dfa1f4ba0f0edb,0xfaaf4b02ff0f92f2,0xe2f7bbd3e870dfaa,0xbb1f7b12f9b40f9b,0xcba2f8b30f8bf5fc,0xbc0f2bf2f73f0e2b,0x3f2e870dfaaf03f2,0x1f2b11f60f24f2b8,0x1d2b01f50f14f2b3,0x70df91f91f0e2b0e,0xff1fe1f93f41f2e8,0xf1d1db2fb0fb4fc2,0xee870dfaaf0e1d34,0x5e1d21fc1f44fd2f,0xc2df4b4b72b4b4b7,0xb4b72e7d0df3e4bb,0xb4b4b77b4b4b79b4,0x4b1d4b4bcb4b4b78,0x5f1e7d0df4b85f1e,0x1d7c4f7a3f786f76,0xf4b71e7d0df4b71e,0x91f6e4b99f2e4b75,0xe3ff3fce7d0df91f,0x2b0e7b5e1dc6f26f,0x2df0e7bac2df0e7b,0xf0df0e7b4b0e7b3d,0xbcb0e7b8b3e7b2e5,0xfd4f08f05ff4f0e9,0xe4f1e7b0e5f0df91,0x91f1e1d46fa4f45f,0x6f15f1e7b2e5f0df,0xdf6a1e1d36f37fd,0xecb2e1d7e7bbe5f,0xf0ecb9c2df0ecb2b,0xdf0ecb4b0ecb4d2d,0xb0ecb9b0ecb2e6d0,0x4f96f66f8b2ecb7,0x76f0e6d0df91f25f,0x1d31ecb35f09fb6f,0xf87f2e6d0df91f0e,0xe1d31ecb77f54fa6,0xd1ecbce6d0df91f0,0x8b30ecbdb0e8b4e1,0x8b34b0e8b5d2df8b,0x9b8b8b32eb90df8b,0x3f2df3e8b7b8b8b3,0x2b4bf2ba7fdb0e8b,0xbc3f2b69f1eb90df,0xf57f2b38b2b2e8b2,0xbf3eb90df2b01f50,0xf31e8bf7ff6f59f6,0xe8bdeb90df3c4f89,0xb4b4b3e3a4f47f31,0xf3e4b6c2df4b4b32,0x4b39b4b4b32eca0d,0xe8b4f2df3e8b7b4b,0x3bf1eca0df1e7db0,0x77b0f731e8b70bf7,0x4b38b7e4b2eca0df,0x8bdeca0df0e4bd7f,0x8b8b3e337f19f31e,0xdf0e8b6cf8b8b32b,0xdf8b8b34b0e8b6d2,0x2df1e8b2e7b2e7f0,0x8fe6f7bfdb0e8b5f,0x7b0e7f0dfcaf5bf2,0xaf3c1f38f31e8b1e,0x1e8b1e7b2e7f0dfc,0x7f0df9ba326f79f3,0x7b0e32ea8b3e7bbe,0xb0e9b7d2df0e9b0e,0x3e9b2ed90df0e9b4,0xf2df0e9bcb0e9b8b,0xb29f2b18fdb0e9b6,0x9b2b2e9b1ed90df2,0x2df2b62bc3f2b48f,0xed90df2b11f60ff7,0x7f0bfc9fa9f1e9b3,0xded90df686f88f6e,0xb4b7609f8cf65e9b,0xe4bfb2df4b4b72b4,0xb78b3e9b2eda0df3,0xb7f2df4b4b7cb4b4,0xb1eda0df1e7db0e4,0xf767f6f7182df1e9,0xb3e4b2eda0df77e1,0xa0df0e4bbcf3e4b9,0xb654fa8f65e9bded,0x9beb2df0e9b2b0e9,0xe9b4b0e9b8d2df0e,0x1ecb2e9b2eb21df0,0xcffcfdb0ecb8f2df,0xeb21dfdafccfdcfe,0xf882df61ecb1e9b0,0xe9b2eb21dfdaf621,0xb6c6f982df61ecb1,0x8b3e9b8eb21df2e9,0xd0e2b4b4b70e82e6,0xb79b0b9b77b0b5e3,0xbcb78b0b8b7cb0b7,0xb7f0f0b9f2df7db0,0x8f1e3d4b1e2b4b7d,0x2f74bf768f729f75,0xb70b72e3d77c0f76,0x7192df0b70b70b70,0xfb8f07fde3d0b85f,0x8ff82df62fdcf28,0x2f04f092df62f62f,0x8b2df0e7b2b0e7b6,0xe9d0df0e7b9b7b7b,0xe7bcb0e7b8b3e7b2,0xb4bdb0e7baf2df0,0xe9d0df770df4b0b,0x7f692df592df1e7b,0xaf1f792dfa492dff,0xb4b2e7b2e9d0df4b,0xaa4b0ba0b4b0b4b9,0x92dfa5e7bce9d0df,0xf0ecb2b0ecba77f8,0xdf0ecb8bcbcb7b2d,0xb0ecb9b0ecb2e8d0,0xdb0ecbbf2df3ecb7,0x8d0dfbaf4b0b0b4b,0x2dfe7facfb92df0e,0x4b8b2ff9f81ecba9,0xb0b4b0b4b2e8d0df,0xbaf84b0b88b4b2ec,0xf6af81ecbce8d0df,0x1df1e4b2e2b2e836,0x7b0e2b9b0e2b2eb1,0x1e2bcb0e2b8b0e2b,0x1d1e2b503dfcf2df,0xb03fde2b4b3e2b1d,0xf9e4b1eb11df4b72,0x5a2df4a2dfdeb11d,0x4f6a2df10fccf5bf,0xf25f7a2df10f10fd,0xb0e2b9d2df3e2b10,0x3e7b2e801df0e2b4,0xf2df0e2bcb0e2b8b,0xe2b9bbe2bdb0e2bd,0xdbf71e7b3e801df5,0x1dfaa71cf7a92df7,0x5faa2dfa5e7bce80,0xb0e2bad2df3e2ba3,0xe2b2ebf0df0e2b4,0xf2df3ecb7b0e2b9b,0xb8b00fe2bdb0ecbe,0xba2df73ebf0df1e2,0xa2df70ecb7492df7,0xf81ecbdebf0df87c,0xb3d4b72e846fda2d,0xb4b4b72efa0df3e4,0x78b4b4b77b4b4b79,0xff2df4b4b7cb4b4b,0xdf2e4b2b7db0e4b,0xaf718f7fa2df1efa,0xf73f9bf7db7a7f71,0xf7e4b2efa0df77f2,0x2afdefa0df0e4bbb,0x4f3afdbfcf7bf4af,0xe9bdb66f8bfdbdbf,0x4b0e7bbd2df0e7b0,0xb3e7b2eea0df0e7b,0x3df0e7bcb0e7b8,0x58f2bfa2dfdb0e7b,0xe7b2b2b1eea0df2b,0x2ba2b69f2b9b2df2,0x1e7b3eea0df2b83f,0x2df3bfbb2dfab2df,0xdfaa65fcb2dfab9,0xa76fabfa5e7bceea,0xecbcd2df0ecb0e8b,0xcb2ec90df0ecb4b0,0xdf3ecb7b0ecb9b0e,0x8f2b1afdb0ecb103,0xb9b2df1ec90df2b6,0xf2b82ecb0e2b48f2,0x1c2df3ec90df2b31,0xecb592df182df0cf,0xdec90df8a3f4cf81,0x2e8e4f4c2df81ecb,0x4b7392df72b4b4b7,0x1dfa11df7531df2e,0x76bf71c2df1e7ba1,0xa11df2e4b7741f7a,0x7cb4b4b78b3e7b2e,0x7db0e4b203df4b4b,0xe7b4b4b1ea11df4b,0xbbea11df9ba5e4b2,0x4b7a87f0d2dfa5e7,0xf2e4b7292df72b4b,0xf9f0df9f0df7c21d,0xf781ecb7a9f7ab2d,0x72e9f0df2e4b77c2,0xecb7b4b4b79b4b4b,0xf4b7db0ecb303df3,0x4b2ecb3e4b1e9f0d,0xdf81ecbde9f0df1e,0x2b4b2b72e815f1d2,0xad0df0b72b3d06fe,0xb70b70b70b70b71e,0xb7b2b5ead0df0b70,0xb0e2bcb0e2b9b0e2,0x2b27f0e2bdb0e2b8,0xdfdd2dfdead0df2b,0xd2df84fecfe6fed2,0xf0e2df84f84f05ff,0x7fdd2df2af84f96,0xe7c0dfd40df4a2df,0x7b082df7b2b0e7b0,0x8d2f1e2df81ecb3e,0xe7b2e7c0dfd40df,0xecb3e7b4b7b8e2df,0x7b7b88f3f2e2df81,0xecb2e7b03fe7c0df,0x9b9bdb0ecb403df1,0x83e7b8b8b3e2df8b,0x4f7e2b3e9b7e2b1e,0xb2e9b2e9c0df72b2,0x5e2df7992df2e2b4,0xc0df676e2df7acf7,0xb0e2bcb9e9b06fe9,0x52df0e2bdb0e2b8,0x4b6b6f7e2df62b2b,0xaf0dfc80df4b0b0b,0xb2e9b0c2df2e9b0e,0xa2df59f9e2df0cf2,0xdf4b693fae2df6b,0x7b7b3e9b4b4b2eaf,0x603df0b60b4b0b4b,0xeaf0df2e9b675f4b,0xb8b0e9bcb9e9b01f,0x9b9bc7f0e9bdb0e9,0x8bbe2b6a6fbe2df6,0xc0df72b14f3e2b3e,0x7692df79e2df72e8,0x92df2e2b4b8b8b33,0xfe8c0df37de2df3f,0xf39b2e2b7b2e8b06,0x3db4e8b3345fee2d,0xb0b4b2b2b39f2b2b,0xf0e890df550df4b0,0xbdbfc9f5e2dfbb2d,0xf32b2e8b7c2df2e8,0xe890df4b3b4ffe2d,0xe8b4b4b0b4b0b4b2,0xf4b703df0b3cbcb3,0x5fe890df550df399,0xdf39b2e8b7b2e8b0,0xb3db4e8b33d6f0f2,0x2df4af8b8b55f8b8,0xfc40df5a2dfb8fed,0xdf2e8b1e9b0e8f0d,0xf1f2df32b2e8b8c2,0xb2e8f0dfc40df344,0x2df2e8b4b2e8b1e9,0x2e9b3e3f2f2df30a,0xf8b9b9b01fe8f0df,0x4e8b4e9b2e8b3e2d,0xf78b8bb3f8b8b3db,0xdfa90df2e2b0e79b,0x2e2bf72df1e2ba90,0x73e2b1d1d0e2b57f,0xdf7ae2df72ea90df,0x1d7f9f7fe2df7792,0xdf1a2df2e2b4b70e,0xf2df1e2df06fea90,0xb2b1e1d882df38f1,0xbcb2b1e1d9b2e2b7,0xbbf4b2b1d1d8b2e2,0xdf91f4b192df0b0b,0xf6e2dfcb2df0e790,0x89fde2df4cf1cf88,0xdf1d34f1e1dca2df,0xf0b2b0bcc2dfdc2,0xe790df4b2bea2dff,0xbbcf4b603df0b4b2,0xbd7f4b703df0b4b0,0x90df3e91f4b1e1d0,0xf2f2df2e2df05fe7,0x4e2df1e1d982df79,0xba82df7b0b9b0b7b,0x8b0bcbce2df1e1d9,0x3af0e4b8bb9fcb0b,0xf6a2dff82dffd2df,0x2df1e9b0e6f0df91,0xdda2df47fee2df4c,0xf2b2e9bec2dfa1e1,0x2df1e9b2e6f0df91,0xe1d6af19f0f2df1d,0xe9b2a2df2e9b4ba1,0x1d3e9b01fe6f0df2,0xe9bcba1e1d3e9b1d,0xf0e2df8bf0e7b8b2,0x90df91f7a2df092d,0xdf8cf7e2dfabf0e6,0x2df80e1d31e8baa2,0x690df91f2b2e8bfc,0xfa8fbe2df0d2df2e,0x4b80e1d31e8b892d,0x90df91f3a2df2e8b,0xb80e1d31e8b05fe6,0x4e8b0e1d39b2e8b7,0xcbcb]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 32 = stop_d_10.length := rfl
def stop_d_11 : List (List Nat) := [[w242,w293,w346,w407,w464,w519]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 32) (nx := stop_x_10) (decHints stop_P 49 [0xdf3de1fc1f83ff1f,0x1f50f41fb2f0e431,0xf1dc0fa0f02f03f2,0x2e431df3d1d30f12,0xff2f60f01fc2f73f,0xd40fe2f1d11fbda1,0xd2f31fce431df3d1,0x1d92f93f1db0fb1f,0x1df0fa2f1d]) stop_cfg (stop_l_10) stop_n_10 rfl (by decide +kernel)
def stop_x_11 := toC16 stop_d_11
theorem stop_n_11 : 1 = stop_d_11.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18442505419194716503
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [13, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 10) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127705__k14

theorem PEqualNP.Outside.V_meta_127705__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505419194716503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505419194716503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127705__k14.upper, PEqualNP.Outside.V_meta_127705__k14.lower⟩
