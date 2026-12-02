import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127528__k12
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

def w0 : Nat := 0xcc00cc

def w1 : Nat := 0xa0a0a0a

def w2 : Nat := 0xc0c0c0c

def w3 : Nat := 0xf000f00

def w4 : Nat := 0x44444444

def w5 : Nat := 0x50f050f0

def w6 : Nat := 0x55005500

def w7 : Nat := 0x88cc88cc

def w8 : Nat := 0xaaaaaaaa

def w9 : Nat := 0xaaeeaaee

def w10 : Nat := 0xcc88cc88

def w11 : Nat := 0xcccccccc

def w12 : Nat := 0xf0f0f0f0

def w13 : Nat := 0xfaf0faf0

def w14 : Nat := 0xfafafafa

def w15 : Nat := 0xff00ff00

def w16 : Nat := 0xff00fff0

def w17 : Nat := 0xffaaffaa

def w18 : Nat := 0xffff0000

def w19 : Nat := 0xff000000f0

def w20 : Nat := 0xff000000fa

def w21 : Nat := 0xffff00fff0

def w22 : Nat := 0x55ff000050f0

def w23 : Nat := 0x8a8a00008a8a

def w24 : Nat := 0xa2a20000a2a2

def w25 : Nat := 0xaaaa0000aaaa

def w26 : Nat := 0xaaff0000aafa

def w27 : Nat := 0xcccc0000cccc

def w28 : Nat := 0xff000000ff00

def w29 : Nat := 0xffff0000aaaa

def w30 : Nat := 0xffff0000f0f0

def w31 : Nat := 0xffffff00fff0

def w32 : Nat := 0xa000a000a000a

def w33 : Nat := 0x22002200220022

def w34 : Nat := 0x3c003c003c003c

def w35 : Nat := 0x55005500500050

def w36 : Nat := 0x88008800880088

def w37 : Nat := 0xa000a000a000a0

def w38 : Nat := 0xaa00aa00aa00aa

def w39 : Nat := 0xaa00aa00ee00ee

def w40 : Nat := 0xaa00aacceeccee

def w41 : Nat := 0xba00ba00ba00ba

def w42 : Nat := 0xcc00cc00880088

def w43 : Nat := 0xcc00cc00cc00cc

def w44 : Nat := 0xcc00cc44cc44cc

def w45 : Nat := 0xcc00cc88cc88cc

def w46 : Nat := 0xcc00ccaaeeaaee

def w47 : Nat := 0xee00ee00ee00ee

def w48 : Nat := 0xf000f000f000f0

def w49 : Nat := 0xf800f800f800f8

def w50 : Nat := 0xfa00fa00fa00fa

def w51 : Nat := 0xfe00fe00fe00fe

def w52 : Nat := 0xff000000f00000

def w53 : Nat := 0xff000000fa0000

def w54 : Nat := 0xff000000ff0000

def w55 : Nat := 0xff000005ff0000

def w56 : Nat := 0xff00000fff0000

def w57 : Nat := 0xff000055ff0000

def w58 : Nat := 0xff000055ff5500

def w59 : Nat := 0xff0000fff0ff00

def w60 : Nat := 0xff000c00ff000c

def w61 : Nat := 0xff00ff00aa00aa

def w62 : Nat := 0xff00ff00f000f0

def w63 : Nat := 0xff00ff00fa00fa

def w64 : Nat := 0xff00ff0ff00ff0

def w65 : Nat := 0xff00ff50f050f0

def w66 : Nat := 0xff00fffff0fff0

def w67 : Nat := 0xa0a0a0a0a0a0a0a

def w68 : Nat := 0xaaa0aaa0aaa0aaa

def w69 : Nat := 0xc0c0c0c0c0c0c0c

def w70 : Nat := 0xe0e0e0e0e0e0e0e

def w71 : Nat := 0xf000f000f000f00

def w72 : Nat := 0xf0a0f0a0f0a0f0a

def w73 : Nat := 0xf0f0f0f0a0a0a0a

def w74 : Nat := 0xff00ff00ff00ff0

def w75 : Nat := 0x10f010f010f010f0

def w76 : Nat := 0x1122112211221122

def w77 : Nat := 0x20aa20aa20aa20aa

def w78 : Nat := 0x2222222222222222

def w79 : Nat := 0x22222222aa22aa22

def w80 : Nat := 0x22aa22aa22aa22aa

def w81 : Nat := 0x22fa22fa22fa22fa

def w82 : Nat := 0x22ff222222ff2222

def w83 : Nat := 0x2aaa2aaa2aaa2aaa

def w84 : Nat := 0x3030303030303030

def w85 : Nat := 0x30f030f030f030f0

def w86 : Nat := 0x30fc30fc30fc30fc

def w87 : Nat := 0x3232323232323232

def w88 : Nat := 0x3300330033003300

def w89 : Nat := 0x3300330077007700

def w90 : Nat := 0x3322332233223322

def w91 : Nat := 0x33223322ff22ff22

def w92 : Nat := 0x3330333033303330

def w93 : Nat := 0x3333000077770000

def w94 : Nat := 0x33330000ff330000

def w95 : Nat := 0x33332222ff33aa22

def w96 : Nat := 0x3333330077ff7700

def w97 : Nat := 0x3333333322002200

def w98 : Nat := 0x3333333322222222

def w99 : Nat := 0x3333333330303030

def w100 : Nat := 0x3333333370707070

def w101 : Nat := 0x33333333f030f030

def w102 : Nat := 0x33cc33cc33cc33cc

def w103 : Nat := 0x33ff000033f30000

def w104 : Nat := 0x440044004c0c4c0c

def w105 : Nat := 0x44004400cc88cc88

def w106 : Nat := 0x4444444444444444

def w107 : Nat := 0x4444444444cc44cc

def w108 : Nat := 0x444444444c4c4c4c

def w109 : Nat := 0x4488448844884488

def w110 : Nat := 0x44cc44cc40cc40cc

def w111 : Nat := 0x44cc44cc44cc44cc

def w112 : Nat := 0x4c4c4c4c4c4c4c4c

def w113 : Nat := 0x5000500050005000

def w114 : Nat := 0x5050505050505050

def w115 : Nat := 0x50a050a050a050a0

def w116 : Nat := 0x50f050f050f050f0

def w117 : Nat := 0x5454545454545454

def w118 : Nat := 0x54a854a854a854a8

def w119 : Nat := 0x5500550011001100

def w120 : Nat := 0x5500550050005000

def w121 : Nat := 0x5500550055005500

def w122 : Nat := 0x5500550055445544

def w123 : Nat := 0x550055005f005f00

def w124 : Nat := 0x550055005f0a5f0a

def w125 : Nat := 0x55005500dd00dd00

def w126 : Nat := 0x55005500ddccddcc

def w127 : Nat := 0x55005500ffaaffaa

def w128 : Nat := 0x5500ff005500ff00

def w129 : Nat := 0x5500ffff5000f0f0

def w130 : Nat := 0x5500ffff5500f5f0

def w131 : Nat := 0x5544554455445544

def w132 : Nat := 0x5550555055505550

def w133 : Nat := 0x5555000050500000

def w134 : Nat := 0x5555000055550000

def w135 : Nat := 0x555500005f5f0000

def w136 : Nat := 0x5555444455550044

def w137 : Nat := 0x5555550055555500

def w138 : Nat := 0x5555555500440044

def w139 : Nat := 0x5555555550505050

def w140 : Nat := 0x5555555555005500

def w141 : Nat := 0x5555555555505550

def w142 : Nat := 0x5555ffff5050f0f0

def w143 : Nat := 0x55aa55aa55aa55aa

def w144 : Nat := 0x55ff000050f00000

def w145 : Nat := 0x55ff000055ff0000

def w146 : Nat := 0x55ff550055ff5500

def w147 : Nat := 0x55ff55ff50f050f0

def w148 : Nat := 0x55ff55ff50fa50fa

def w149 : Nat := 0x5f005f005f005f00

def w150 : Nat := 0x8080808080808080

def w151 : Nat := 0x8888888888888888

def w152 : Nat := 0x8888888888cc88cc

def w153 : Nat := 0x88888888cc88cc88

def w154 : Nat := 0x88888888ff88ff88

def w155 : Nat := 0x88aa88aa88aa88aa

def w156 : Nat := 0x88cc88cc88cc88cc

def w157 : Nat := 0x8a8a8a8a8a8a8a8a

def w158 : Nat := 0x9090909090909090

def w159 : Nat := 0xa0a0a0a0a0a0a0a0

def w160 : Nat := 0xa0a8a0a8a0a8a0a8

def w161 : Nat := 0xa0aaa0aaa0aaa0aa

def w162 : Nat := 0xa0f0a0f0a0f0a0f0

def w163 : Nat := 0xa0faa0faa0faa0fa

def w164 : Nat := 0xa2aaa2aaa2aaa2aa

def w165 : Nat := 0xa888a888a888a888

def w166 : Nat := 0xa8a8a8a8a8a8a8a8

def w167 : Nat := 0xa8aaa8aaa8aaa8aa

def w168 : Nat := 0xaa00aa00aa00aa00

def w169 : Nat := 0xaa00aa00aa0aaa0a

def w170 : Nat := 0xaa00aa00aa88aa88

def w171 : Nat := 0xaa00aa00af00af00

def w172 : Nat := 0xaa00aa00ee00ee00

def w173 : Nat := 0xaa00aa00eecceecc

def w174 : Nat := 0xaa00aaaaaa00aaaa

def w175 : Nat := 0xaa00aaffaa0aaafa

def w176 : Nat := 0xaa00ff00aa00ff00

def w177 : Nat := 0xaa00ffffaa00faf0

def w178 : Nat := 0xaa0aaa0aaa0aaa0a

def w179 : Nat := 0xaa22aa22aa22aa22

def w180 : Nat := 0xaaa0aaa0aaa0aaa0

def w181 : Nat := 0xaaa8aaa8aaa8aaa8

def w182 : Nat := 0xaaaa0000a0a00000

def w183 : Nat := 0xaaaa0000aaaa0000

def w184 : Nat := 0xaaaa0000aaaa0a0a

def w185 : Nat := 0xaaaa0000afaf0000

def w186 : Nat := 0xaaaa8888aaaa0088

def w187 : Nat := 0xaaaaaa00aaaaaa00

def w188 : Nat := 0xaaaaaaaa00aa00aa

def w189 : Nat := 0xaaaaaaaa22222222

def w190 : Nat := 0xaaaaaaaaa0a0a0a0

def w191 : Nat := 0xaaaaaaaaa0aaa0aa

def w192 : Nat := 0xaaaaaaaaaa00aa00

def w193 : Nat := 0xaaaaaaaaaaaaaaaa

def w194 : Nat := 0xaaaaaaaaafaaafaa

def w195 : Nat := 0xaaaaaaaaeeeeeeee

def w196 : Nat := 0xaaaaaaaaffa0ffa0

def w197 : Nat := 0xaaaaaaaaffaaffaa

def w198 : Nat := 0xaaaaffffa0a0f0f0

def w199 : Nat := 0xaaaaffffaaaafafa

def w200 : Nat := 0xaaeeaaeeaaeeaaee

def w201 : Nat := 0xaaf0aaf0aaf0aaf0

def w202 : Nat := 0xaafaaafaaafaaafa

def w203 : Nat := 0xaaff0000a0f00000

def w204 : Nat := 0xaaff0000a0ff0000

def w205 : Nat := 0xaaff0000aafa0000

def w206 : Nat := 0xaaff0000aaff0000

def w207 : Nat := 0xaaffaa00aafaaa0a

def w208 : Nat := 0xaaffaa00aaffaa00

def w209 : Nat := 0xaaffaaaaaaffaaaa

def w210 : Nat := 0xaaffaaffa0f0a0f0

def w211 : Nat := 0xaaffaaffaa00aa00

def w212 : Nat := 0xaaffaaffaafaaafa

def w213 : Nat := 0xaeaeaeaeaeaeaeae

def w214 : Nat := 0xafaaafaaafaaafaa

def w215 : Nat := 0xb0b0b0b0b0b0b0b0

def w216 : Nat := 0xb8b8b8b8b8b8b8b8

def w217 : Nat := 0xbabababababababa

def w218 : Nat := 0xc0c0c0c0c0c0c0c0

def w219 : Nat := 0xc0ccc0ccc0ccc0cc

def w220 : Nat := 0xc8c8c8c8c8c8c8c8

def w221 : Nat := 0xcc00cc00000c000c

def w222 : Nat := 0xcc00cc0088008800

def w223 : Nat := 0xcc00cc00cc00cc00

def w224 : Nat := 0xcc00cc00cc08cc08

def w225 : Nat := 0xcc00cc00cc0ccc0c

def w226 : Nat := 0xcc00cc00cc88cc88

def w227 : Nat := 0xcc00ccffcc0cccfc

def w228 : Nat := 0xcc88cc88c888c888

def w229 : Nat := 0xcc88cc88cc88cc88

def w230 : Nat := 0xcc88cc88cc8ccc8c

def w231 : Nat := 0xccc0ccc0ccc0ccc0

def w232 : Nat := 0xcccc000088880808

def w233 : Nat := 0xcccc00cccccc00cc

def w234 : Nat := 0xcccc8888cccc8888

def w235 : Nat := 0xcccccccc00000000

def w236 : Nat := 0xcccccccc00880088

def w237 : Nat := 0xcccccccc00cc000c

def w238 : Nat := 0xcccccccc00cc00cc

def w239 : Nat := 0xcccccccc040c040c

def w240 : Nat := 0xcccccccc88008800

def w241 : Nat := 0xcccccccc88888888

def w242 : Nat := 0xcccccccc88cc88cc

def w243 : Nat := 0xccccccccc0c0c0c0

def w244 : Nat := 0xccccccccc0ccc0cc

def w245 : Nat := 0xccccccccc8c8c8c8

def w246 : Nat := 0xcccccccccc88cc88

def w247 : Nat := 0xcccccccccccccccc

def w248 : Nat := 0xccccccccffccffcc

def w249 : Nat := 0xccccffff00ccf0fc

def w250 : Nat := 0xccccffff8888f8f8

def w251 : Nat := 0xccfcccfcccfcccfc

def w252 : Nat := 0xccff000088ff0000

def w253 : Nat := 0xccffcc00ccfccc0c

def w254 : Nat := 0xccffccff00fc00fc

def w255 : Nat := 0xccffccff88f888f8

def w256 : Nat := 0xccffccffccfcccfc

def w257 : Nat := 0xcfcccfcccfcccfcc

def w258 : Nat := 0xcffccffccffccffc

def w259 : Nat := 0xd0c0d0c0d0c0d0c0

def w260 : Nat := 0xd0d0d0d0d0d0d0d0

def w261 : Nat := 0xdd00dd00dd00dd00

def w262 : Nat := 0xdd88dd88dd88dd88

def w263 : Nat := 0xddccddcc55885588

def w264 : Nat := 0xddccddccdd88dd88

def w265 : Nat := 0xddccddccddccddcc

def w266 : Nat := 0xdddd000055dd0000

def w267 : Nat := 0xddddccccdddd8888

def w268 : Nat := 0xddddddddd0d0d0d0

def w269 : Nat := 0xddddddddd8d8d8d8

def w270 : Nat := 0xe0e0e0e0e0e0e0e0

def w271 : Nat := 0xeaeaeaeaeaeaeaea

def w272 : Nat := 0xecececececececec

def w273 : Nat := 0xecfcecfcecfcecfc

def w274 : Nat := 0xee00ee00ee00ee00

def w275 : Nat := 0xeecceeccaa88aa88

def w276 : Nat := 0xeecceeccaf88af88

def w277 : Nat := 0xeecceecceecceecc

def w278 : Nat := 0xeeeecccca8a88888

def w279 : Nat := 0xeeeeeeeea0eca0ec

def w280 : Nat := 0xeeeeeeeea8a8a8a8

def w281 : Nat := 0xeeeeeeeeaaaaaaaa

def w282 : Nat := 0xeeeeeeeeaaeeaaee

def w283 : Nat := 0xeeeeeeeeecececec

def w284 : Nat := 0xeeeeeeeeeeeeeeee

def w285 : Nat := 0xeeeeffffa8a8f8f8

def w286 : Nat := 0xeeffeeffa8f8a8f8

def w287 : Nat := 0xf000f000f000f000

def w288 : Nat := 0xf0a0f0a0f0a0f0a0

def w289 : Nat := 0xf0c0f0c0f0c0f0c0

def w290 : Nat := 0xf0f0f0f0f0f0f0f0

def w291 : Nat := 0xf0fcf0fcf0fcf0fc

def w292 : Nat := 0xf0fff0fcf0fff0fc

def w293 : Nat := 0xf2f2f2f2f2f2f2f2

def w294 : Nat := 0xf3f3f300f3f3f300

def w295 : Nat := 0xf4f4f4f4f4f4f4f4

def w296 : Nat := 0xf8f8f8f800f800f8

def w297 : Nat := 0xf8f8f8f8f8f8f8f8

def w298 : Nat := 0xfa00fa00fa00fa00

def w299 : Nat := 0xfaa0faa0faa0faa0

def w300 : Nat := 0xfaaafaaafaaafaaa

def w301 : Nat := 0xfac0fac0fac0fac0

def w302 : Nat := 0xfaf0faf0faf0faf0

def w303 : Nat := 0xfaf0faf0fef0fef0

def w304 : Nat := 0xfafafafafaf0faf0

def w305 : Nat := 0xfafafafafafafafa

def w306 : Nat := 0xfc00fc00fc00fc00

def w307 : Nat := 0xfca8fca8fca8fca8

def w308 : Nat := 0xfcf0fcf0f8f0f8f0

def w309 : Nat := 0xfcf0fcf0fcf0fcf0

def w310 : Nat := 0xfcfcfcfcfcfcfcfc

def w311 : Nat := 0xfefefefefefefefe

def w312 : Nat := 0xff000000ff000000

def w313 : Nat := 0xff00aa00ff00aa00

def w314 : Nat := 0xff00ff0033003300

def w315 : Nat := 0xff00ff0055005500

def w316 : Nat := 0xff00ff00aa00aa00

def w317 : Nat := 0xff00ff00aa0aaa0a

def w318 : Nat := 0xff00ff00f000f000

def w319 : Nat := 0xff00ff00f500f500

def w320 : Nat := 0xff00ff00fa00fa00

def w321 : Nat := 0xff00ff00ff00ff00

def w322 : Nat := 0xff00ff00ff0aff0a

def w323 : Nat := 0xff00ff00ffaaffaa

def w324 : Nat := 0xff00ff00ffccffcc

def w325 : Nat := 0xff00ffaaff00ffaa

def w326 : Nat := 0xff00fffff000f0f0

def w327 : Nat := 0xff00ffffff00fff0

def w328 : Nat := 0xff02ff02ff02ff02

def w329 : Nat := 0xff20ff20ff20ff20

def w330 : Nat := 0xff22ff22ff22ff22

def w331 : Nat := 0xff30ff30ff30ff30

def w332 : Nat := 0xff33ff33aa22aa22

def w333 : Nat := 0xff50ff50ff50ff50

def w334 : Nat := 0xff55ff55aa00aa00

def w335 : Nat := 0xff55ff55f050f050

def w336 : Nat := 0xff55ff55ff50ff50

def w337 : Nat := 0xff80ff80ff80ff80

def w338 : Nat := 0xff88ff88ff88ff88

def w339 : Nat := 0xffa0ffa0ffa0ffa0

def w340 : Nat := 0xffa2ffa2ffa2ffa2

def w341 : Nat := 0xffaaffaa00aa00aa

def w342 : Nat := 0xffaaffaa33223322

def w343 : Nat := 0xffaaffaa55005500

def w344 : Nat := 0xffaaffaabbaabbaa

def w345 : Nat := 0xffaaffaaf0a0f0a0

def w346 : Nat := 0xffaaffaafaaafaaa

def w347 : Nat := 0xffaaffaaff22ff22

def w348 : Nat := 0xffaaffaaffa0ffa0

def w349 : Nat := 0xffaaffaaffaaffaa

def w350 : Nat := 0xffaaffaaffeeffee

def w351 : Nat := 0xffc0ffc0ffc0ffc0

def w352 : Nat := 0xffccffccaa88aa88

def w353 : Nat := 0xffccffccff88ff88

def w354 : Nat := 0xffccffccffccffcc

def w355 : Nat := 0xffe0ffe0ffe0ffe0

def w356 : Nat := 0xfff0fff0faf0faf0

def w357 : Nat := 0xfff0fff0fff0fff0

def w358 : Nat := 0xffff000000ff0000

def w359 : Nat := 0xffff0000aa000000

def w360 : Nat := 0xffff0000aaaa0000

def w361 : Nat := 0xffff0000f0f00000

def w362 : Nat := 0xffff0000ffff0000

def w363 : Nat := 0xffff0000ffffcccc

def w364 : Nat := 0xffff0000ffffff00

def w365 : Nat := 0xffff0c0cffff0c0c

def w366 : Nat := 0xffff2222ffffaa22

def w367 : Nat := 0xffff3030ffff3030

def w368 : Nat := 0xffff3300ffff7700

def w369 : Nat := 0xffff5500ffff5500

def w370 : Nat := 0xffffaaaaffffaaaa

def w371 : Nat := 0xffffaeaeffffaeae

def w372 : Nat := 0xffffbabaffffbaba

def w373 : Nat := 0xffffcc00ffffcc0c

def w374 : Nat := 0xffffccccffff00cc

def w375 : Nat := 0xffffccccffff8888

def w376 : Nat := 0xfffff0f0fffff0f0

def w377 : Nat := 0xffffff00aaaaaa00

def w378 : Nat := 0xffffff00f0f0f000

def w379 : Nat := 0xffffff00f5f5f500

def w380 : Nat := 0xffffff00fafafa00

def w381 : Nat := 0xffffff00fff0ff00

def w382 : Nat := 0xffffff00ffff5500

def w383 : Nat := 0xffffff00ffffaa00

def w384 : Nat := 0xffffff00fffff000

def w385 : Nat := 0xffffff00fffffa00

def w386 : Nat := 0xffffff00ffffff00

def w387 : Nat := 0xffffffff00000000

def w388 : Nat := 0xffffffff00aa00aa

def w389 : Nat := 0xffffffff00cc00cc

def w390 : Nat := 0xffffffff44cc44cc

def w391 : Nat := 0xffffffff55005500

def w392 : Nat := 0xffffffff88888888

def w393 : Nat := 0xffffffff88cc88cc

def w394 : Nat := 0xffffffffa0f0a0f0

def w395 : Nat := 0xffffffffaa00aa00

def w396 : Nat := 0xffffffffaa22aa22

def w397 : Nat := 0xffffffffaaaaaaaa

def w398 : Nat := 0xffffffffaaeeaaee

def w399 : Nat := 0xffffffffcc88cc88

def w400 : Nat := 0xffffffffcccccccc

def w401 : Nat := 0xfffffffff0f0f0f0

def w402 : Nat := 0xfffffffffaf0faf0

def w403 : Nat := 0xfffffffffafafafa

def w404 : Nat := 0xffffffffff00ff00

def w405 : Nat := 0xffffffffffaaffaa

def w406 : Nat := 0xfffffffffff0fff0

def n6_T : Nat := 0x4444444444444444
def n6_R : List Nat := [0,1]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
theorem n6_L : LowN true n6_R n6_T 1 := lowCount n6_B (by decide)

def n9_T : Nat := 0x4e4e4e4e4e4e4e4e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,64]
def n9_QM : List Nat := [1,16,32,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n11_T : Nat := 0x3a3a3a3a3a3a3a3a
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16,32]
def n11_QM : List Nat := [1,4,64,0x80]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d2_0 : List (List Nat) := [[w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 1) rfl rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 1 = n11_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 3 :=
  lowSearch n11_B n11_l2 (by decide +kernel)

def n12_T : Nat := 0x30a830a830a830a8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n12_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n12_B n11_B n11_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n12_s0
  · exact n12_s1
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1,0,2,1]],[3,5,7,12,13],[0,1,2,4,6,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,32,0x80,0x1000,0x2000]
def n12_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x800,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w38,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
def n12_d4_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 1) (nx := n12_x3) (hintWords 4 32 [0xd8]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)

def n14_T : Nat := 0x7474747474747474
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,16,32,64]
def n14_QM : List Nat := [1,2,8,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d2_0 : List (List Nat) := [[w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)

def n15_T : Nat := 0x7400740074007400
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[10,12,13,14],[0,1,2,3,4,5,6,7,8,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [0x400,0x1000,0x2000,0x4000]
def n15_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n18_T : Nat := 0x74fc74fc74fc74fc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n9_B n9_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,4,5,6,7,10,12,13,14],[0,1,8,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x1000,0x2000,0x4000]
def n18_QM : List Nat := [1,2,0x100,0x200,0x800,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n21_T : Nat := 0x5fcc5fcc5fcc5fcc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n11_B n11_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,6,7,8,9,10,11,12,14],[0,1,4,5,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000]
def n21_QM : List Nat := [1,2,16,32,0x2000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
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

def n22_T : Nat := 0x5f50ccc05f50ccc0
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n22_B n12_B n12_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[6,7,10,11,14,15,20,22,24,25,26,27,28,30],[2,3,4,5,8,9,12,13,16,17,18,19,21,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [64,0x80,0x400,0x800,0x4000,0x8000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000]
def n22_QM : List Nat := [4,8,16,32,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x20000000,0x80000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d5_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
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

def n30_T : Nat := 0xcacacacacacacaca
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,64,0x80]
def n30_QM : List Nat := [1,4,16,32]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 15 4 4 16 0x1111 0xffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d2_0 : List (List Nat) := [[w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 1) rfl rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 1 = n30_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 3 :=
  lowSearch n30_B n30_l2 (by decide +kernel)

def n32_T : Nat := 0x3022302230223022
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,5,12,13],[0,2,3,4,6,7,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,32,0x1000,0x2000]
def n32_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n34_T : Nat := 0xf0e2f0e2f0e2f0e2
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n34_B n30_B n30_L (by decide +kernel)
def n34_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,5,6,7,12,13,14,15],[0,2,3,4,8,9,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,32,64,0x80,0x1000,0x2000,0x4000,0x8000]
def n34_QM : List Nat := [1,4,8,16,0x100,0x200,0x400,0x800]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n39_T : Nat := 0xf000e020f000e02
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n39_B n32_B n32_L (by decide +kernel)
def n39_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,9,10,11,24,25,26,27],[0,2,3,5,8,13,14,15,16,17,18,19,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,0x200,0x400,0x800,0x1000000,0x2000000,0x4000000,0x8000000]
def n39_QM : List Nat := [1,4,8,32,0x100,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 65535 8 16 65536 0x10001000100010001000100010001 0xffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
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

def n44_T : Nat := 0x5f504c405f504c40
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n44_B n15_B n15_L (by decide +kernel)
def n44_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[6,10,11,14,20,22,24,25,26,27,28,30],[2,3,4,7,8,9,12,15,16,17,18,19,21,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [64,0x400,0x800,0x4000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000]
def n44_QM : List Nat := [4,8,16,0x80,0x100,0x200,0x1000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x20000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 1 1 65535 12 16 65536 0x100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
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

def n46_T : Nat := 0x3074307430743074
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n9_B n9_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,4,5,6,12,13],[0,1,3,7,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,16,32,64,0x1000,0x2000]
def n46_QM : List Nat := [1,2,8,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)

def n47_T : Nat := 0x4242424242424242
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,64]
def n47_QM : List Nat := [1,4,8,16,32,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 63 2 6 64 65 0xfff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d2_0 : List (List Nat) := [[w193,w247,w297],[w112,w193,w290],[w193,w220,w290],[w70,w193,w247],[w67,w114,w247],[w193,w218,w310],[w213,w247,w290],[w157,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 1) rfl rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 8 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w151,w193,w247,w290],[w193,w247,w284,w290],[w67,w193,w247,w290],[w106,w193,w247,w290],[w193,w218,w247,w290],[w193,w247,w290,w310],[w69,w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 8) (nx := n47_x2) (hintWords 16 16 [0xf655c43a90]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 7 = n47_d3.length := by decide +kernel
def n47_d4_0 : List (List Nat) := [[w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 7) (nx := n47_x3) (hintWords 16 16 [0xd654a2873910]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)

def n48_T : Nat := 0x42004200420042
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xff,5,[0,1,2],false) :=
  mkSlice (w := 0) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0xff,5,[0,1,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,6],[0,2,3,4,5,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,64]
def n48_QM : List Nat := [1,4,8,16,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 13 13 16383 2 14 16384 0x4001 0xfffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n49_T : Nat := 0xf4e0f4e0f4e0f4e
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n11_B n11_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,6,8,9,10,11],[0,4,5,7,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,64,0x100,0x200,0x400,0x800]
def n49_QM : List Nat := [1,16,32,0x80,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)

def n50_T : Nat := 0x4e424e424e424e42
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xff,5,[0,1,2],false) :=
  mkSlice (w := 0) n50_B n47_B n47_L (by decide +kernel)
def n50_Z : List SliceD := [(0xff,5,[0,1,2],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,6,9,10,11,14],[0,2,3,4,5,7,8,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,64,0x200,0x400,0x800,0x4000]
def n50_QM : List Nat := [1,4,8,16,32,0x80,0x100,0x1000,0x2000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0xf004e420f004e42
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n51_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n51_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n51_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n51_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s7 : SliceProp true n51_R n51_T (0x11110000,1,[2,3],false) :=
  mkSlice (w := 16) n51_B n6_B n6_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,6,[0,1,2,3],false),(0x11110000,1,[2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
  · exact n51_s7
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(3,1,2)]),(0,[]),(1,[]),(4,[(2,1,2),(1,0,4)]),(6,[(1,0,1)]),(2,[]),(3,[(1,1,3)]),(3,[]),(6,[(1,0,1),(0,2,4)]),(0,[(0,0,1)]),(4,[(1,0,1),(0,2,4)]),(0,[(2,0,1)]),(4,[(1,0,1),(3,2,4)]),(7,[]),(1,[(2,0,1)]),(6,[(1,0,1),(3,2,4)]),(6,[]),(6,[(3,0,1)]),(4,[(3,1,2),(1,0,4)]),(6,[(1,0,2)]),(6,[(3,0,2),(1,3,4)]),(6,[(3,0,2)]),(6,[(0,1,2)]),(6,[(0,1,2),(1,3,4)]),(6,[(1,1,2)]),(6,[(2,1,2),(1,0,4)]),(6,[(2,1,2)]),(4,[(2,1,2),(1,3,4)]),(0,[(1,1,2)]),(6,[(1,2,3)]),(6,[(3,1,2),(1,0,4)]),(6,[(3,1,2),(1,3,4)]),(6,[(3,1,2)]),(2,[(1,0,3)]),(4,[(3,1,2),(1,3,4)]),(5,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,6,9,10,11,14,24,25,26,27],[0,2,3,4,5,7,8,12,13,15,16,17,18,19,22,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,64,0x200,0x400,0x800,0x4000,0x1000000,0x2000000,0x4000000,0x8000000]
def n51_QM : List Nat := [1,4,8,16,32,0x80,0x100,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x40000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 48 48 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d2_0 : List (List Nat) := [[w247,w292,w371]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l2_0 : LevelN true n51_T 2 n51_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 1) rfl rfl (by decide +kernel)
def n51_d2 : List (List Nat) := n51_d2_0
theorem n51_l2 : LevelN true n51_T 2 n51_d2 := n51_l2_0
def n51_x2 := toC16 n51_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len2 : 1 = n51_d2.length := by decide +kernel
def n51_d3_0 : List (List Nat) := [[w60,w247,w290,w371],[w193,w247,w292,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 1) (nx := n51_x2) (hintWords 64 10 [0xc30]) n51_cfg n51_l2 n51_len2 rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 2 = n51_d3.length := by decide +kernel
def n51_d4_0 : List (List Nat) := [[w70,w114,w247,w321,w362],[w193,w284,w290,w321,w365],[w70,w193,w247,w357,w362],[w213,w247,w290,w357,w362],[w247,w290,w321,w365,w371],[w24,w247,w290,w321,w365],[w193,w247,w290,w357,w365],[w60,w193,w247,w290,w365],[w247,w290,w321,w367,w372],[w23,w247,w290,w321,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 2) (nx := n51_x3) (hintWords 64 10 [0xb70c70952]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 10 = n51_d4.length := by decide +kernel
def n51_d5_0 : List (List Nat) := [[w114,w247,w284,w290,w321,w362],[w69,w193,w284,w290,w321,w362],[w193,w247,w270,w321,w362],[w70,w193,w247,w290,w321,w362],[w70,w193,w247,w321,w362],[w193,w247,w284,w290,w357,w362],[w193,w247,w290,w295,w321,w362],[w106,w247,w290,w305,w321,w362],[w106,w193,w290,w310,w321,w362],[w106,w193,w247,w290,w357,w362],[w193,w247,w290,w305,w357,w362],[w193,w247,w290,w333,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 10) (nx := n51_x4) (hintWords 64 10 [0x513554513c4dc0f,0x5d9632c173d64d4,0x82081ec936db697,32]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_1 : List (List Nat) := [[w193,w247,w271,w290,w321,w362],[w193,w247,w290,w351,w362],[w117,w193,w247,w290,w321,w362],[w193,w247,w290,w310,w357,w362],[w193,w213,w247,w290,w321,w362],[w213,w247,w290,w321,w362],[w193,w247,w290,w321,w365],[w69,w193,w247,w290,w357,w362],[w193,w217,w247,w290,w321,w362],[w217,w247,w290,w321,w362],[w193,w247,w290,w331,w362],[w193,w247,w290,w321,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_1 : LevelN true n51_T 5 n51_d5_1 :=
  levelStep_fast (nl := 10) (nx := n51_x4) (hintWords 64 10 [0x5d85c00238e38d6,0xc6594fce5965959,0x9e7d8e9923b5d0e,0xa9346aaa9da8cf7,0xe0002baebade4ea,0x2e4ec453479]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5_2 : List (List Nat) := [[w132,w193,w247,w290,w357,w362],[w193,w231,w247,w290,w357,w362],[w92,w193,w247,w290,w357,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_2 : LevelN true n51_T 5 n51_d5_2 :=
  levelStep_fast (nl := 10) (nx := n51_x4) (hintWords 2 64 []) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := (n51_d5_0 ++ (n51_d5_1 ++ n51_d5_2))
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := (LevelN_append n51_l5_0 (LevelN_append n51_l5_1 n51_l5_2))
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 27 = n51_d5.length := by decide +kernel
def n51_d6_0 : List (List Nat) := [[w193,w247,w284,w290,w321,w362],[w106,w193,w247,w290,w321,w362],[w193,w247,w290,w305,w321,w362],[w114,w193,w247,w290,w321,w362],[w193,w218,w247,w290,w321,w362],[w193,w247,w290,w310,w321,w362],[w69,w193,w247,w290,w321,w362],[w84,w193,w247,w290,w321,w362],[w193,w247,w290,w357,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 27) (nx := n51_x5) (hintWords 128 9 [0x1060347041c3468d,0x1020081312234190,0x22d199122c8991,0x26a708103800102,0x2639b0e023410e,0xe1a70e9d3800204,0x41ce0e9d1adc68d,0xd1adc6847274e84,0xe2238f9f262098d,0x1f3e19d0d0e7cf91,0x13387cf9c0018300,0x13001468e2244706,0x2142700001021d88,0x2142346931a3581c,0xd78350a1104d0a1,0xc1c2c7224454a8e,0x1c00004897a24700,0x2244387131c71122,0xd2235c114488493,0x1118447131c9123e,0xa140053f1c2d224,0x41803869c4890e00,0x143848e1a3470e,0x264d0930e380058b,0xe4c98b971cc4e1c,0x264c2e1a64c4c70e,0x111a348918b1088d,0xc1918611002470a,0x1c58b23ac2270000,0x2c584c7111cb161c,0x2874a1ca86aa0613,0x2952a54c850bd413,0x2f5f249c37e4d4a9,0xa54a952a54ca,0x2952a54a952a5480]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6 : List (List Nat) := n51_d6_0
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := n51_l6_0
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 9 = n51_d6.length := by decide +kernel
def n51_d7_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_0 : LevelN true n51_T 7 n51_d7_0 :=
  levelStep_fast (nl := 9) (nx := n51_x6) (hintWords 64 10 [0xccdc8dc4dc0d,0xd7471c71c71c000,0x71c71c000000df6,0x71c00003800071c,0x71c]) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7 : List (List Nat) := n51_d7_0
theorem n51_l7 : LevelN true n51_T 7 n51_d7 := n51_l7_0
def n51_x7 := toC16 n51_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len7 : 1 = n51_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 8 :=
  lowSearch n51_B n51_l7 (by decide +kernel)

def n55_T : Nat := 0x1008100810081008
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
def n55_Z : List SliceD := []
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by simp [n55_Z]
def n55_C : List (Nat × List (Nat × Nat × Nat)) := []
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[],[2],[0],[0,2],[1,0,2,1],[1,0,2,1,2],[2,1,0,2,1,2],[2,1,0,2,1]],[3,12],[0,1,2,4,5,6,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [8,0x1000]
def n55_QM : List Nat := [1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 0 0 16383 2 14 16384 0x4001 0xfffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d2_0 : List (List Nat) := [[w49,w284,w290],[w193,w247,w299],[w32,w113,w247],[w151,w158,w321],[w193,w258,w357],[w75,w151,w321],[w80,w251,w290],[w193,w251,w309],[w161,w251,w290],[w163,w247,w290],[w81,w247,w290],[w193,w251,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2_0 : LevelN true n55_T 2 n55_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n55_cfg (LevelN_nil true n55_T 1) rfl rfl (by decide +kernel)
def n55_d2_1 : List (List Nat) := [[w50,w247,w260],[w161,w247,w288],[w161,w247,w289],[w50,w272,w290],[w50,w277,w290],[w193,w247,w301],[w50,w116,w247],[w80,w247,w288],[w80,w247,w289],[w38,w273,w290],[w38,w247,w259],[w34,w84,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2_1 : LevelN true n55_T 2 n55_d2_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n55_cfg (LevelN_nil true n55_T 1) rfl rfl (by decide +kernel)
def n55_d2_2 : List (List Nat) := [[w38,w115,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2_2 : LevelN true n55_T 2 n55_d2_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n55_cfg (LevelN_nil true n55_T 1) rfl rfl (by decide +kernel)
def n55_d2 : List (List Nat) := (n55_d2_0 ++ (n55_d2_1 ++ n55_d2_2))
theorem n55_l2 : LevelN true n55_T 2 n55_d2 := (LevelN_append n55_l2_0 (LevelN_append n55_l2_1 n55_l2_2))
def n55_x2 := toC16 n55_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len2 : 25 = n55_d2.length := by decide +kernel
def n55_d3_0 : List (List Nat) := [[w193,w247,w290,w321],[w151,w284,w290,w321],[w193,w247,w290,w330],[w161,w247,w290,w321],[w193,w247,w290,w339],[w80,w247,w290,w321],[w166,w247,w290,w321],[w50,w193,w247,w290],[w38,w121,w247,w290],[w151,w193,w215,w321],[w193,w247,w290,w337],[w83,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 2 64 []) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_1 : List (List Nat) := [[w193,w247,w300,w357],[w165,w247,w290,w321],[w49,w193,w247,w290],[w36,w284,w290,w321],[w36,w88,w193,w290],[w74,w193,w247,w290],[w74,w193,w247,w287],[w74,w193,w247,w357],[w151,w270,w290,w321],[w32,w193,w247,w287],[w151,w271,w290,w321],[w80,w247,w287,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_1 : LevelN true n55_T 3 n55_d3_1 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 256 8 [0x3680679898000164,0x21e6504]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_2 : List (List Nat) := [[w38,w159,w247,w287],[w193,w216,w290,w321],[w193,w251,w290,w357],[w38,w284,w290,w354],[w50,w247,w284,w290],[w166,w284,w290,w321],[w193,w201,w247,w290],[w32,w114,w247,w321],[w193,w247,w290,w355],[w75,w193,w247,w321],[w181,w247,w290,w321],[w51,w193,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_2 : LevelN true n55_T 3 n55_d3_2 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 8 21 [42]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_3 : List (List Nat) := [[w193,w247,w290,w329],[w164,w247,w290,w321],[w193,w247,w293,w330],[w161,w257,w290,w321],[w159,w214,w247,w321],[w38,w202,w247,w290],[w48,w193,w257,w321],[w159,w193,w257,w321],[w38,w193,w251,w290],[w50,w202,w247,w290],[w193,w247,w290,w328],[w167,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_3 : LevelN true n55_T 3 n55_d3_3 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 128 9 [0x1255a886951]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_4 : List (List Nat) := [[w161,w219,w290,w321],[w161,w247,w290,w349],[w38,w247,w261,w290],[w80,w247,w261,w290],[w161,w247,w290,w354],[w38,w247,w260,w321],[w48,w161,w247,w290],[w48,w87,w193,w321],[w48,w193,w247,w298],[w38,w48,w114,w247],[w48,w80,w247,w290],[w48,w193,w247,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_4 : LevelN true n55_T 3 n55_d3_4 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 256 8 [0x706e08090ea00dbb,0xb39060a5926]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_5 : List (List Nat) := [[w38,w277,w290,w321],[w38,w116,w247,w321],[w193,w272,w290,w339],[w80,w247,w309,w321],[w193,w247,w302,w349],[w193,w247,w302,w354],[w38,w272,w290,w321],[w166,w272,w290,w321],[w80,w85,w247,w321],[w80,w247,w290,w349],[w38,w149,w247,w290],[w80,w247,w290,w354]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_5 : LevelN true n55_T 3 n55_d3_5 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 256 8 [0x149f13c111a601be]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_6 : List (List Nat) := [[w102,w193,w247,w290],[w50,w159,w247,w290],[w159,w193,w247,w298],[w86,w193,w290,w321],[w50,w168,w247,w290],[w159,w193,w247,w306],[w38,w90,w193,w290],[w38,w193,w247,w288],[w38,w131,w247,w290],[w38,w193,w247,w289],[w166,w247,w290,w306],[w50,w193,w220,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_6 : LevelN true n55_T 3 n55_d3_6 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 128 9 [0x5578910037c789]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3_7 : List (List Nat) := [[w50,w87,w193,w290],[w193,w247,w290,w340],[w77,w247,w290,w321],[w38,w162,w247,w290],[w160,w247,w290,w321],[w41,w193,w247,w290],[w38,w247,w265,w290],[w38,w143,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_7 : LevelN true n55_T 3 n55_d3_7 :=
  levelStep_fast (nl := 25) (nx := n55_x2) (hintWords 256 8 [0x187b169fc5150979]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_d3 : List (List Nat) := (((n55_d3_0 ++ n55_d3_1) ++ (n55_d3_2 ++ n55_d3_3)) ++ ((n55_d3_4 ++ n55_d3_5) ++ (n55_d3_6 ++ n55_d3_7)))
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := (LevelN_append (LevelN_append (LevelN_append n55_l3_0 n55_l3_1) (LevelN_append n55_l3_2 n55_l3_3)) (LevelN_append (LevelN_append n55_l3_4 n55_l3_5) (LevelN_append n55_l3_6 n55_l3_7)))
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 92 = n55_d3.length := by decide +kernel
def n55_d4_0 : List (List Nat) := [[w151,w193,w247,w290,w321],[w193,w247,w284,w290,w321],[w48,w193,w247,w290,w321],[w159,w193,w247,w290,w321],[w193,w247,w290,w305,w321],[w38,w193,w247,w290,w321],[w48,w193,w247,w287,w321],[w150,w193,w247,w290,w321],[w193,w247,w290,w297,w321],[w36,w193,w247,w290,w321],[w68,w193,w247,w290,w321],[w151,w193,w284,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 92) (nx := n55_x3) (hintWords 1024 6 [0x45d7217dce00401,0x5dcbe8b40446574,0x231a340801e8a,0x5f2330291918571,0x3200f03a352f806,0x60410]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_1 : List (List Nat) := [[w151,w284,w290,w321],[w151,w159,w247,w290,w321],[w38,w193,w247,w287,w290],[w48,w193,w247,w290,w357],[w193,w247,w290,w349,w357],[w38,w247,w284,w290,w321],[w180,w193,w247,w290,w321],[w193,w247,w290,w311,w321],[w47,w193,w247,w290,w321],[w32,w193,w247,w290,w321],[w37,w193,w247,w290,w321],[w48,w193,w251,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_1 : LevelN true n55_T 4 n55_d4_1 :=
  levelStep_fast (nl := 92) (nx := n55_x3) (hintWords 1024 6 [0x3e341ad7c60d82,0x338068f47061414,0x61dc055896223f,0xa81e700171068d2,0xa8c1b9180f0118d,0x74d84010607b590,0x547b07c2392977,0x20d96011396505f,0x6917]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_2 : List (List Nat) := [[w193,w202,w247,w290,w321],[w193,w247,w290,w330],[w33,w193,w247,w290,w321],[w48,w178,w247,w290,w321],[w161,w193,w247,w290,w321],[w161,w247,w290,w321],[w48,w193,w247,w305,w321],[w38,w78,w247,w290,w321],[w48,w168,w193,w247,w290],[w38,w48,w193,w247,w290],[w48,w71,w193,w247,w290],[w38,w168,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_2 : LevelN true n55_T 4 n55_d4_2 :=
  levelStep_fast (nl := 92) (nx := n55_x3) (hintWords 1024 6 [0x7ddf6628070a484,0x7ec8a18ab19419c,0x8b68d2308373802,0xae43496c3196831,0xde9d5208d0d979,0x7abd0c83501438,0xa4070ecf221c84,0xd8864f8110e42c,0x80f43c000ee]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_3 : List (List Nat) := [[w159,w193,w247,w290,w339],[w193,w247,w271,w290,w321],[w193,w247,w290,w339],[w80,w223,w247,w290,w321],[w80,w193,w247,w290,w321],[w80,w247,w290,w321],[w159,w193,w247,w305,w321],[w159,w193,w247,w310,w321],[w38,w159,w247,w290,w321],[w38,w193,w247,w290,w349],[w38,w193,w247,w290,w354],[w166,w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_3 : LevelN true n55_T 4 n55_d4_3 :=
  levelStep_fast (nl := 92) (nx := n55_x3) (hintWords 1024 6 [0x6ac168b60854c3e,0x6cdb227608270be,0x8aec11103f8b097,0xb04470cc459b845,0x6e49c5715b0e817,0x13618276735644a,0x20000604610803,0x1445006cba13c4e,0x20407574]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4_4 : List (List Nat) := [[w166,w247,w290,w310,w321],[w166,w247,w290,w321],[w50,w193,w247,w290,w321],[w50,w193,w247,w290,w305],[w50,w193,w247,w290],[w193,w200,w247,w290,w321],[w162,w193,w247,w290,w321],[w193,w217,w247,w290,w321],[w155,w193,w247,w290,w321],[w38,w88,w193,w247,w290],[w38,w121,w193,w247,w290],[w38,w121,w247,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_4 : LevelN true n55_T 4 n55_d4_4 :=
  levelStep_fast (nl := 92) (nx := n55_x3) (hintWords 1024 6 [0x8104342c526fdd3,0x131ceb56756fe16,0xb45414e1aa2a78,0x73a1a125a70704c,0x5cd7715e2d5a9c5,0xa8c106ed6e166dc,0x9fcc8a0c5b402bd,0x15ddca8c5a1ee82]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4 : List (List Nat) := ((n55_d4_0 ++ n55_d4_1) ++ (n55_d4_2 ++ (n55_d4_3 ++ n55_d4_4)))
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := (LevelN_append (LevelN_append n55_l4_0 n55_l4_1) (LevelN_append n55_l4_2 (LevelN_append n55_l4_3 n55_l4_4)))
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 60 = n55_d4.length := by decide +kernel
def n55_d5_0 : List (List Nat) := [[w151,w193,w247,w290,w321],[w193,w247,w284,w290,w321],[w48,w193,w247,w290,w321],[w159,w193,w247,w290,w321],[w193,w247,w290,w305,w321],[w38,w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_0 : LevelN true n55_T 5 n55_d5_0 :=
  levelStep_fast (nl := 60) (nx := n55_x4) (hintWords 512 7 [0x1141007974c9e4f6,0x20c17720491086fa,0x5d8933a06cc9ec0c,0x31060bd9305fc85,0x5e09b3c9dcba76ff,0x22768c5803fde411,0x509f7a829402702,0x6e8d450c23c2d7d,0x42a12900ba38b258,0x3c41ef003345a093,0x2621e9610882961e,0x104be5e1103c0c99,0x371b7068b2762807,0x9b92247bcc69edd,0xaa980dc8e431e16,0x470562c8dd3cbf1a,0x1a6342a874f0b8fd,0x3894796e7d666359,0x48e44ce09aa550a7,0x74fa81e261a48324,0x8f0434190ce07d5,0x49c2d9e0d2b4123f,0xb03e11200b6c815,0xb877a21d0b44765,0x841c39]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5 : List (List Nat) := n55_d5_0
theorem n55_l5 : LevelN true n55_T 5 n55_d5 := n55_l5_0
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 6 = n55_d5.length := by decide +kernel
def n55_d6_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 6) (nx := n55_x5) (hintWords 64 10 [0x2898cb10381a040,0xbd159575740fa45,0x202658]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_d6 : List (List Nat) := n55_d6_0
theorem n55_l6 : LevelN true n55_T 6 n55_d6 := n55_l6_0
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)

def n56_T : Nat := 0x1f081f081f081f08
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
def n56_Z : List SliceD := []
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by simp [n56_Z]
def n56_C : List (Nat × List (Nat × Nat × Nat)) := []
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[3,8,9,10,11,12],[0,1,2,4,5,6,7,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,0x100,0x200,0x400,0x800,0x1000]
def n56_QM : List Nat := [1,2,4,16,32,64,0x80,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n57_T : Nat := 0x1f101f101f101f10
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n57_B n14_B n14_L (by decide +kernel)
def n57_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[4,8,9,10,11,12],[0,1,2,3,5,6,7,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [16,0x100,0x200,0x400,0x800,0x1000]
def n57_QM : List Nat := [1,2,4,8,32,64,0x80,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 4 :=
  lowSearch n57_B n57_l3 (by decide +kernel)

def n58_T : Nat := 0x1f1008081f100808
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,16,24),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xff00ff,7,[0,1,2,4],false) :=
  mkSlice (w := 0) n58_B n55_B n55_L (by decide +kernel)
def n58_Z : List SliceD := [(0xff00ff,7,[0,1,2,4],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[3,11,20,24,25,26,27,28],[1,2,4,7,8,9,10,12,15,16,17,18,19,21,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [8,0x800,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000]
def n58_QM : List Nat := [2,4,16,0x80,0x100,0x200,0x400,0x1000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x20000000,0x40000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 25 25 65535 8 16 65536 0x10001000100010001000100010001 0xffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d7_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7_0 : LevelN true n58_T 7 n58_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x41cc520c41,0x83dcd62d49,0xb540000000a4e51,0x317]) n58_cfg (LevelN_nil true n58_T 6) rfl rfl (by decide +kernel)
def n58_d7 : List (List Nat) := n58_d7_0
theorem n58_l7 : LevelN true n58_T 7 n58_d7 := n58_l7_0
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)

def n62_T : Nat := 0x1f105f501f105f50
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n62_B n18_B n18_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[4,6,8,9,10,11,12,14,20,24,25,26,27,28],[0,1,2,3,5,7,13,15,16,17,18,19,21,22,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [16,64,0x100,0x200,0x400,0x800,0x1000,0x4000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000]
def n62_QM : List Nat := [1,2,4,8,32,0x80,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x20000000,0x40000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 1 1 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d4_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n62_cfg (LevelN_nil true n62_T 3) rfl rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 1 = n62_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 5 :=
  lowSearch n62_B n62_l4 (by decide +kernel)

def n66_T : Nat := 0xff00f808ff00f808
def n66_R : List Nat := [0,1,2,3,4]
def n66_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n66_B n34_B n34_L (by decide +kernel)
def n66_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n66_s0
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,3)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[3,11,12,13,14,15,24,25,26,27,28,29,30,31],[1,2,4,5,6,7,8,9,10,16,17,18,19,20,21,22])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [8,0x800,0x1000,0x2000,0x4000,0x8000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n66_QM : List Nat := [2,4,16,32,64,0x80,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 2 2 65535 14 16 65536 0x10001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 :=
  lowSearch n66_B n66_l4 (by decide +kernel)

def n67_T : Nat := 0x1150115011501150
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
def n67_Z : List SliceD := []
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by simp [n67_Z]
def n67_C : List (Nat × List (Nat × Nat × Nat)) := []
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[4,6,8,12],[0,1,2,3,5,7,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [16,64,0x100,0x1000]
def n67_QM : List Nat := [1,2,4,8,32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l3_0 : LevelN true n67_T 3 n67_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n67_cfg (LevelN_nil true n67_T 2) rfl rfl (by decide +kernel)
def n67_d3 : List (List Nat) := n67_d3_0
theorem n67_l3 : LevelN true n67_T 3 n67_d3 := n67_l3_0
def n67_x3 := toC16 n67_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len3 : 1 = n67_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 4 :=
  lowSearch n67_B n67_l3 (by decide +kernel)

def n69_T : Nat := 0x1100500811005008
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0xf0f0f0f,7,[0,1,3,4],false) :=
  mkSlice (w := 0) n69_B n55_B n55_L (by decide +kernel)
def n69_Z : List SliceD := [(0xf0f0f0f,7,[0,1,3,4],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n69_s0
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[3,12,14,24,28],[1,2,4,6,7,8,10,11,13,15,16,19,20,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [8,0x1000,0x4000,0x1000000,0x10000000]
def n69_QM : List Nat := [2,4,16,64,0x80,0x100,0x400,0x800,0x2000,0x8000,0x10000,0x80000,0x100000,0x2000000,0x4000000,0x40000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 25 25 65535 5 16 65536 0x10001000100010001 0xffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d7_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x41cc50000020c41,0x83dcd0000062d49,0xa4e51,0x317b5400]) n69_cfg (LevelN_nil true n69_T 6) rfl rfl (by decide +kernel)
def n69_d7 : List (List Nat) := n69_d7_0
theorem n69_l7 : LevelN true n69_T 7 n69_d7 := n69_l7_0
def n69_x7 := toC16 n69_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len7 : 1 = n69_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 8 :=
  lowSearch n69_B n69_l7 (by decide +kernel)

def n70_T : Nat := 0x50f850f850f850f8
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[3,4,5,6,7,12,14],[0,1,2,8,9,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [8,16,32,64,0x80,0x1000,0x4000]
def n70_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w193,w247,w290,w321]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 4 :=
  lowSearch n70_B n70_l3 (by decide +kernel)

def n71_T : Nat := 0x11ff50f811ff50f8
def n71_R : List Nat := [0,1,2,3,4]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n71_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n71_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s2 : SliceProp true n71_R n71_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n71_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s3 : SliceProp true n71_R n71_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n71_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s4 : SliceProp true n71_R n71_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n71_B n70_B n70_L (by decide +kernel)
def n71_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n71_s0
  · exact n71_s1
  · exact n71_s2
  · exact n71_s3
  · exact n71_s4
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[]],[3,4,5,6,7,12,14,16,17,18,19,21,22,23,24,28],[0,1,2,8,9,10,11,13,15,25,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,16,32,64,0x80,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x10000000]
def n71_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x800,0x2000,0x8000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 5 5 32767 16 15 32768 0x200040008001000200040008001000200040008001000200040008001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d3_0 : List (List Nat) := [[w193,w234,w321,w376],[w193,w247,w313,w376],[w193,w233,w321,w376]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n71_cfg (LevelN_nil true n71_T 2) rfl rfl (by decide +kernel)
def n71_d3 : List (List Nat) := n71_d3_0
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := n71_l3_0
def n71_x3 := toC16 n71_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len3 : 3 = n71_d3.length := by decide +kernel
def n71_d4_0 : List (List Nat) := [[w193,w234,w290,w321,w362],[w193,w247,w321,w370,w376],[w193,w247,w290,w313,w362],[w27,w193,w247,w321,w376],[w28,w193,w247,w321,w376],[w193,w233,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 3) (nx := n71_x3) (hintWords 8 21 [0x3fdad]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 6 = n71_d4.length := by decide +kernel
def n71_d5_0 : List (List Nat) := [[w106,w193,w247,w290,w321,w362],[w121,w193,w247,w290,w321,w362],[w193,w247,w290,w321,w362,w370],[w193,w223,w247,w290,w321,w362],[w27,w193,w247,w290,w321,w362],[w193,w247,w321,w362,w376],[w28,w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 6) (nx := n71_x4) (hintWords 16 16 [0xa200948446837625,9]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5 : List (List Nat) := n71_d5_0
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := n71_l5_0
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 7 = n71_d5.length := by decide +kernel
def n71_d6_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_0 : LevelN true n71_T 6 n71_d6_0 :=
  levelStep_fast (nl := 7) (nx := n71_x5) (hintWords 16 16 [0x4171613100005121,0x292423280000,0x3b34000a00]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6 : List (List Nat) := n71_d6_0
theorem n71_l6 : LevelN true n71_T 6 n71_d6 := n71_l6_0
def n71_x6 := toC16 n71_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len6 : 1 = n71_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 7 :=
  lowSearch n71_B n71_l6 (by decide +kernel)

def n72_T : Nat := 0x50f8500850f85008
def n72_R : List Nat := [0,1,2,3,4]
def n72_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n72_B n50_B n50_L (by decide +kernel)
def n72_Z : List SliceD := [(0xcccccccc,6,[0,2,3,4],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[3,12,14,19,20,21,22,23,28,30],[1,2,4,5,6,7,8,10,11,13,15,16,17,18,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [8,0x1000,0x4000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x40000000]
def n72_QM : List Nat := [2,4,16,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x20000000,0x80000000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 25 25 65535 10 16 65536 0x1000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d6_0 : List (List Nat) := [[w193,w247,w290,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l6_0 : LevelN true n72_T 6 n72_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x525073140000000,0x20f7358b,0x944000000000000,0xc0c77b085508693,0x84]) n72_cfg (LevelN_nil true n72_T 5) rfl rfl (by decide +kernel)
def n72_d6 : List (List Nat) := n72_d6_0
theorem n72_l6 : LevelN true n72_T 6 n72_d6 := n72_l6_0
def n72_x6 := toC16 n72_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len6 : 1 = n72_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 7 :=
  lowSearch n72_B n72_l6 (by decide +kernel)

def n73_T : Nat := 0x11ff110050f85008
def n73_R : List Nat := [0,1,2,3,4,5]
def n73_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11),(4,4,20),(5,3,35)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555555555555555,6,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n73_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n73_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0x3333333333333333,5,[0,2,3,4,5],false) :=
  mkSlice (w := 0) n73_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xcccccccccccccccc,8,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n73_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s4 : SliceProp true n73_R n73_T (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false) :=
  mkSlice (w := 0) n73_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s5 : SliceProp true n73_R n73_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],false) :=
  mkSlice (w := 4) n73_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s6 : SliceProp true n73_R n73_T (0xff00ff00ff00ff,5,[0,1,2,4,5],false) :=
  mkSlice (w := 0) n73_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s7 : SliceProp true n73_R n73_T (0xff000000ff00,4,[0,1,2,5],false) :=
  mkSlice (w := 8) n73_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s8 : SliceProp true n73_R n73_T (0xffff0000ffff,8,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n73_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s9 : SliceProp true n73_R n73_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) :=
  mkSlice (w := 16) n73_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s10 : SliceProp true n73_R n73_T (0xffffffff,7,[0,1,2,3,4],false) :=
  mkSlice (w := 0) n73_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s11 : SliceProp true n73_R n73_T (0xf0f0f0f00000000,4,[0,1,3,4],false) :=
  mkSlice (w := 32) n73_B n57_B n57_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0x3333333333333333,5,[0,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5],false),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff000000ff00,4,[0,1,2,5],false),(0xffff0000ffff,8,[0,1,2,3,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xffffffff,7,[0,1,2,3,4],false),(0xf0f0f0f00000000,4,[0,1,3,4],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
  · exact n73_s4
  · exact n73_s5
  · exact n73_s6
  · exact n73_s7
  · exact n73_s8
  · exact n73_s9
  · exact n73_s10
  · exact n73_s11
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(3,[(1,0,4)]),(3,[(2,0,4)]),(3,[(1,1,4)]),(3,[(2,1,4)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(3,[(0,0,4)]),(3,[(3,0,4)]),(3,[(0,2,4)]),(3,[(1,2,4)]),(3,[(2,2,4)]),(3,[(3,2,4)]),(4,[(0,0,1)]),(0,[]),(4,[(0,0,1),(1,2,5)]),(7,[]),(8,[(0,0,1),(1,3,5)]),(10,[(0,0,1),(1,3,5)]),(5,[(1,0,4)]),(10,[(1,1,3),(0,0,5)]),(3,[(1,0,4),(2,0,2)]),(6,[(0,0,1)]),(7,[(1,0,3)]),(3,[(1,0,4),(1,2,5)]),(3,[(0,2,4),(1,0,5)]),(10,[(2,0,1),(3,3,5)]),(3,[(1,0,2),(2,0,4)]),(10,[(0,0,1),(3,3,5)]),(0,[(0,2,4)]),(3,[(1,0,2),(1,2,4)]),(3,[(2,2,4),(1,0,2)]),(5,[(2,2,4)]),(11,[]),(8,[(0,0,1)]),(10,[(0,0,1)]),(4,[(0,0,1),(1,4,5)]),(3,[(1,0,4),(0,0,2)]),(8,[(0,0,1),(1,4,5)]),(11,[(3,0,2)]),(10,[(0,0,1),(3,0,3)]),(3,[(1,0,4),(2,2,5)]),(10,[(3,0,3),(0,0,1)]),(5,[(3,0,2)]),(3,[(3,0,2),(2,0,4)]),(1,[]),(5,[(3,0,2),(3,4,5)]),(3,[(1,0,2),(0,0,2)]),(7,[(2,0,1)]),(3,[(3,0,2),(1,0,2)]),(3,[(3,0,2),(2,0,2)]),(4,[(0,0,1),(3,0,2)]),(8,[(0,0,1),(3,0,3)]),(3,[(3,0,2),(1,2,4)]),(11,[(0,0,1)]),(0,[(1,2,4)]),(7,[(2,0,3)]),(3,[(1,2,4),(1,0,5)]),(3,[(1,2,4),(3,0,5)]),(3,[(2,0,4),(2,2,5)]),(3,[(0,0,2),(3,4,5)]),(3,[(3,0,2),(3,4,5)]),(3,[(2,2,4),(1,0,5)]),(3,[(1,0,4),(0,2,5)]),(3,[(3,0,2),(1,4,5)]),(0,[(2,2,4)]),(4,[(3,0,2),(0,0,1)]),(8,[(3,0,3),(0,0,1)]),(10,[(0,0,1),(0,0,3)]),(3,[(1,2,4),(1,0,2)]),(1,[(1,2,4)]),(0,[(3,2,4)]),(3,[(3,0,2),(2,2,4)]),(5,[(2,2,4),(3,0,2)]),(4,[(1,0,4),(0,0,1)]),(8,[(1,0,4),(0,0,1)]),(10,[(2,0,1)]),(4,[(0,0,1),(1,0,4)]),(8,[(0,0,1),(1,0,4)]),(3,[(1,2,4),(3,0,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(3,[(1,0,4),(3,2,4)]),(3,[(0,0,2),(1,4,5)]),(5,[(1,0,4),(0,2,5)]),(4,[(2,0,2),(0,1,5)]),(3,[(3,0,2),(0,4,5)]),(10,[(0,0,3),(0,0,1)]),(6,[(0,0,1),(1,2,4)]),(4,[(1,2,4),(0,0,1)]),(4,[(0,0,1),(1,2,4)]),(8,[(0,0,1),(1,3,4)]),(3,[(1,2,4),(3,0,2)]),(3,[(1,2,4),(0,0,5)]),(3,[(2,2,4),(2,0,5)]),(3,[(2,2,4),(1,3,5)]),(3,[(2,2,4),(2,3,5)]),(5,[]),(3,[(1,0,2),(3,4,5)]),(4,[(0,0,1),(2,2,4)]),(0,[(2,2,4),(1,3,5)]),(8,[(0,0,1),(2,3,4)]),(9,[(0,0,1)]),(4,[(2,2,4),(0,0,1)]),(8,[(2,3,4),(0,0,1)]),(4,[]),(4,[(0,0,2),(2,1,5)]),(2,[]),(8,[(0,0,3),(2,1,5)]),(10,[(0,0,3),(2,1,5)]),(3,[(0,0,2),(1,0,4)]),(3,[(0,0,2),(2,0,4)]),(2,[(1,1,4)]),(0,[(1,1,4)]),(6,[(1,2,4)]),(3,[(0,0,2),(2,1,4)]),(3,[(1,2,3),(0,0,2)]),(3,[(0,0,2),(1,2,3)]),(6,[]),(3,[(0,0,2),(3,2,3)]),(4,[(0,0,2)]),(3,[(0,0,2),(1,1,5)]),(8,[(0,0,3),(1,2,5)]),(10,[(0,0,3),(1,2,5)]),(4,[(0,0,2),(2,0,4)]),(4,[(2,1,2),(0,0,2)]),(7,[(1,0,2)]),(0,[(2,0,2)]),(4,[(0,0,2),(3,4,5)]),(4,[(0,0,2),(1,1,2)]),(5,[(0,1,4)]),(4,[(0,0,2),(1,4,5)]),(4,[(2,0,4),(0,2,5)]),(4,[(0,0,2),(1,2,3)]),(4,[(1,2,3),(0,0,2)]),(4,[(0,0,2),(3,2,3)]),(8,[(0,0,3)]),(8,[]),(9,[]),(10,[(0,0,3)]),(10,[]),(4,[(1,0,2),(0,1,5)]),(11,[(1,0,2)]),(4,[(1,0,2)]),(11,[(1,2,3)]),(3,[(1,2,4),(2,0,5)]),(3,[(1,1,4),(1,0,4)]),(3,[(1,1,4),(3,0,4)]),(10,[(1,3,4),(0,0,3)]),(4,[(1,0,4),(0,2,5)]),(4,[(3,0,2),(3,4,5)]),(8,[(1,2,4)]),(3,[(1,2,3),(1,0,4)]),(4,[(1,2,3)]),(8,[(1,0,4),(0,3,5)]),(3,[(1,2,3),(1,2,4)]),(8,[(0,0,3),(1,4,5)]),(8,[(1,3,4),(0,0,5)]),(8,[(1,3,4),(2,0,5)]),(9,[(0,0,3),(1,4,5)]),(8,[(3,0,3),(3,4,5)]),(8,[(0,0,3),(3,4,5)]),(5,[(0,0,2),(1,4,5)]),(4,[(1,0,2),(0,0,2)]),(3,[(1,0,2),(3,0,2)]),(8,[(1,0,3)]),(8,[(1,0,3),(0,0,3)]),(3,[(0,0,2),(1,0,2)]),(4,[(0,0,2),(1,0,2)]),(0,[(0,0,2)]),(8,[(1,0,3),(0,1,5)]),(5,[(0,0,2)]),(3,[(0,0,2),(2,0,2)]),(11,[(0,0,2)]),(0,[(1,2,3),(0,0,2)]),(0,[(0,0,2),(1,2,3)]),(4,[(2,1,4),(1,0,2)]),(8,[(0,0,3),(1,0,3)]),(8,[(1,0,3),(3,0,3)]),(4,[(1,0,2),(3,4,5)]),(4,[(1,0,4)]),(4,[(1,0,4),(0,0,2)]),(3,[(1,0,4),(3,0,2)]),(8,[(1,0,4)]),(8,[(1,0,4),(0,0,3)]),(9,[(1,0,4)]),(10,[(2,0,3)]),(4,[(0,0,2),(1,0,4)]),(4,[(2,1,2),(1,0,4)]),(9,[(2,1,3),(1,0,4)]),(8,[(2,1,3),(1,0,4)]),(10,[(2,1,3)]),(4,[(1,0,4),(0,1,5)]),(9,[(1,0,4),(0,1,5)]),(8,[(1,0,4),(0,1,5)]),(3,[(1,0,4),(1,1,4)]),(0,[(0,0,4)]),(11,[(1,1,2)]),(11,[(3,1,2)]),(0,[(1,1,4),(0,0,4)]),(0,[(0,0,4),(1,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,0,4),(1,2,3)]),(11,[(2,2,3)]),(3,[(3,2,3),(1,0,4)]),(11,[(3,2,3)]),(4,[(1,0,4),(3,0,2)]),(8,[(1,0,4),(1,2,4)]),(4,[(1,2,3),(1,0,4)]),(8,[(1,0,4),(3,0,3)]),(10,[(1,3,4)]),(8,[(0,0,3),(1,0,4)]),(10,[(1,3,4),(2,0,3)]),(8,[(0,0,3),(2,0,4)]),(3,[(1,0,4),(1,2,4)]),(10,[(3,0,3)]),(9,[(1,0,4),(1,3,4)]),(4,[(0,0,2),(2,1,2)]),(4,[(2,1,2),(1,4,5)]),(9,[(2,1,3),(1,4,5)]),(8,[(2,1,3),(1,4,5)]),(3,[(3,0,4),(2,2,5)]),(4,[(2,1,2)]),(8,[(2,1,3)]),(8,[(2,1,3),(0,0,3)]),(9,[(2,1,3)]),(0,[(2,0,4)]),(3,[(0,0,2),(2,4,5)]),(3,[(3,2,4),(2,0,5)]),(3,[(0,0,4),(3,2,5)]),(10,[(0,0,3),(1,1,5)]),(4,[(0,0,2),(2,1,4)]),(4,[(2,1,4)]),(4,[(2,1,4),(0,0,2)]),(8,[(2,1,4)]),(8,[(2,1,4),(0,0,3)]),(9,[(2,1,4)]),(3,[(1,1,4),(2,0,2)]),(3,[(1,1,4),(0,0,2)]),(3,[(1,1,4),(3,0,2)]),(8,[(1,2,4),(0,0,3)]),(9,[(1,2,4)]),(4,[(3,2,4),(2,0,5)]),(4,[(0,0,2),(2,4,5)]),(10,[(0,0,3),(2,2,5)]),(3,[(0,0,2),(1,1,4)]),(3,[(1,2,3),(1,1,4)]),(8,[(1,2,4),(3,0,3)]),(10,[(0,0,3),(1,3,4)]),(8,[(0,0,3),(1,2,4)]),(3,[(1,1,4),(3,3,5)]),(10,[(2,2,4)]),(3,[(1,2,3),(2,0,2)]),(3,[(1,2,3),(3,0,2)]),(8,[(3,0,3)]),(4,[(1,2,3),(1,2,4)]),(8,[(1,3,4),(3,0,3)]),(9,[(0,0,3)]),(4,[(1,2,4)]),(9,[(1,3,4)]),(8,[(1,3,4)]),(3,[(0,0,2),(1,2,4)]),(4,[(3,0,2),(1,0,2)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(8,[(1,0,3),(1,2,4)]),(8,[(3,0,3),(1,0,3)]),(8,[(1,0,3),(3,4,5)]),(10,[(1,0,3)]),(3,[(1,0,2),(1,0,4)]),(4,[(1,0,2),(1,0,4)]),(3,[(1,0,4),(1,0,2)]),(10,[(1,0,3),(0,1,5)]),(4,[(1,0,4),(1,0,2)]),(8,[(1,0,4),(2,0,3)]),(8,[(0,3,4),(1,0,5)]),(8,[(1,0,3),(1,0,4)]),(8,[(1,0,4),(1,0,3)]),(3,[(2,0,4),(1,0,2)]),(4,[(2,0,4),(1,0,2)]),(5,[(2,0,4)]),(3,[(2,0,4),(2,0,2)]),(4,[(2,0,4)]),(3,[(2,0,4),(1,2,3)]),(8,[(2,0,4),(2,0,3)]),(8,[(2,0,4),(1,0,3)]),(8,[(2,0,4)]),(3,[(1,0,2),(0,4,5)]),(1,[(1,1,4)]),(3,[(1,0,2),(2,1,4)]),(9,[(1,0,3),(0,1,5)]),(3,[(1,0,2),(3,2,3)]),(4,[(1,0,2),(2,1,4)]),(3,[(3,2,4),(1,0,5)]),(10,[(1,0,3),(3,1,5)]),(3,[(0,0,4),(1,2,5)]),(8,[(2,1,4),(1,0,3)]),(4,[(2,2,4),(1,0,5)]),(3,[(1,1,4),(1,0,2)]),(3,[(1,0,2),(1,1,4)]),(3,[(1,1,4),(2,2,4)]),(3,[(2,2,4),(1,1,4)]),(4,[(2,2,4),(3,0,2)]),(10,[(2,2,3),(1,0,5)]),(8,[(1,2,4),(1,0,3)]),(4,[(1,0,2),(2,2,4)]),(4,[(1,0,2),(0,4,5)]),(3,[(1,1,4),(0,2,4)]),(4,[(3,2,4),(1,0,5)]),(4,[(1,0,2),(1,2,3)]),(9,[(1,0,3)]),(3,[(1,2,3),(1,0,2)]),(4,[(1,2,3),(1,0,2)]),(3,[(2,2,4),(1,2,3)]),(3,[(1,2,3),(1,0,5)]),(3,[(1,2,3),(2,0,5)]),(3,[(1,2,3),(2,0,4)]),(3,[(1,2,3),(2,2,4)]),(4,[(1,0,2),(1,2,4)]),(8,[(1,0,3),(1,3,4)]),(4,[(1,2,4),(1,0,2)]),(8,[(1,3,4),(1,0,3)]),(3,[(1,0,2),(2,2,4)]),(3,[(3,2,3),(2,2,4)]),(8,[(2,3,4),(1,0,3)]),(8,[(1,0,3),(2,3,4)]),(4,[(2,2,4),(1,0,2)]),(3,[(2,2,4),(3,0,2)]),(4,[(1,0,2),(1,4,5)]),(8,[(1,3,4),(1,0,5)]),(3,[(1,0,4),(3,2,5)]),(3,[(2,0,4),(1,2,5)]),(4,[(2,0,2)]),(8,[(2,0,3)]),(3,[(2,0,2),(1,4,5)]),(4,[(2,0,2),(1,4,5)]),(8,[(2,0,3),(1,4,5)]),(7,[(0,1,3)]),(7,[(0,1,3),(1,2,3)]),(8,[(1,0,4),(3,3,5)]),(9,[(2,0,3),(1,4,5)]),(8,[(2,3,4),(2,0,5)]),(8,[(0,3,4)]),(8,[(2,3,4)]),(4,[(3,0,2),(2,0,2)]),(3,[(2,0,2),(3,0,2)]),(3,[(2,0,2),(0,0,2)]),(8,[(2,0,3),(3,0,3)]),(4,[(2,0,2),(3,0,2)]),(8,[(2,0,3),(1,2,4)]),(4,[(1,0,4),(2,0,2)]),(3,[(2,0,2),(1,0,4)]),(4,[(2,0,2),(1,0,4)]),(8,[(2,0,3),(1,0,4)]),(4,[(2,0,2),(1,2,3)]),(9,[(2,0,3),(1,0,4)]),(8,[(2,0,3),(2,0,4)]),(3,[(2,0,2),(2,0,4)]),(4,[(2,0,2),(2,1,4)]),(4,[(2,1,4),(2,0,2)]),(8,[(2,1,4),(2,0,3)]),(8,[(1,2,4),(2,0,3)]),(4,[(2,0,2),(2,4,5)]),(3,[(2,0,2),(1,1,4)]),(10,[(2,0,3),(1,3,4)]),(4,[(1,0,4),(3,2,5)]),(3,[(2,0,2),(2,1,4)]),(4,[(1,2,3),(2,0,2)]),(9,[(2,0,3)]),(3,[(2,0,2),(1,2,3)]),(3,[(2,0,2),(3,2,3)]),(3,[(2,2,4),(2,0,2)]),(4,[(3,0,2),(2,1,5)]),(8,[(3,0,3),(2,1,5)]),(10,[(3,0,3),(2,1,5)]),(3,[(3,0,2),(2,4,5)]),(3,[(3,0,2),(1,0,4)]),(4,[(3,0,2)]),(3,[(3,0,2),(1,3,5)]),(4,[(3,0,2),(1,3,5)]),(3,[(3,0,2),(2,3,5)]),(10,[(3,0,3),(1,4,5)]),(8,[(3,0,3),(2,0,4)]),(8,[(3,0,3),(1,3,4)]),(9,[(0,0,3),(3,4,5)]),(9,[(2,0,4),(0,0,3)]),(4,[(3,0,2),(2,3,5)]),(3,[(3,0,2),(1,2,3)]),(3,[(3,0,2),(3,2,3)]),(8,[(3,0,3),(1,4,5)]),(4,[(3,0,2),(1,4,5)]),(11,[(2,1,2)]),(4,[(3,0,2),(1,0,4)]),(8,[(3,3,4),(1,0,5)]),(8,[(3,0,3),(1,0,4)]),(8,[(1,0,4),(1,3,4)]),(4,[(3,0,2),(2,0,4)]),(3,[(2,0,4),(3,0,2)]),(4,[(2,0,4),(3,0,2)]),(3,[(2,0,4),(0,0,2)]),(8,[(2,0,4),(3,0,3)]),(9,[(2,0,4)]),(8,[(2,0,4),(0,0,3)]),(4,[(3,0,2),(2,1,2)]),(3,[(0,0,4),(2,2,5)]),(4,[(2,1,2),(3,0,2)]),(8,[(2,1,3),(3,0,3)]),(10,[(3,0,3),(1,1,5)]),(4,[(3,0,2),(2,1,4)]),(4,[(2,1,4),(3,0,2)]),(8,[(2,1,4),(3,0,3)]),(4,[(3,0,2),(0,4,5)]),(3,[(3,0,2),(1,1,4)]),(8,[(1,2,4),(1,0,5)]),(8,[(1,2,4),(2,0,5)]),(8,[(3,0,3),(1,2,4)]),(3,[(3,0,2),(2,1,4)]),(4,[(1,2,3),(3,0,2)]),(4,[(3,0,2),(1,2,3)]),(4,[(1,2,4),(3,0,2)]),(4,[(3,0,2),(1,2,4)]),(8,[(3,0,3),(2,3,4)]),(8,[(2,3,4),(3,0,3)]),(9,[(2,3,4)]),(3,[(1,0,4),(2,0,4)]),(4,[(1,0,4),(2,0,4)]),(3,[(3,2,4),(1,0,4)]),(8,[(1,0,4),(2,0,4)]),(3,[(2,0,4),(1,0,4)]),(4,[(2,0,4),(1,0,4)]),(8,[(2,0,4),(1,0,4)]),(9,[(2,0,4),(1,0,4)]),(4,[(1,0,4),(2,1,2)]),(10,[(2,1,3),(2,0,5)]),(0,[(0,0,4),(1,2,5)]),(10,[(0,0,1),(0,0,4)]),(10,[(0,0,1),(3,0,4)]),(10,[(3,0,4),(0,0,1)]),(10,[(0,0,1),(3,0,2)]),(10,[(3,0,2),(0,0,1)]),(10,[(0,0,1),(0,0,2)]),(10,[(0,0,1),(3,3,4)]),(10,[(1,3,4),(0,0,1)]),(10,[(0,0,1),(1,3,4)]),(10,[(3,3,4),(0,0,1)]),(10,[(0,2,4),(0,0,1)]),(10,[(0,0,1),(2,2,4)]),(10,[(0,0,1),(0,2,4)]),(10,[(2,2,4),(0,0,1)]),(3,[(1,0,4),(1,2,3)]),(3,[(1,0,4),(3,2,3)]),(10,[(2,0,2)]),(4,[(1,0,4),(3,0,4)]),(4,[(3,0,4),(1,0,4)]),(4,[(1,0,4),(0,0,4)]),(9,[(1,0,4),(1,2,4)]),(4,[(1,2,3),(3,0,4)]),(4,[(1,0,4),(3,2,3)]),(9,[(1,2,4),(1,0,4)]),(4,[(1,2,3),(0,4,5)]),(4,[(1,0,4),(3,2,4)]),(4,[(0,2,4),(1,0,5)]),(4,[(0,2,4)]),(4,[(3,2,4)]),(8,[(1,2,4),(1,0,4)]),(4,[(1,0,4),(3,3,4)]),(4,[(1,0,4),(0,3,4)]),(4,[(3,3,4),(3,0,4)]),(4,[(3,3,4)]),(3,[(1,2,3),(3,0,4)]),(8,[(1,3,4),(3,0,4)]),(9,[(1,3,4),(1,0,4)]),(0,[(3,0,4),(1,2,3)]),(9,[(1,0,4),(3,3,5)]),(4,[(1,0,4),(1,2,4)]),(3,[(1,2,4),(1,0,4)]),(3,[(3,0,4),(3,2,5)]),(8,[(1,0,4),(2,1,3)]),(4,[(1,0,4),(1,2,3)]),(8,[(1,0,4),(2,3,5)]),(4,[(1,2,4),(1,0,4)]),(8,[(1,3,4),(1,0,4)]),(3,[(1,0,4),(0,2,4)]),(4,[(2,0,4),(1,2,5)]),(8,[(2,0,4),(1,3,5)]),(11,[(0,1,2)]),(4,[(2,0,4),(2,2,5)]),(3,[(0,0,2),(0,4,5)]),(3,[(0,2,4),(2,0,5)]),(8,[(2,0,4),(2,3,5)]),(4,[(2,1,2),(2,0,4)]),(8,[(2,1,3),(2,0,4)]),(4,[(2,0,4),(2,1,2)]),(8,[(2,0,4),(2,1,3)]),(3,[(1,2,3),(0,0,4)]),(4,[(1,2,3),(2,0,4)]),(4,[(2,0,4),(1,2,3)]),(3,[(2,0,4),(3,2,3)]),(3,[(2,0,4),(3,2,5)]),(8,[(2,0,4),(3,3,5)]),(3,[(2,0,4),(0,2,4)]),(3,[(2,0,4),(3,2,4)]),(3,[(2,0,4),(0,2,5)]),(9,[(2,0,4),(0,3,5)]),(8,[(2,0,4),(0,3,5)]),(4,[(2,1,2),(1,0,5)]),(8,[(2,1,3),(1,0,5)]),(4,[(2,1,2),(2,0,5)]),(8,[(2,1,3),(2,0,5)]),(4,[(2,1,4),(3,2,5)]),(8,[(2,1,4),(3,3,5)]),(10,[(1,1,3)]),(4,[(2,1,2),(2,2,4)]),(8,[(2,1,3),(2,3,4)]),(4,[(2,2,4),(2,1,2)]),(8,[(2,3,4),(2,1,3)]),(4,[(2,1,4),(1,0,5)]),(10,[(1,0,1)]),(8,[(2,1,4),(1,0,5)]),(4,[(2,1,4),(2,0,5)]),(8,[(2,1,4),(2,0,5)]),(4,[(2,1,4),(1,2,5)]),(8,[(2,1,4),(1,3,5)]),(8,[(2,1,4),(0,0,5)]),(3,[(3,3,4),(1,0,4)]),(10,[(1,1,3),(3,0,5)]),(4,[(2,1,4),(2,2,5)]),(10,[(3,1,3)]),(8,[(2,1,4),(2,3,5)]),(3,[(1,1,4),(2,0,5)]),(3,[(1,1,4),(0,0,5)]),(10,[(0,0,2),(2,1,5)]),(4,[(0,0,4),(2,1,5)]),(4,[(2,2,4)]),(4,[(2,2,4),(2,0,5)]),(8,[(1,2,4),(0,0,5)]),(3,[(1,1,4),(0,0,4)]),(4,[(0,0,4)]),(10,[(0,0,2)]),(3,[(1,1,4),(3,0,5)]),(10,[(1,0,2)]),(3,[(1,1,4),(1,0,5)]),(10,[(1,0,2),(0,1,5)]),(10,[(1,0,2),(0,3,5)]),(10,[(1,0,2),(3,3,5)]),(8,[(1,2,4),(3,0,5)]),(4,[(3,0,4)]),(10,[(3,0,2)]),(3,[(1,1,4),(1,2,3)]),(3,[(1,1,4),(3,2,3)]),(10,[(2,1,3),(3,3,4)]),(4,[(1,2,3),(0,2,4)]),(10,[(3,3,4)]),(8,[(1,2,4),(0,3,4)]),(4,[(2,2,4),(3,2,3)]),(8,[(2,3,4),(1,2,4)]),(9,[(2,3,4),(1,2,4)]),(8,[(1,2,4),(2,3,5)]),(4,[(0,3,4),(1,2,5)]),(4,[(1,2,3),(2,4,5)]),(4,[(1,2,3),(2,2,4)]),(8,[(1,2,4),(0,3,5)]),(4,[(3,2,3),(0,4,5)]),(10,[(1,3,4),(0,2,5)]),(3,[(1,2,3),(2,1,4)]),(4,[(3,0,4),(2,2,5)]),(10,[(2,1,3),(1,3,4)]),(4,[(2,2,4),(2,1,5)]),(10,[(3,3,4),(2,1,3)]),(10,[(2,1,3),(2,2,3)]),(10,[(1,2,3),(2,1,5)]),(10,[(2,1,3),(0,2,3)]),(10,[(2,1,3),(2,2,4)]),(10,[(2,1,3),(0,2,4)]),(8,[(1,2,4),(2,3,4)]),(9,[(1,2,4),(0,3,4)]),(4,[(2,2,4),(2,3,5)]),(4,[(2,2,4),(1,3,5)]),(4,[(2,2,4),(1,2,3)]),(4,[(2,2,4),(0,3,4)]),(4,[(2,2,4),(3,3,4)]),(4,[(0,2,4),(2,2,4)]),(4,[(2,2,4),(3,2,4)]),(10,[(1,2,3)]),(8,[(1,2,4),(3,3,5)]),(4,[(2,2,4),(0,2,4)]),(8,[(1,2,4),(1,3,5)]),(4,[(3,3,4),(2,2,4)]),(4,[(3,3,4),(0,2,4)]),(4,[(3,2,3),(2,4,5)]),(10,[(0,2,3)]),(3,[(1,1,4),(0,2,5)]),(3,[(1,1,4),(2,2,5)]),(4,[(0,2,4),(2,3,5)]),(4,[(0,2,4),(1,3,5)]),(3,[(1,1,4),(3,2,4)]),(3,[(1,1,4),(3,2,5)]),(3,[(1,1,4),(1,2,5)]),(3,[(1,1,2),(1,4,5)]),(10,[(3,2,3),(1,0,5)]),(4,[(2,0,2),(3,4,5)]),(10,[(3,2,3),(2,0,5)]),(10,[(3,2,3),(2,1,5)]),(10,[(3,2,3)]),(10,[(2,2,3),(2,0,5)]),(4,[(3,2,4),(2,1,5)]),(10,[(2,2,3),(2,1,5)]),(10,[(2,2,3)]),(10,[(2,2,4),(1,3,5)]),(4,[(3,3,4),(1,2,5)]),(3,[(1,1,4),(0,3,5)]),(8,[(3,0,4),(1,3,5)]),(3,[(1,2,4),(3,2,3)]),(8,[(1,3,4),(0,3,4)]),(3,[(1,2,3),(3,2,4)]),(3,[(1,2,3),(1,4,5)]),(3,[(1,2,3),(2,4,5)]),(3,[(1,2,4),(1,2,3)]),(4,[(1,2,4),(1,2,3)]),(8,[(3,0,4),(2,3,5)]),(3,[(2,2,4),(3,2,3)]),(8,[(2,3,4),(2,1,5)]),(3,[(1,2,3),(0,2,4)]),(9,[(2,3,4),(2,1,5)]),(3,[(3,0,4),(1,2,5)]),(4,[(1,2,4),(3,0,5)]),(8,[(1,3,4),(3,0,5)]),(7,[(3,0,3)]),(3,[(1,2,4),(2,2,4)]),(3,[(1,2,4),(0,2,4)]),(8,[(1,3,4),(2,3,4)]),(3,[(2,2,4),(1,2,4)]),(4,[(2,2,4),(1,2,4)]),(8,[(2,3,4),(1,3,4)]),(3,[(2,2,4),(3,2,4)]),(8,[(2,3,4),(1,0,5)]),(9,[(0,0,4),(2,3,5)]),(9,[(2,1,3),(3,4,5)]),(3,[(2,2,4),(0,0,5)]),(9,[(0,3,4)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[3,12,14,19,20,21,22,23,28,30,40,44,48,49,50,56],[1,2,4,6,7,8,11,16,17,18,24,29,31,32,35,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [8,0x1000,0x4000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x40000000,0x10000000000,0x100000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x100000000000000]
def n73_QM : List Nat := [2,4,16,64,0x80,0x100,0x800,0x10000,0x20000,0x40000,0x1000000,0x20000000,0x80000000,0x100000000,0x800000000,0x4000000000000000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 644 644 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w12,w229,w386,w395],[w147,w241,w321,w361],[w30,w147,w241,w321],[w144,w147,w241,w321],[w22,w147,w241,w321],[w147,w241,w321,w386],[w54,w147,w241,w321],[w275,w321,w386,w401],[w146,w241,w321,w401],[w208,w241,w321,w401],[w54,w275,w321,w401],[w275,w321,w361,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3_1 : List (List Nat) := [[w30,w275,w321,w401],[w54,w91,w193,w401],[w54,w121,w236,w401],[w203,w241,w321,w401],[w129,w241,w321,w401],[w286,w321,w362,w401],[w130,w241,w321,w401],[w121,w241,w327,w401],[w54,w128,w241,w401],[w142,w241,w321,w361],[w285,w321,w362,w401],[w198,w241,w321,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_1 : LevelN true n73_T 3 n73_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3_2 : List (List Nat) := [[w204,w241,w321,w401],[w54,w123,w241,w401],[w280,w321,w386,w401],[w190,w241,w321,w378],[w54,w280,w321,w401],[w276,w321,w362,w401],[w82,w241,w321,w401],[w54,w241,w261,w401],[w241,w268,w321,w361],[w278,w321,w361,w401],[w62,w193,w238,w378],[w15,w193,w225,w378]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_2 : LevelN true n73_T 3 n73_d3_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3_3 : List (List Nat) := [[w2,w281,w321,w378],[w62,w193,w238,w326],[w54,w131,w238,w401],[w54,w212,w238,w401],[w54,w193,w254,w401],[w212,w254,w362,w401],[w52,w212,w238,w401],[w52,w193,w254,w401],[w21,w212,w247,w401],[w15,w193,w227,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_3 : LevelN true n73_T 3 n73_d3_3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := ((n73_d3_0 ++ n73_d3_1) ++ (n73_d3_2 ++ n73_d3_3))
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := (LevelN_append (LevelN_append n73_l3_0 n73_l3_1) (LevelN_append n73_l3_2 n73_l3_3))
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 46 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w262,w290,w321,w362,w394],[w121,w290,w296,w362,w387],[w151,w290,w362,w377,w404],[w62,w151,w290,w316,w362],[w302,w321,w352,w362,w387],[w12,w229,w321,w362,w395],[w229,w290,w386,w387,w395],[w12,w247,w349,w386,w395],[w290,w307,w321,w362,w395],[w131,w247,w290,w386,w395],[w117,w247,w290,w386,w395],[w193,w247,w290,w294,w395]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa1284a1032]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_1 : List (List Nat) := [[w96,w193,w247,w290,w395],[w118,w290,w321,w362,w387],[w147,w229,w321,w362,w387],[w168,w229,w386,w387,w401],[w12,w168,w229,w386,w387],[w17,w147,w247,w321,w362],[w147,w241,w321,w362,w397],[w168,w241,w290,w368,w387],[w147,w241,w290,w321,w362],[w145,w241,w321,w362,w401],[w147,w241,w321,w362,w401],[w147,w241,w321,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_1 : LevelN true n73_T 4 n73_d4_1 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa2688a1e86a1684,0x28a]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_2 : List (List Nat) := [[w168,w241,w321,w386,w401],[w54,w168,w241,w321,w401],[w168,w241,w318,w362,w401],[w62,w168,w241,w362,w401],[w168,w241,w321,w361,w401],[w30,w168,w241,w321,w401],[w146,w241,w290,w321,w387],[w146,w241,w290,w386,w387],[w208,w241,w290,w321,w387],[w147,w247,w321,w361,w397],[w30,w147,w247,w321,w397],[w144,w147,w247,w321,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_2 : LevelN true n73_T 4 n73_d4_2 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa2a8ea3689a328b,0xa368ca1a90a168f,0x287a1a85]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_3 : List (List Nat) := [[w22,w147,w247,w321,w397],[w147,w241,w247,w321,w362],[w4,w147,w247,w321,w362],[w98,w147,w321,w362,w397],[w147,w247,w321,w386,w397],[w54,w147,w247,w321,w397],[w277,w321,w386,w397,w401],[w146,w247,w321,w397,w401],[w208,w247,w321,w397,w401],[w54,w277,w321,w397,w401],[w277,w321,w361,w397,w401],[w30,w277,w321,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_3 : LevelN true n73_T 4 n73_d4_3 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa2e8aa24cb32e88,0x290a3e8ea368c]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_4 : List (List Nat) := [[w146,w247,w290,w397,w404],[w148,w247,w290,w386,w387],[w168,w245,w290,w386,w387],[w147,w245,w321,w362,w387],[w63,w147,w247,w362,w387],[w14,w147,w247,w321,w362],[w11,w106,w147,w321,w362],[w15,w193,w229,w386,w401],[w54,w193,w238,w349,w401],[w15,w54,w90,w193,w401],[w193,w238,w349,w358,w401],[w15,w193,w247,w345,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_4 : LevelN true n73_T 4 n73_d4_4 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa4691]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_5 : List (List Nat) := [[w263,w290,w321,w362,w387],[w121,w236,w321,w362,w401],[w54,w121,w236,w290,w387],[w54,w121,w247,w388,w401],[w193,w236,w321,w386,w401],[w54,w193,w236,w321,w401],[w241,w290,w334,w386,w387],[w206,w241,w290,w321,w401],[w241,w264,w321,w362,w401],[w206,w241,w321,w362,w401],[w206,w241,w321,w401],[w210,w241,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_5 : LevelN true n73_T 4 n73_d4_5 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa4a92a48cea4956,0xa4e95a5293]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_6 : List (List Nat) := [[w121,w241,w321,w386,w401],[w54,w121,w241,w321,w401],[w121,w241,w321,w361,w401],[w30,w121,w241,w321,w401],[w206,w241,w247,w321,w401],[w130,w247,w321,w397,w401],[w121,w247,w327,w397,w401],[w105,w206,w290,w321,w387],[w206,w245,w321,w387,w401],[w31,w121,w193,w247,w401],[w305,w321,w332,w362,w401],[w193,w241,w316,w386,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_6 : LevelN true n73_T 4 n73_d4_6 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa5a97a5a93a328d,0x297]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_7 : List (List Nat) := [[w61,w193,w241,w386,w401],[w193,w241,w321,w383,w401],[w57,w193,w241,w321,w401],[w193,w241,w321,w368,w401],[w193,w241,w252,w321,w401],[w128,w241,w321,w362,w401],[w142,w241,w321,w362,w401],[w183,w241,w321,w386,w401],[w54,w183,w241,w321,w401],[w183,w241,w321,w361,w401],[w30,w183,w241,w321,w401],[w241,w267,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_7 : LevelN true n73_T 4 n73_d4_7 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa669849299a6124]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_8 : List (List Nat) := [[w176,w241,w321,w362,w401],[w198,w241,w321,w362,w401],[w134,w241,w321,w361,w401],[w30,w134,w241,w321,w401],[w123,w241,w321,w362,w401],[w135,w241,w321,w362,w401],[w100,w190,w241,w321,w362],[w190,w241,w321,w386,w401],[w54,w190,w241,w321,w401],[w241,w269,w321,w362,w401],[w171,w241,w321,w362,w401],[w185,w241,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_8 : LevelN true n73_T 4 n73_d4_8 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa769ca6e9ba690b,0x332a1a76a0a7e9e]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_9 : List (List Nat) := [[w139,w241,w321,w386,w401],[w54,w139,w241,w321,w401],[w62,w139,w241,w321,w362],[w30,w100,w193,w241,w321],[w54,w193,w241,w386,w401],[w78,w241,w321,w386,w401],[w187,w241,w321,w386,w401],[w137,w241,w321,w386,w401],[w193,w241,w321,w378,w401],[w19,w193,w241,w321,w401],[w54,w209,w241,w321,w401],[w54,w174,w241,w321,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_9 : LevelN true n73_T 4 n73_d4_9 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa7ccc]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_10 : List (List Nat) := [[w52,w193,w241,w321,w401],[w193,w241,w321,w326,w401],[w54,w78,w241,w321,w401],[w193,w241,w321,w384,w401],[w56,w193,w241,w321,w401],[w193,w255,w321,w362,w401],[w30,w193,w241,w321,w361],[w78,w241,w321,w361,w401],[w182,w241,w321,w361,w401],[w133,w241,w321,w361,w401],[w193,w241,w321,w381,w401],[w193,w250,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_10 : LevelN true n73_T 4 n73_d4_10 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa6e99a96a4a8ea2]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_11 : List (List Nat) := [[w30,w199,w241,w321,w401],[w30,w184,w241,w321,w401],[w30,w193,w250,w321,w401],[w30,w193,w232,w321,w401],[w193,w241,w321,w327,w401],[w30,w78,w241,w321,w401],[w54,w123,w247,w397,w401],[w283,w321,w386,w397,w401],[w190,w247,w321,w378,w397],[w54,w283,w321,w397,w401],[w247,w274,w386,w397,w401],[w98,w193,w316,w386,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_11 : LevelN true n73_T 4 n73_d4_11 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0x2a0a7e9ea7697]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_12 : List (List Nat) := [[w58,w193,w247,w386,w401],[w193,w247,w316,w378,w401],[w19,w193,w247,w316,w401],[w65,w98,w193,w321,w362],[w193,w247,w316,w381,w401],[w220,w290,w316,w386,w387],[w241,w290,w316,w368,w387],[w241,w316,w356,w386,w387],[w58,w241,w290,w386,w387],[w108,w193,w321,w378,w387],[w108,w193,w321,w358,w401],[w193,w279,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_12 : LevelN true n73_T 4 n73_d4_12 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 256 8 [0xd1]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_13 : List (List Nat) := [[w62,w139,w193,w238,w362],[w54,w193,w238,w386,w401],[w62,w193,w238,w386,w401],[w193,w238,w321,w378,w401],[w19,w193,w238,w321,w401],[w15,w212,w247,w386,w401],[w15,w193,w225,w386,w401],[w15,w62,w193,w247,w378],[w169,w247,w321,w378,w387],[w193,w225,w321,w378,w387],[w11,w193,w243,w321,w378],[w2,w193,w235,w321,w378]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_13 : LevelN true n73_T 4 n73_d4_13 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xa9ea7a9aa7a9aa6,0x2a8]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_14 : List (List Nat) := [[w193,w238,w321,w366,w401],[w193,w238,w266,w321,w401],[w95,w193,w321,w362,w401],[w193,w238,w325,w362,w401],[w186,w238,w321,w362,w401],[w136,w238,w321,w362,w401],[w62,w101,w193,w238,w362],[w52,w193,w238,w321,w401],[w193,w238,w321,w326,w401],[w54,w193,w238,w354,w401],[w54,w62,w193,w238,w401],[w212,w238,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_14 : LevelN true n73_T 4 n73_d4_14 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xaaeacaaea9aaaa9]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_15 : List (List Nat) := [[w169,w238,w321,w362,w401],[w62,w212,w238,w362,w401],[w62,w169,w238,w362,w401],[w62,w193,w254,w362,w401],[w62,w193,w221,w362,w401],[w52,w62,w193,w238,w401],[w19,w62,w193,w238,w401],[w30,w193,w238,w321,w361],[w193,w238,w321,w381,w401],[w199,w238,w321,w362,w401],[w184,w238,w321,w362,w401],[w30,w199,w238,w321,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_15 : LevelN true n73_T 4 n73_d4_15 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xabaa9abeadabaad,0xa9aaf]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_16 : List (List Nat) := [[w30,w184,w238,w321,w401],[w30,w193,w249,w321,w401],[w193,w238,w321,w327,w401],[w15,w54,w212,w247,w401],[w15,w62,w193,w247,w326],[w15,w54,w193,w256,w401],[w15,w212,w256,w362,w401],[w15,w212,w225,w362,w401],[w15,w52,w212,w247,w401],[w15,w19,w212,w247,w401],[w15,w205,w212,w247,w401],[w15,w26,w212,w247,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_16 : LevelN true n73_T 4 n73_d4_16 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xac2aeab6acaa6ab]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_17 : List (List Nat) := [[w15,w52,w193,w256,w401],[w15,w19,w193,w225,w401],[w59,w62,w193,w247,w401],[w21,w62,w193,w247,w401],[w175,w247,w321,w387,w401],[w207,w247,w321,w387,w401],[w212,w247,w327,w387,w401],[w193,w253,w321,w387,w401],[w193,w227,w321,w387,w401],[w193,w237,w321,w327,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_17 : LevelN true n73_T 4 n73_d4_17 :=
  levelStep_fast (nl := 46) (nx := n73_x3) (hintWords 1024 6 [0xac6b0a9eb1ac6af]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := ((((n73_d4_0 ++ n73_d4_1) ++ (n73_d4_2 ++ n73_d4_3)) ++ ((n73_d4_4 ++ n73_d4_5) ++ (n73_d4_6 ++ (n73_d4_7 ++ n73_d4_8)))) ++ (((n73_d4_9 ++ n73_d4_10) ++ (n73_d4_11 ++ n73_d4_12)) ++ ((n73_d4_13 ++ n73_d4_14) ++ (n73_d4_15 ++ (n73_d4_16 ++ n73_d4_17)))))
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l4_0 n73_l4_1) (LevelN_append n73_l4_2 n73_l4_3)) (LevelN_append (LevelN_append n73_l4_4 n73_l4_5) (LevelN_append n73_l4_6 (LevelN_append n73_l4_7 n73_l4_8)))) (LevelN_append (LevelN_append (LevelN_append n73_l4_9 n73_l4_10) (LevelN_append n73_l4_11 n73_l4_12)) (LevelN_append (LevelN_append n73_l4_13 n73_l4_14) (LevelN_append n73_l4_15 (LevelN_append n73_l4_16 n73_l4_17)))))
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 214 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w290,w321,w338,w362,w397,w401],[w290,w316,w338,w362,w387,w397],[w15,w193,w290,w338,w364,w387],[w15,w193,w290,w338,w362,w401],[w162,w262,w290,w321,w362,w387],[w262,w290,w321,w362,w387,w391],[w121,w262,w290,w362,w387,w404],[w121,w290,w297,w362,w387,w404],[w15,w121,w290,w297,w362,w387],[w15,w121,w151,w290,w362,w401],[w151,w290,w362,w386,w397,w404],[w28,w151,w290,w362,w397,w404]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xa101204c1804c17,0x136850502b0942f,0x15454a184d]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_1 : List (List Nat) := [[w290,w297,w316,w321,w362,w387],[w151,w290,w316,w321,w362,w401],[w151,w290,w316,w362,w386,w387],[w140,w290,w297,w321,w362,w387],[w154,w193,w290,w321,w362,w404],[w154,w193,w290,w321,w364,w387],[w154,w193,w290,w321,w358,w387],[w134,w154,w290,w321,w362,w387],[w154,w193,w290,w321,w362,w401],[w111,w290,w321,w362,w397,w401],[w111,w290,w321,w386,w387,w397],[w54,w111,w290,w321,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_1 : LevelN true n73_T 5 n73_d5_1 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x481b164580e811,0x152871701106058,0xe81a1906306811,23]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_2 : List (List Nat) := [[w111,w193,w321,w386,w387,w401],[w54,w111,w193,w321,w387,w401],[w111,w193,w318,w362,w387,w401],[w62,w111,w193,w362,w387,w401],[w18,w111,w193,w321,w362,w401],[w111,w193,w321,w361,w387,w401],[w30,w111,w193,w321,w387,w401],[w48,w111,w193,w290,w386,w387],[w12,w111,w193,w321,w386,w387],[w111,w193,w290,w386,w387,w404],[w302,w321,w354,w362,w387,w397],[w43,w302,w321,w362,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_2 : LevelN true n73_T 5 n73_d5_2 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x28815078]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_3 : List (List Nat) := [[w241,w302,w321,w362,w387,w397],[w98,w302,w321,w362,w387,w397],[w247,w302,w321,w386,w387,w397],[w54,w247,w302,w321,w387,w397],[w247,w302,w321,w362,w397,w404],[w193,w302,w321,w362,w387,w389],[w193,w247,w321,w386,w387,w402],[w54,w193,w247,w321,w387,w402],[w193,w239,w302,w321,w362,w387],[w13,w193,w247,w321,w386,w387],[w13,w54,w193,w247,w321,w387],[w193,w247,w302,w386,w387,w404]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_3 : LevelN true n73_T 5 n73_d5_3 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 256 8 [0x8685]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_4 : List (List Nat) := [[w229,w290,w321,w362,w387,w395],[w12,w247,w321,w349,w362,w395],[w247,w290,w349,w386,w387,w395],[w193,w247,w321,w386,w395,w401],[w54,w193,w247,w321,w395,w401],[w12,w193,w247,w321,w386,w395],[w106,w247,w290,w386,w387,w395],[w290,w310,w321,w349,w362,w395],[w69,w290,w321,w349,w362,w395],[w229,w247,w290,w321,w362,w395],[w229,w290,w321,w362,w395],[w72,w247,w290,w321,w362,w395]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_4 : LevelN true n73_T 5 n73_d5_4 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xa2e89a2891a2425,0x2528b26094a2e8a,0x681b298a629a8c,0x48a6]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_5 : List (List Nat) := [[w193,w290,w291,w321,w362,w395],[w43,w290,w305,w321,w362,w395],[w193,w240,w247,w321,w362,w402],[w193,w247,w321,w386,w395,w402],[w54,w193,w247,w321,w395,w402],[w193,w247,w321,w359,w362,w402],[w193,w247,w290,w354,w386,w395],[w43,w193,w247,w290,w386,w395],[w193,w247,w290,w357,w386,w395],[w5,w193,w247,w321,w386,w395],[w193,w247,w290,w310,w386,w395],[w69,w193,w247,w290,w386,w395]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_5 : LevelN true n73_T 5 n73_d5_5 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xa3854a34541d87f,0xa3ca3]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_6 : List (List Nat) := [[w193,w240,w247,w290,w386,w395],[w97,w193,w247,w290,w386,w395],[w109,w143,w290,w321,w362,w387],[w76,w143,w290,w321,w362,w387],[w143,w290,w310,w321,w362,w387],[w69,w143,w290,w321,w362,w387],[w143,w290,w321,w362,w387,w400],[w11,w143,w290,w321,w362,w387],[w143,w247,w321,w362,w387,w401],[w12,w143,w247,w321,w362,w387],[w168,w229,w321,w362,w387,w401],[w12,w168,w229,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_6 : LevelN true n73_T 5 n73_d5_6 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xa4814a4412a40a3,0xa528924693]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_7 : List (List Nat) := [[w168,w229,w290,w386,w387],[w147,w247,w321,w349,w362,w387],[w168,w247,w349,w386,w387,w401],[w17,w168,w247,w321,w362,w401],[w168,w229,w247,w290,w386,w387],[w72,w168,w247,w290,w386,w387],[w12,w168,w247,w349,w386,w387],[w17,w168,w247,w290,w386,w387],[w168,w241,w321,w362,w397,w401],[w168,w241,w290,w386,w387,w397],[w168,w241,w290,w353,w362,w387],[w89,w168,w241,w290,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_7 : LevelN true n73_T 5 n73_d5_7 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x50b32ccb32c8b2,0xa52932ccb3a28b3,0xa528ba5693a5692,0x32a973269631c94]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_8 : List (List Nat) := [[w168,w241,w290,w321,w362,w401],[w168,w241,w321,w362,w401],[w168,w241,w290,w321,w386,w387],[w168,w241,w290,w362,w386,w387],[w168,w241,w290,w386,w387],[w28,w168,w241,w290,w362,w387],[w54,w168,w241,w290,w321,w387],[w147,w247,w321,w362,w397,w401],[w147,w247,w321,w362,w397],[w168,w241,w247,w321,w362,w401],[w4,w168,w247,w321,w362,w401],[w98,w168,w321,w362,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_8 : LevelN true n73_T 5 n73_d5_8 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x2589632e9831096,0x330cc0b0cc32c96,0xa68cc330cca64cc,0xa829fa7a9da729b,0x2529ca8894272a1,0xa8cce338ce334cd,0x338c6338ce250ce,0x344d033aa433cc6,0xaa2a7a9aa5a6a9d,0xab2abaaa9ba5aa9,0x31c5baa4c725aad,0xaac5b31eaa]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_9 : List (List Nat) := [[w168,w247,w321,w386,w397,w401],[w54,w168,w247,w321,w397,w401],[w168,w247,w318,w362,w397,w401],[w62,w168,w247,w362,w397,w401],[w168,w247,w321,w361,w397,w401],[w30,w168,w247,w321,w397,w401],[w168,w247,w290,w386,w397,w404],[w168,w241,w247,w290,w386,w387],[w4,w168,w247,w290,w386,w387],[w98,w168,w290,w386,w387,w397],[w168,w247,w290,w386,w387,w403],[w73,w168,w247,w290,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_9 : LevelN true n73_T 5 n73_d5_9 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xac6b0a72acabeae,0xa96b2a7e9ea76ad,0x336b4a86a6acea0,0x2b6ad4cd]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_10 : List (List Nat) := [[w147,w247,w321,w362,w387,w403],[w147,w193,w247,w321,w361,w387],[w30,w147,w193,w247,w321,w387],[w144,w147,w193,w247,w321,w387],[w22,w147,w193,w247,w321,w387],[w106,w147,w247,w321,w362,w387],[w11,w147,w193,w247,w321,w362],[w147,w193,w247,w321,w386,w387],[w54,w147,w193,w247,w321,w387],[w18,w147,w193,w247,w321,w362],[w148,w247,w321,w362,w387,w401],[w168,w245,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_10 : LevelN true n73_T 5 n73_d5_10 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xa9ea6a96b9ae2b7,0xab2baaaabaaaaa8,0xadead]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_11 : List (List Nat) := [[w63,w168,w247,w362,w387,w401],[w168,w212,w247,w362,w387,w401],[w177,w193,w247,w321,w387,w401],[w229,w290,w321,w362,w387,w391],[w121,w229,w321,w362,w387,w401],[w12,w121,w229,w321,w362,w387],[w17,w121,w247,w321,w362,w401],[w229,w290,w321,w362,w397,w401],[w229,w290,w321,w386,w387,w397],[w54,w229,w290,w321,w387,w397],[w229,w290,w321,w343,w362,w387],[w8,w229,w290,w321,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_11 : LevelN true n73_T 5 n73_d5_11 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x5d0b4305c42eb8,0x2cc1a24491]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_12 : List (List Nat) := [[w8,w54,w229,w290,w321,w387],[w15,w193,w229,w349,w362,w401],[w17,w193,w229,w321,w362,w401],[w190,w229,w321,w362,w387,w401],[w139,w229,w321,w362,w387,w401],[w193,w229,w321,w386,w387,w401],[w54,w193,w229,w321,w387,w401],[w15,w193,w229,w321,w362,w401],[w193,w229,w321,w361,w387,w401],[w30,w193,w229,w321,w387,w401],[w159,w229,w290,w321,w386,w387],[w114,w229,w290,w321,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_12 : LevelN true n73_T 5 n73_d5_12 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x1710b082bba4c5c,0x6abb]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_13 : List (List Nat) := [[w12,w193,w229,w321,w386,w387],[w15,w193,w229,w290,w386,w387],[w124,w247,w321,w362,w387,w401],[w15,w190,w247,w349,w362,w401],[w15,w139,w247,w349,w362,w401],[w15,w193,w247,w349,w386,w401],[w17,w193,w247,w321,w386,w401],[w193,w238,w321,w349,w362,w401],[w15,w54,w193,w247,w349,w401],[w15,w193,w248,w349,w362,w401],[w15,w193,w238,w349,w362,w401],[w193,w247,w341,w349,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_13 : LevelN true n73_T 5 n73_d5_13 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x3602b0aebb2ce94,0xaf6bcaf130082bb,0x2be]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_14 : List (List Nat) := [[w15,w193,w247,w349,w364,w401],[w15,w193,w247,w349,w358,w401],[w15,w90,w193,w349,w362,w401],[w15,w193,w247,w345,w362,w401],[w15,w35,w193,w247,w362,w401],[w15,w193,w247,w349,w361,w401],[w15,w30,w193,w247,w349,w401],[w17,w90,w193,w321,w362,w401],[w17,w54,w193,w247,w321,w401],[w193,w247,w321,w345,w361,w387],[w193,w230,w321,w362,w387,w401],[w193,w247,w327,w349,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_14 : LevelN true n73_T 5 n73_d5_14 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x42ebf4cebfaf8d8,0x2bf]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_15 : List (List Nat) := [[w54,w193,w238,w290,w349,w387],[w193,w238,w290,w349,w358,w387],[w121,w236,w290,w321,w362,w387],[w121,w247,w321,w362,w388,w401],[w54,w121,w247,w290,w387,w388],[w193,w236,w321,w362,w401],[w193,w236,w290,w321,w386,w387],[w54,w193,w236,w290,w321,w387],[w193,w247,w321,w386,w388,w401],[w54,w193,w247,w321,w388,w401],[w38,w54,w121,w247,w387,w401],[w38,w241,w290,w386,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_15 : LevelN true n73_T 5 n73_d5_15 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x556c0af864af147,0x152c3b050bb0ac1,0xb04cc32c20b0ec2,0xb16c4094cc558cc,0xb10ce0942509425,0xb0ec5b0ec4b16c2,0x2c6]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_16 : List (List Nat) := [[w38,w98,w290,w386,w387,w397],[w38,w62,w139,w247,w362,w387],[w38,w193,w238,w321,w362,w401],[w38,w193,w238,w290,w386,w387],[w156,w290,w321,w362,w397,w401],[w156,w290,w321,w362,w397,w404],[w193,w211,w247,w290,w369,w387],[w193,w242,w321,w362,w401],[w121,w241,w290,w321,w362,w401],[w121,w241,w321,w362,w401],[w121,w241,w290,w321,w386,w387],[w54,w121,w241,w290,w321,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_16 : LevelN true n73_T 5 n73_d5_16 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x94761d8a305c25,0x3302eb22c731025,0xb2ac94912449048,0xb3eceb36ccb2d24,0x2cda8acca90ce]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_17 : List (List Nat) := [[w210,w247,w321,w362,w397,w401],[w121,w241,w247,w321,w362,w401],[w121,w247,w321,w386,w397,w401],[w54,w121,w247,w321,w397,w401],[w121,w247,w321,w361,w397,w401],[w30,w121,w247,w321,w397,w401],[w54,w121,w247,w290,w397,w404],[w127,w206,w247,w290,w321,w387],[w105,w121,w290,w321,w362,w387],[w122,w126,w290,w321,w362,w387],[w104,w193,w321,w362,w387,w401],[w15,w193,w210,w247,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_17 : LevelN true n73_T 5 n73_d5_17 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xac2d031ecb34cc7,0xb46ce34ecdabecc,0x4ced3b4eb4b3ed2]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_18 : List (List Nat) := [[w121,w245,w321,w362,w387,w401],[w63,w121,w247,w362,w387,w401],[w15,w121,w151,w247,w362,w401],[w15,w106,w121,w247,w362,w401],[w15,w121,w193,w247,w361,w401],[w15,w30,w121,w193,w247,w401],[w130,w193,w247,w321,w387,w401],[w121,w193,w247,w327,w387,w401],[w290,w305,w321,w332,w362,w387],[w67,w290,w321,w332,w362,w387],[w193,w290,w321,w332,w362,w401],[w193,w290,w316,w353,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_18 : LevelN true n73_T 5 n73_d5_18 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xb46d542c2b0aed4,0x6d81bb5859b5ad2]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_19 : List (List Nat) := [[w183,w241,w321,w362,w397,w401],[w193,w241,w321,w386,w397,w401],[w54,w193,w241,w321,w397,w401],[w193,w241,w316,w321,w362,w401],[w61,w193,w241,w321,w362,w401],[w193,w241,w321,w360,w362,w401],[w29,w193,w241,w321,w362,w401],[w193,w241,w290,w316,w386,w387],[w61,w193,w241,w290,w386,w387],[w193,w241,w321,w356,w362,w387],[w193,w241,w321,w353,w362,w401],[w89,w193,w241,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_19 : LevelN true n73_T 5 n73_d5_19 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xb6ad949048b62d7,0x6ded812027b5ccc,0x33ad7339b709d24,0xb0c7058ccb60ce,0xb72db0b0c7]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_20 : List (List Nat) := [[w183,w241,w321,w362,w401],[w134,w241,w321,w362,w401],[w190,w241,w321,w362,w401],[w139,w241,w321,w362,w401],[w193,w241,w321,w362,w375,w401],[w93,w193,w241,w321,w362,w401],[w100,w193,w241,w321,w362,w401],[w193,w241,w312,w321,w362,w401],[w193,w241,w321,w362,w386,w401],[w193,w241,w321,w386,w401],[w28,w193,w241,w321,w362,w401],[w54,w193,w241,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_20 : LevelN true n73_T 5 n73_d5_20 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x6e0ccb74cc25896,0xb8ae1b82dfb78cc,0x6dcccb91246e6e3,0x258cbb9ee6b9524,0x332e8330cb25896,0xbaeea32dba332e9,0x491bbbb425096ec,0xbc1bc332ef492ee,0x31c25096f2096f1,0xba9ba31db831db8,0x332df6f524332f3,0xb329cbd5bebd124,0xbd1bdbc2ebbdef6,0x1d10b33124be6f8,0x2f4b80cc491bf]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_21 : List (List Nat) := [[w54,w193,w241,w321,w401],[w193,w241,w318,w321,w362,w401],[w62,w193,w241,w321,w362,w401],[w193,w241,w321,w361,w362,w401],[w193,w241,w321,w361,w401],[w30,w193,w241,w321,w362,w401],[w30,w193,w241,w321,w401],[w193,w241,w290,w321,w386,w401],[w123,w247,w321,w362,w397,w401],[w190,w241,w247,w321,w362,w401],[w190,w247,w321,w386,w397,w401],[w54,w190,w247,w321,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_21 : LevelN true n73_T 5 n73_d5_21 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xbf6fc6fef4beefa,0xbc6ecb369dbf9c0,0x49300bfe9e490cc,0xa7ef9bf074c04cc,0xc0ae6b8524332f2,0xc1704b3aa0c0dc1,0x70b02bf30609425,0xb9ee21d30733124,0xc330bc2b09c2302,0xa870d711c3c0af9,0x252f309425096cf,0xc3cc725b0eba0d3,0x2ecc3b11c42eb]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_22 : List (List Nat) := [[w171,w247,w321,w362,w397,w401],[w139,w241,w247,w321,w362,w401],[w139,w247,w321,w386,w397,w401],[w54,w139,w247,w321,w397,w401],[w62,w139,w247,w321,w362,w397],[w247,w284,w321,w386,w397,w401],[w78,w247,w321,w386,w397,w401],[w193,w241,w247,w321,w386,w401],[w4,w193,w247,w321,w386,w401],[w98,w193,w321,w386,w397,w401],[w193,w247,w316,w386,w397,w401],[w193,w247,w316,w386,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_22 : LevelN true n73_T 5 n73_d5_22 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xbc6f031eee3e0c7,0x35af535b12bc8f8,0xb5f136f8766faf5,0xc54761db141db13,0x316]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_23 : List (List Nat) := [[w61,w193,w247,w386,w397,w401],[w193,w247,w321,w378,w397,w401],[w98,w193,w316,w321,w362,w401],[w193,w247,w316,w362,w386,w401],[w62,w193,w247,w316,w362,w401],[w193,w247,w316,w321,w361,w401],[w30,w193,w247,w316,w321,w401],[w193,w225,w321,w362,w397,w401],[w193,w247,w317,w321,w362,w401],[w193,w247,w321,w327,w397,w401],[w30,w247,w284,w321,w397,w401],[w30,w78,w247,w321,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_23 : LevelN true n73_T 5 n73_d5_23 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x73f15be310b6098,0xc5b18c5924c4f17,0xc34ffc32d21d074]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_24 : List (List Nat) := [[w30,w193,w241,w247,w321,w401],[w98,w193,w290,w316,w386,w387],[w151,w247,w290,w316,w386,w387],[w106,w247,w290,w316,w386,w387],[w247,w290,w305,w316,w386,w387],[w67,w247,w290,w316,w386,w387],[w193,w247,w290,w316,w386,w401],[w61,w98,w193,w290,w386,w387],[w98,w193,w321,w356,w362,w387],[w241,w308,w321,w362,w387,w397],[w241,w290,w316,w353,w362,w387],[w89,w241,w290,w316,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_24 : LevelN true n73_T 5 n73_d5_24 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x5cf1977313c34ff,0xcac68c9]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_25 : List (List Nat) := [[w241,w290,w316,w321,w386,w387],[w241,w290,w316,w386,w387],[w241,w316,w321,w356,w362,w387],[w241,w290,w316,w321,w383,w387],[w57,w241,w290,w316,w321,w387],[w241,w290,w316,w362,w386,w387],[w28,w241,w290,w316,w362,w387],[w54,w241,w290,w316,w321,w387],[w247,w321,w356,w386,w387,w397],[w61,w247,w290,w316,w386,w387],[w241,w247,w290,w316,w386,w387],[w247,w316,w356,w386,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_25 : LevelN true n73_T 5 n73_d5_25 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x250942531b34494,0xc6cc433894c70d1,0x318943449425094,0x34494250cf09494,0x3471b34494]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_26 : List (List Nat) := [[w247,w321,w356,w383,w387,w397],[w57,w247,w321,w356,w387,w397],[w54,w247,w321,w356,w387,w397],[w226,w290,w315,w321,w362,w387],[w8,w226,w290,w321,w386,w387],[w8,w54,w226,w290,w321,w387],[w11,w193,w303,w321,w362,w387],[w170,w290,w314,w321,w362,w387],[w170,w290,w321,w362,w363,w387],[w108,w193,w321,w386,w387,w401],[w54,w108,w193,w321,w387,w401],[w15,w108,w193,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_26 : LevelN true n73_T 5 n73_d5_26 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x1d31d8420f2cc14,0x31e]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_27 : List (List Nat) := [[w18,w108,w193,w321,w362,w401],[w108,w193,w321,w361,w387,w401],[w30,w108,w193,w321,w387,w401],[w54,w193,w247,w348,w387,w401],[w15,w193,w247,w348,w362,w401],[w54,w123,w193,w247,w387,w401],[w190,w193,w247,w321,w378,w387],[w193,w196,w247,w321,w362,w401],[w190,w197,w247,w321,w362,w401],[w190,w193,w238,w321,w362,w401],[w183,w245,w321,w362,w387,w401],[w134,w245,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_27 : LevelN true n73_T 5 n73_d5_27 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x1d31073f1dc390b,0x1d31f]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_28 : List (List Nat) := [[w193,w245,w321,w386,w387,w401],[w54,w193,w245,w321,w387,w401],[w193,w247,w320,w386,w387,w401],[w63,w193,w247,w386,w387,w401],[w193,w247,w321,w380,w387,w401],[w62,w193,w247,w320,w362,w387],[w54,w193,w247,w320,w387,w401],[w193,w247,w320,w385,w387,w401],[w55,w193,w247,w320,w387,w401],[w54,w63,w193,w247,w387,w401],[w63,w212,w247,w362,w387,w401],[w53,w63,w193,w247,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_28 : LevelN true n73_T 5 n73_d5_28 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 512 7 [0x42c5699]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_29 : List (List Nat) := [[w20,w63,w193,w247,w387,w401],[w193,w224,w321,w362,w387,w401],[w193,w247,w321,w379,w387,w401],[w1,w193,w247,w321,w378,w387],[w110,w193,w321,w362,w387,w401],[w139,w193,w238,w321,w362,w401],[w15,w62,w139,w193,w247,w362],[w193,w197,w247,w321,w386,w401],[w193,w238,w247,w321,w386,w401],[w193,w238,w321,w386,w401],[w15,w43,w193,w247,w386,w401],[w15,w62,w193,w247,w386,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_29 : LevelN true n73_T 5 n73_d5_29 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xc8876c862ac8320,0xc9f26c9722c9323]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_30 : List (List Nat) := [[w15,w193,w247,w321,w378,w401],[w193,w247,w321,w378,w387,w406],[w194,w247,w321,w386,w387,w401],[w191,w247,w321,w386,w387,w401],[w193,w244,w321,w386,w387,w401],[w212,w247,w321,w386,w387,w401],[w169,w247,w321,w386,w387,w401],[w193,w225,w321,w386,w387,w401],[w62,w193,w247,w321,w378,w387],[w11,w193,w247,w321,w378,w401],[w193,w243,w247,w321,w378,w387],[w2,w193,w247,w321,w378,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_30 : LevelN true n73_T 5 n73_d5_30 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xca325c9dcf73f23,0xc9dcfca728ca726,0x32bcab2a]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_31 : List (List Nat) := [[w193,w197,w248,w321,w362,w401],[w193,w197,w238,w321,w362,w401],[w193,w197,w247,w321,w364,w401],[w193,w197,w247,w321,w358,w401],[w183,w197,w247,w321,w362,w401],[w54,w193,w197,w247,w321,w401],[w193,w197,w247,w321,w361,w401],[w30,w193,w197,w247,w321,w401],[w188,w193,w238,w321,w362,w401],[w188,w193,w247,w321,w358,w401],[w193,w238,w321,w362,w364,w401],[w193,w238,w321,w364,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_31 : LevelN true n73_T 5 n73_d5_31 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x1da2a8e8768b0c3,0x2509425]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_32 : List (List Nat) := [[w193,w238,w321,w358,w362,w401],[w193,w238,w321,w358,w401],[w193,w238,w282,w321,w362,w401],[w79,w193,w238,w321,w362,w401],[w183,w193,w238,w321,w362,w401],[w193,w238,w321,w362,w370,w401],[w25,w193,w238,w321,w362,w401],[w134,w193,w238,w321,w362,w401],[w193,w238,w321,w362,w374,w401],[w94,w193,w238,w321,w362,w401],[w101,w193,w238,w321,w362,w401],[w193,w238,w321,w362,w386,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_32 : LevelN true n73_T 5 n73_d5_32 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x94768aa3a1dabe,0x1d32dcb07409425,0xccb31cc076cbf2e,0xc8476]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_33 : List (List Nat) := [[w54,w193,w238,w321,w362,w401],[w54,w193,w238,w321,w401],[w193,w238,w318,w362,w401],[w62,w193,w238,w321,w362,w401],[w62,w193,w238,w362,w401],[w193,w238,w321,w361,w362,w401],[w193,w238,w321,w361,w401],[w30,w193,w238,w321,w362,w401],[w30,w193,w238,w321,w401],[w193,w238,w247,w321,w364,w401],[w193,w238,w247,w318,w362,w401],[w15,w193,w247,w346,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_33 : LevelN true n73_T 5 n73_d5_33 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xaf334cce3ac8721,0x1db361da3ccd476,0xcdc250963d1d876,0xc8b24cce3e4c338,0xcf33bceb391db36,0xc80258fc76cfb3d,0xd033f09425cc825,0xd0640cfc2509733,0xd1343cfc7442f42,0x9073fc934642f45,0x9425]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_34 : List (List Nat) := [[w15,w212,w247,w321,w362,w401],[w15,w169,w247,w321,w362,w401],[w15,w193,w225,w321,w362,w401],[w15,w54,w62,w193,w247,w401],[w62,w66,w193,w247,w362,w401],[w62,w193,w238,w247,w362,w401],[w15,w62,w212,w247,w362,w401],[w15,w193,w212,w247,w362,w401],[w15,w212,w247,w362,w401],[w15,w62,w169,w247,w362,w401],[w15,w62,w193,w256,w362,w401],[w15,w62,w193,w225,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_34 : LevelN true n73_T 5 n73_d5_34 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x42f38d1f2542f37,0xd1f48cdb2642e3e,0xd2f4ace425cf349,0xac2b0ac2bd374c,0x4cf3a0ac2bd3f4e,0xd474bcf350d2b3b]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_35 : List (List Nat) := [[w15,w52,w62,w193,w247,w401],[w15,w19,w62,w193,w247,w401],[w15,w62,w99,w193,w247,w362],[w30,w193,w238,w247,w321,w401],[w15,w193,w247,w321,w327,w401],[w193,w228,w321,w362,w387,w401],[w64,w193,w247,w321,w362,w387],[w54,w193,w247,w318,w387,w406],[w193,w247,w318,w327,w387,w401],[w54,w194,w247,w321,w387,w401],[w62,w194,w247,w321,w362,w387],[w54,w191,w247,w321,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_35 : LevelN true n73_T 5 n73_d5_35 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xd4f50d3348cf752,0x94746d474dc9f3e,0x12d]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_36 : List (List Nat) := [[w54,w193,w244,w321,w387,w401],[w212,w256,w321,w362,w387,w401],[w212,w225,w321,w362,w387,w401],[w52,w212,w247,w321,w387,w401],[w19,w212,w247,w321,w387,w401],[w205,w212,w247,w321,w387,w401],[w26,w212,w247,w321,w387,w401],[w11,w212,w247,w321,w362,w401],[w54,w212,w247,w321,w387,w401],[w212,w247,w321,w361,w387,w401],[w30,w212,w247,w321,w387,w401],[w169,w256,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_36 : LevelN true n73_T 5 n73_d5_36 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xd5b55d3354d2f4a,0xd1f4fd392442f4d,0xaf566882b]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_37 : List (List Nat) := [[w169,w225,w321,w362,w387,w401],[w52,w169,w247,w321,w387,w401],[w19,w169,w247,w321,w387,w401],[w11,w169,w247,w321,w362,w401],[w54,w169,w247,w321,w387,w401],[w169,w247,w321,w361,w387,w401],[w30,w169,w247,w321,w387,w401],[w52,w193,w225,w321,w387,w401],[w19,w193,w225,w321,w387,w401],[w193,w225,w321,w373,w387,w401],[w103,w193,w225,w321,w387,w401],[w54,w193,w225,w321,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_37 : LevelN true n73_T 5 n73_d5_37 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0xca758d5f28d5355,0x351]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_38 : List (List Nat) := [[w193,w225,w321,w361,w387,w401],[w30,w193,w225,w321,w387,w401],[w62,w193,w247,w327,w387,w401],[w19,w193,w256,w321,w387,w401],[w11,w193,w247,w321,w327,w401],[w16,w193,w247,w321,w327,w401],[w193,w197,w247,w290,w386,w404],[w107,w193,w290,w386,w387,w404],[w193,w247,w304,w386,w387,w404],[w193,w238,w290,w321,w386,w401],[w188,w193,w248,w290,w386,w387],[w188,w193,w238,w290,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_38 : LevelN true n73_T 5 n73_d5_38 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 1024 6 [0x1db59d5f56]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_39 : List (List Nat) := [[w153,w193,w290,w321,w364,w387],[w153,w193,w290,w321,w358,w387],[w153,w183,w290,w321,w362,w387],[w188,w193,w290,w354,w364,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_39 : LevelN true n73_T 5 n73_d5_39 :=
  levelStep_fast (nl := 214) (nx := n73_x4) (hintWords 2 64 []) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := (((((n73_d5_0 ++ n73_d5_1) ++ (n73_d5_2 ++ (n73_d5_3 ++ n73_d5_4))) ++ ((n73_d5_5 ++ n73_d5_6) ++ (n73_d5_7 ++ (n73_d5_8 ++ n73_d5_9)))) ++ (((n73_d5_10 ++ n73_d5_11) ++ (n73_d5_12 ++ (n73_d5_13 ++ n73_d5_14))) ++ ((n73_d5_15 ++ n73_d5_16) ++ (n73_d5_17 ++ (n73_d5_18 ++ n73_d5_19))))) ++ ((((n73_d5_20 ++ n73_d5_21) ++ (n73_d5_22 ++ (n73_d5_23 ++ n73_d5_24))) ++ ((n73_d5_25 ++ n73_d5_26) ++ (n73_d5_27 ++ (n73_d5_28 ++ n73_d5_29)))) ++ (((n73_d5_30 ++ n73_d5_31) ++ (n73_d5_32 ++ (n73_d5_33 ++ n73_d5_34))) ++ ((n73_d5_35 ++ n73_d5_36) ++ (n73_d5_37 ++ (n73_d5_38 ++ n73_d5_39))))))
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l5_0 n73_l5_1) (LevelN_append n73_l5_2 (LevelN_append n73_l5_3 n73_l5_4))) (LevelN_append (LevelN_append n73_l5_5 n73_l5_6) (LevelN_append n73_l5_7 (LevelN_append n73_l5_8 n73_l5_9)))) (LevelN_append (LevelN_append (LevelN_append n73_l5_10 n73_l5_11) (LevelN_append n73_l5_12 (LevelN_append n73_l5_13 n73_l5_14))) (LevelN_append (LevelN_append n73_l5_15 n73_l5_16) (LevelN_append n73_l5_17 (LevelN_append n73_l5_18 n73_l5_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l5_20 n73_l5_21) (LevelN_append n73_l5_22 (LevelN_append n73_l5_23 n73_l5_24))) (LevelN_append (LevelN_append n73_l5_25 n73_l5_26) (LevelN_append n73_l5_27 (LevelN_append n73_l5_28 n73_l5_29)))) (LevelN_append (LevelN_append (LevelN_append n73_l5_30 n73_l5_31) (LevelN_append n73_l5_32 (LevelN_append n73_l5_33 n73_l5_34))) (LevelN_append (LevelN_append n73_l5_35 n73_l5_36) (LevelN_append n73_l5_37 (LevelN_append n73_l5_38 n73_l5_39))))))
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 472 = n73_d5.length := by decide +kernel
def n73_d6_0 : List (List Nat) := [[w290,w321,w338,w362,w387,w397],[w15,w193,w290,w338,w362,w387],[w121,w290,w321,w362,w387,w392],[w121,w262,w290,w321,w362,w387],[w121,w151,w290,w321,w362,w387,w391],[w151,w290,w321,w362,w387,w391],[w6,w151,w290,w321,w362,w387],[w121,w151,w290,w321,w362,w387,w404],[w121,w151,w290,w362,w387,w404],[w15,w121,w151,w290,w362,w387],[w151,w290,w321,w362,w397,w404],[w151,w290,w316,w321,w362,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_0 : LevelN true n73_T 6 n73_d6_0 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x4c1305a8405c17,0x6c1aa141a04819,0x681d0601b0581c,0x481207c150541e,0x5014a182108012,0xa1c240901a08c22,0xa829048280a016,0xb02d0942c0ac2a,0xb82b0b02d0702b,0xb82b0b82b0bc2f,0xc02e0ac140502e,0x4a880c40802812,0xbc31a24340c433,0xa282b0ac360d42f,0xac2b0c42ca241a,0xec3a0483906830,0xb8250b83b0ec3c,0x443e0b0250f42e,0x98400fc1a0b011,0x44420c43110426,0xc431098430c411,0x1143a1103109826,0xb83a0b82d1141a,0xec141201a0b81a,0xa281a0b8120502b,0xa2c4812c4a0b049,0xb82e0ac2e0ec3b,0x482c0684c0ec14,0xe41a0681a1141a,0x1168c0b01a08c1a,0xec3a0ba8d0b82e,0xe83a140530ec3b,0xe81aa3e8e0e83a,0xec1209c560e81a,0xa14190601a04857,0x310c43a15812]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_1 : List (List Nat) := [[w151,w290,w316,w321,w362,w387],[w61,w151,w290,w321,w362,w387,w397],[w140,w151,w290,w321,w362,w387,w404],[w140,w151,w290,w321,w362,w387],[w15,w151,w193,w290,w321,w362,w404],[w15,w154,w193,w290,w321,w362,w387],[w154,w193,w290,w321,w362,w387],[w15,w151,w193,w290,w321,w364,w387],[w111,w193,w290,w321,w362,w387,w390],[w111,w290,w321,w362,w387,w397],[w111,w193,w321,w362,w387,w401],[w111,w193,w290,w321,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_1 : LevelN true n73_T 6 n73_d6_1 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x841d0681d08690,0x10c210841a0845a,0xa443a068110445b,0x8426098410c448,0x6a921204015c57,0x7819120481201a,0x1803a06c4304856,0xec14094141841a,0x1c0a044110f431,0xee931044409826,0x6a940b82e0ec14,0x68451881a05000,0x682303e94a5a95,0x194000680000042,0x114660f40902065,0x5a971141a1143a,0xa5416a5016a6016,0x6a861901a1a068,0x1c4010041705c6f,0x1c471a647208071,0x1c4121ce9ba6871,0xa70711c4711d474,0x1c69fa78761c69d,0x1e06e1dea2a86a0,0x1e854a68541e478,0xa94701eea4a72a3,0x7a]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_2 : List (List Nat) := [[w111,w193,w290,w321,w362,w387,w404],[w247,w302,w321,w362,w387,w397],[w43,w193,w302,w321,w362,w387],[w11,w193,w302,w321,w362,w387],[w193,w247,w321,w362,w387,w402],[w13,w193,w247,w302,w321,w362,w387],[w13,w193,w247,w321,w362,w387],[w193,w247,w302,w321,w386,w387],[w193,w247,w302,w321,w362,w387,w404],[w247,w290,w321,w349,w362,w387,w395],[w43,w193,w290,w321,w362,w387,w395],[w193,w247,w321,w362,w395,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_2 : LevelN true n73_T 6 n73_d6_2 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x5c17a940e0000e,0xaa6a81fc7fa9ea6,0xaaeaa1fc7f1fc17,0x1f412048801feac,0x20aad1f47d20465,0x194650481220ea7,0x1fc7f1f47d20882,0x947f1fc7f1fc75,0x194651d87fabeae,0x19484194650947f,0x942519465ac07d,0xacab12207f21c65,0x2288a152aa15089,0x1eab31f88bac6ae,0x6eb32087d20aac,0x6eb624eb524ab4,0x94120942506c7a,0x48306c0e1041b,0xae2b71d07425c96,0x26c9b0942526899,0x1b48721c6d09425]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_3 : List (List Nat) := [[w193,w247,w290,w321,w386,w387,w395],[w193,w247,w290,w386,w387,w395],[w247,w290,w321,w349,w362,w395],[w43,w193,w290,w321,w362,w395],[w193,w247,w321,w362,w395,w402],[w193,w247,w290,w321,w386,w395],[w193,w247,w290,w386,w395],[w143,w247,w290,w321,w362,w387],[w168,w229,w290,w321,w362,w387],[w11,w168,w290,w321,w349,w362,w387],[w168,w247,w321,w349,w362,w387,w401],[w168,w247,w290,w349,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_3 : LevelN true n73_T 6 n73_d6_3 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xae6b727054152b6,0x2607a25098276ae,0x15094ae85427c9e,0x150981509815098,0x260542889828498,0x250942609825094,0x278a328ca328c98,0x1eabcaec54294a4,0x6c1baf81baf41b,0x4812afc1b06c7a,0x941b1281b1e81b,0x15c5706ec015c12,0x20c8320ec106c25,0x96c21fc751e81b,0x94251d876b12c3,0x21c8709425096c5,0xb187a15054150a0,0x1e894b207a1eac7,0x2507a280a0b26c3,0x15054150542607a,0x28ca01505415054,0x260541505428ca3,0x28ca3252cbb2894,0xb3494252cc28ca3,0x2509428ca328ca3,0x28ca328ca325094,0xb46d009425b3ece,0x507ab4ed21e87a,0x1e8141e87ab56d4,0x244ad2b4912b433,0x2b4ad2b8a82b491,0x2b4adafab42b4ae,0x2c4b12c0ab2bcaf,0x6ad80501ab5ed6,0xb5092b4cb42c41a,0x15054b6edab5ad9,0x2d8540505415054,0x52dc15054ad854,0xb6add05014052d8,0x2df052de]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_4 : List (List Nat) := [[w17,w168,w247,w290,w321,w362,w387],[w43,w168,w290,w321,w362,w387,w397],[w168,w241,w290,w321,w362,w387,w397],[w168,w241,w290,w321,w362,w387],[w168,w247,w321,w362,w397,w401],[w168,w247,w290,w321,w386,w387,w397],[w168,w247,w290,w386,w387,w397],[w168,w247,w290,w321,w362,w397,w404],[w168,w193,w290,w321,w362,w387,w389],[w11,w173,w193,w290,w321,w362,w387],[w173,w193,w290,w321,w362,w387],[w147,w193,w247,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_4 : LevelN true n73_T 6 n73_d6_4 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xb7edb094b72c425,0x308c1302a7050ba,0x314c4aa020004c3,0xa6e1b8027094c6,0x320c43200100401,0x318ba320c4310c8,0x9448320c6320c8,0x52e22bcaf12048,0x16ee41cc72b8c14,0xba2e7b985b16ee5,0x31cc731c75baae9,0x1d47534cd21d475,0x1d4751d4be1d4d3,0xbbae5b82edbb2eb,0xbd2f3bcaf1bc2ef,0x354d4aaa9a272f5,0x5014bdaf0b98d6,0x354541505415054,0x360542609826054,0xbeaf9be2e8b86f7,0x36eac36854366fb,0x37cdeab6f636cdc,0x48e1104c3094e0,0x398e7000e839cb1,0x194653a4b13a0e8,0x39c00000e703810,0x3dcf526cf63a8ea,0xbfafd1d6fcbac6d,0xf7]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_5 : List (List Nat) := [[w147,w193,w247,w321,w362,w387],[w168,w247,w321,w362,w387,w401,w403],[w168,w193,w247,w321,w386,w387,w401],[w168,w193,w247,w318,w362,w387,w401],[w62,w168,w193,w247,w362,w387,w401],[w30,w168,w193,w247,w321,w387,w401],[w168,w193,w247,w290,w386,w387,w404],[w247,w290,w321,w349,w362,w387,w391],[w121,w229,w290,w321,w362,w387],[w11,w121,w290,w321,w349,w362,w387],[w121,w247,w321,w349,w362,w387,w401],[w17,w121,w247,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_5 : LevelN true n73_T 6 n73_d6_5 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x1b4f7c02ff1d6fc,0x1d6d9c04751b4f7,0x3e0f83e2ec3e075,0x3e0763e304c0f02,0x20308c1f06bf305,0xab8d6adcfba70fa,0x2669e3f2f0b6b03,0x969fc26f219425,0xa88fe3d70abcc65,0x27ef5bf8653fc25,0x3589441103acea5,0x947ac2c54052f6,0x2b4912440a2a002,0x2b8ae0c4312b833,0xd8350bc2f0c70b,0x681ac370c0ac2b,0x434030002b06814,0x43c2b00b0e1db0c,0x14c3825]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_6 : List (List Nat) := [[w229,w290,w321,w362,w387,w397],[w247,w290,w321,w349,w386,w387,w397],[w247,w290,w349,w362,w397,w404],[w247,w290,w321,w343,w349,w362,w387],[w8,w229,w290,w321,w349,w362,w387],[w8,w229,w290,w321,w362,w387],[w8,w247,w290,w321,w349,w386,w387],[w193,w290,w321,w349,w362,w387,w399],[w10,w193,w290,w321,w349,w362,w387],[w193,w229,w321,w349,w362,w387,w401],[w15,w193,w229,w290,w349,w362,w387],[w17,w193,w229,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_6 : LevelN true n73_T 6 n73_d6_6 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x4501c0651305c17,0x451144530f14027,0x4501bc471024491,0x2b41f2b8ae0c41a,0x45c941e91627310,0x128da3684a24892,0x370921284a128da,0x4409012890440dc,0x481b0489004890,0xb122a402c484a,0x68ad2449100802,0x4711c444ad2b8ae,0x45114451144751a,0x4811fc4c54c5313,0x48c00020254502b,0xc5914c5403c302b,0x1983107f1503c1a,0xc58250c400]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_7 : List (List Nat) := [[w193,w229,w290,w321,w362,w387,w399],[w193,w229,w321,w362,w387,w401],[w193,w229,w290,w321,w386,w387],[w15,w193,w229,w290,w321,w362,w387],[w11,w193,w290,w321,w350,w362,w387],[w11,w193,w290,w321,w342,w362,w387],[w193,w290,w321,w342,w349,w362,w387],[w193,w290,w321,w342,w362,w387],[w190,w247,w321,w349,w362,w387,w401],[w139,w247,w321,w349,w362,w387,w401],[w193,w247,w321,w349,w386,w387,w401],[w15,w193,w247,w321,w349,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_7 : LevelN true n73_T 6 n73_d6_7 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x42d0bc32d61bd14,0xc63174511445124,0xc6d14c6b191d114,0x24525c771c42d14,0x2ced8068b3c7f1e,0xc6713c41264981a,0x2b721050ae49f20,0x68ae4982002031,0x1992948f21c6c23,0x194654a92a0080b,0x4a92a3a52b,0xc612d09723c5f22,0xc94fac66da09724,0x1d90d2fb27c98d6,0xca3254c71b]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_8 : List (List Nat) := [[w15,w193,w247,w349,w362,w401],[w17,w193,w247,w321,w349,w362,w401],[w17,w193,w247,w321,w362,w401],[w193,w247,w321,w345,w362,w387,w401],[w35,w193,w247,w321,w362,w387,w401],[w30,w193,w247,w321,w349,w387,w401],[w15,w193,w247,w290,w349,w386,w387],[w17,w193,w247,w290,w321,w386,w387],[w193,w238,w290,w321,w349,w362,w387],[w15,w193,w238,w290,w349,w362,w387],[w193,w247,w290,w341,w349,w362,w387],[w15,w193,w247,w290,w349,w364,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_8 : LevelN true n73_T 6 n73_d6_8 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xcb72ccacbecab29,0xc932342d0b1d932,0xccb31cc32fcbb15,0x44333c5b0e4d935,0x4c0741d09a0952d,0xb6c6d1b49b26d37,0xc98250950b42f0e,0x1b536cbc2509734,0x4d86dcd8034e335,0x3ff323fb1dcdf30,0xc953dc84d815025,0xc9894b7ca250540,0xc9c0f0807a04814,0xcaf2a03f391eb38,0xcb0633607a]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_9 : List (List Nat) := [[w193,w246,w290,w321,w362,w387],[w121,w247,w290,w321,w362,w387,w388],[w193,w236,w290,w321,w362,w387],[w193,w247,w321,w362,w388,w401],[w193,w247,w290,w321,w386,w387,w388],[w193,w247,w290,w386,w387,w388],[w38,w247,w290,w321,w362,w387,w391],[w11,w38,w121,w290,w321,w362,w387],[w38,w121,w247,w321,w362,w387,w401],[w38,w241,w290,w321,w362,w387,w397],[w38,w247,w290,w321,w386,w387,w397],[w38,w247,w290,w386,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_9 : LevelN true n73_T 6 n73_d6_9 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xc4140c42500000,0x1bc654501c0c414,0x451141983d5383d,0xce8250955405014,0x1002018814cf33b,0x3233a32025320c8,0x1bc6f1942008155,0x9495548205383d,0xcff3e08020cf420,0x42c75cec751d475,0x947525c752f896,0xd00251d33d09474,0x26c25095304df41,0x1506d1b4250949b,0x53400173e27054,0x5609415157504d8,0x150d8150d836158,0x25094150a536159,0x150a256d5a36094,0xb52d3048250943b,0x4191db425873b,0x2ec7ad0c1b120c8,0xd0c98150d8360bb,0x5a16759d6659b44,84]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_10 : List (List Nat) := [[w11,w40,w193,w290,w321,w362,w387],[w193,w247,w321,w335,w362,w387,w401],[w38,w139,w247,w321,w362,w387,w401],[w38,w193,w247,w321,w386,w387,w401],[w15,w38,w193,w247,w321,w362,w401],[w38,w193,w247,w318,w362,w387,w401],[w38,w62,w193,w247,w362,w387,w401],[w30,w38,w193,w247,w321,w387,w401],[w15,w38,w193,w247,w290,w386,w387],[w38,w193,w238,w290,w321,w362,w387],[w156,w193,w290,w321,w362,w387,w391],[w121,w193,w290,w321,w362,w387,w393]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_10 : LevelN true n73_T 6 n73_d6_10 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xd1425c186d5b8e9,0x587464417035b40,0xd14255c4251d94a,0x27475d4543fc25,0x9444d1f4604800,0x5e8250c03111000,0xac0a02800]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_11 : List (List Nat) := [[w7,w121,w193,w290,w321,w362,w387],[w8,w121,w156,w290,w321,w362,w387],[w121,w156,w193,w290,w362,w387,w404],[w156,w193,w290,w321,w362,w387,w393],[w156,w290,w321,w362,w387,w397],[w8,w156,w290,w321,w362,w387],[w156,w193,w290,w321,w362,w387,w404],[w193,w247,w290,w321,w369,w387,w391],[w8,w121,w247,w290,w321,w369,w387],[w121,w193,w247,w321,w369,w387,w401],[w121,w193,w247,w290,w369,w387,w404],[w43,w193,w290,w321,w362,w387,w391]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_11 : LevelN true n73_T 6 n73_d6_11 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xe40e008300c17b,0x41705c6f1282b,0xd205009d7a0b401,0x8830c17ad257a,0x91c4717c20c02,0x250397a5e802,0x60c7a60831d240e,0x491816192261584,0xec4ad284a1d924,0x262c0e10025]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_12 : List (List Nat) := [[w193,w247,w290,w321,w386,w387,w391],[w193,w242,w290,w321,w362,w387],[w6,w193,w247,w321,w362,w401],[w43,w121,w290,w321,w362,w387,w397],[w121,w241,w290,w321,w362,w387],[w121,w247,w321,w362,w397,w401],[w121,w247,w290,w321,w386,w387,w397],[w121,w247,w290,w321,w362,w397,w404],[w121,w247,w290,w362,w397,w404],[w121,w127,w247,w290,w321,w362,w387],[w8,w43,w121,w290,w321,w362,w387],[w8,w121,w247,w290,w321,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_12 : LevelN true n73_T 6 n73_d6_12 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xa527c7a50094,0x6f1957a0b400,0xd2d7a0944410400,0x4b5241e87a5e97a,0x4934b1d12449124,0x26c9b4912426c99,0x94251d8761b46d,0xc41b4a58b05029,0x320c43102c0b41c,0x318c60c43131829,0x50140bc2f0b42c,0xbb4d0bb4c0c17c,0x31c2e0bb4fd382e,0x4912434cb91d4c7,0xd41242409034cd3,0xd49244934d49351,0x2f355d512449353,0xd2752d398d250bc,0x12b5606c1b23d8f,0x1284a0ac4a368da,0x128902404a370dc,0x6c4a1282b0ac8f,0xd6357008120481b,0x6599664c12]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_13 : List (List Nat) := [[w121,w193,w290,w321,w362,w387,w389],[w11,w126,w193,w290,w321,w362,w387],[w121,w126,w193,w290,w321,w362,w387],[w126,w193,w290,w321,w362,w387],[w11,w119,w193,w290,w321,w362,w387],[w120,w193,w247,w321,w362,w387,w401],[w193,w210,w247,w321,w362,w387,w401],[w121,w247,w321,w362,w387,w401,w403],[w1,w121,w247,w321,w362,w387,w401],[w121,w193,w247,w321,w386,w387,w401],[w15,w121,w193,w247,w362,w401],[w30,w121,w193,w247,w321,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_13 : LevelN true n73_T 6 n73_d6_13 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x50126604030c25,0x82b0c0444a42b,0x38101946502f59,0x66d9b66d9b00000,0x4906d67c9b3d57b,0x26f5a00f504e076,0x4e1a1d6d9f1b4f5,0x633226435d0af5c,0xd4876358f40ada2,0x1d8761d89024076,0x1d94a1d8761d876,0xaf5fd7b5b1d876,0xd8cf5d8b61d802b,0xd8755094ff]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_14 : List (List Nat) := [[w121,w193,w247,w290,w386,w387,w404],[w121,w193,w211,w247,w290,w362,w387],[w247,w290,w321,w323,w362,w397],[w8,w43,w290,w321,w362,w397],[w8,w247,w290,w321,w386,w397],[w43,w200,w290,w321,w362,w387,w397],[w43,w179,w290,w321,w362,w387,w397],[w42,w193,w290,w321,w362,w387,w397],[w43,w193,w290,w321,w362,w387,w398],[w43,w193,w290,w321,w332,w362,w387],[w193,w290,w321,w332,w362,w387,w397],[w193,w290,w321,w332,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_14 : LevelN true n73_T 6 n73_d6_14 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x484a12f4a2607a,0x942506c1b09425,0x6c25048be05c17,0x20d8b048126b890,0x6c1b062d8b00402,0x271401505462d8b,0x250946c9b225094,0x4a58b1bc296cdb3,0x62c430a4193046f,0x64290741b10c1b,0x6c1bd97645398b,0x6d44306c096d407,0x6d76619465,0x100576d41b]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_15 : List (List Nat) := [[w193,w290,w321,w353,w362,w387,w397],[w193,w241,w321,w362,w397,w401],[w193,w241,w290,w321,w386,w387,w397],[w193,w241,w290,w316,w321,w362,w387],[w61,w193,w241,w290,w321,w362,w387],[w193,w241,w290,w321,w353,w362,w387],[w89,w193,w241,w290,w321,w362,w387],[w193,w241,w321,w362,w401],[w193,w241,w290,w321,w386,w387],[w190,w247,w321,w362,w397,w401],[w139,w247,w321,w362,w397,w401],[w193,w247,w321,w386,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_15 : LevelN true n73_T 6 n73_d6_15 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0xd9c1b324010041b,0xb80c731c0000414,0x942709d24da124,0xdaf6ada49625924,0x49124db76c49124,0x330c4310250976e,0xda40525343b84c4,0x9c2910f70dbc94,0xdc767538010c431,0xdbcc8318c5dacc4,0xdb0140014e0a427,0x1bc2c006e207370,0x318c50f42d00772,0x2589625896dcee3,0x33124b94cc09c96,0x33124dd0ccd3524,0x330c4dd8ccdd524,0xdcc74dc874ddd24,0x9474de474de074,0xdfb7ddf37bde8cc,0xe082509781e037f,0xe1b8509425e1383,0xb98ce250942709c,0x714c53174e33ae8,0x6fdbfdf5bfe1dbf,0x31c756fdbf319c6,0x34f881d47531cc7,0xe25c81d5c71d4d3,0xe2f8a09425dd825,0xe312431cc709425,0x72875259c934cd3,0xe3924493774938d,0x72425097900978f,0x72f52bc392e4475,0xe4f8ee28d6731cb,0x34dcde5794df769,0x73b981db97e5876,0x9d275cbe65ce]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_16 : List (List Nat) := [[w193,w247,w316,w321,w362,w397,w401],[w193,w247,w316,w321,w362,w401],[w61,w193,w247,w321,w362,w397,w401],[w193,w247,w318,w321,w362,w397,w401],[w62,w193,w247,w321,w362,w397,w401],[w30,w193,w247,w321,w397,w401],[w193,w247,w290,w321,w386,w397,w404],[w193,w247,w290,w386,w397,w404],[w193,w247,w290,w316,w386,w387,w397],[w193,w247,w290,w316,w386,w387],[w61,w193,w247,w290,w386,w387,w397],[w61,w193,w247,w290,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_16 : LevelN true n73_T 6 n73_d6_16 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x72f9adad24240b9,0x74524e59d01d4d3,0x490741d1244919f,0x7489b1d87626c9a,0xe5f9b1d9d31d876,0xe7b9de70761d876,0xe636c490992e490,0x34dcbe06f249075,0x31c75490761b5d2,0xbcfa02e1cb34f9f,0x72dcb72f9ce0b90,0x34da2755cbe85cb,0x75f55bd7a3e89d6,0xe1825e9025094ff,0x761d80979e09425,0x768dc370a01eaf6,0x2509415094150d6,0x28094151db76c94,0xdbc94458bc1e854,0xe9fa655c54e5ba5,0x1e90026078ea7a8,0x3f3aa1e87a3f09e,0x1e8a41e8fc3f397,0x2f116260a5280a0,0xe63abdc09427854,0x2348d1e01436100,0x775dd2509428954,0x5c1705c157]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_17 : List (List Nat) := [[w44,w193,w290,w321,w362,w387,w397],[w193,w247,w321,w356,w362,w387,w397],[w44,w193,w290,w321,w362,w387],[w193,w247,w321,w356,w362,w387],[w42,w290,w321,w362,w387,w397],[w43,w290,w321,w332,w362,w387,w397],[w290,w321,w332,w362,w387,w397],[w43,w290,w316,w321,w362,w387,w397],[w222,w241,w290,w321,w362,w387,w397],[w241,w290,w321,w353,w362,w387,w397],[w290,w321,w353,w362,w387,w397],[w42,w241,w290,w321,w362,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_17 : LevelN true n73_T 6 n73_d6_17 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x958b10d4e0a419,0x1c091d425eb371,0x15c40000001bc65,0x264991fc991c443,0x210871fc7f1e87a,0x80200701b05c17,0x62d8b0818b10c1b,0x62c200501406c1b,0x62db562c1705c1b,0x6d41b06c010058b,0xb58b6d54e06db5,0x314c4eb54e06c1b,0x3241b53856094c6,0x3241705c2d007ae,0x6c1b538c932416,0x70160701b06cc9,0x50140041b00401,0x6c4332416]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_18 : List (List Nat) := [[w89,w241,w290,w321,w362,w387,w397],[w241,w290,w321,w386,w387,w397],[w241,w290,w316,w321,w362,w387],[w247,w290,w316,w321,w386,w387,w397],[w247,w290,w316,w386,w387,w397],[w61,w247,w290,w321,w386,w387,w397],[w61,w247,w290,w386,w387,w397],[w44,w290,w316,w321,w362,w387,w397],[w44,w290,w321,w362,w387,w397],[w247,w316,w321,w356,w362,w387,w397],[w247,w321,w356,w362,w387,w397],[w247,w290,w316,w321,w383,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_18 : LevelN true n73_T 6 n73_d6_18 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x401094c63141c,0x6fc9c273af3282d,0x6fcc671894251bf,0x25094ec494ec1bf,0x9425251bf314c5,0xeb80106c0110c01,0x3105b10faf06c1b,0x942531025313b2,0xb4311204812025,0x1202531bb4eccc6,0xec7b5ec04812025,0x1204812025edfb6,0xee49478cd4ee3b0,0xeec94253b1253ba,0x34494250fc3f094,0x3f157ee498261e3,0x360d82ecbbee494,0x5c1702509427bb9,0x25170775dd25094,0x40105c1706c01,0x1c58b10d4e1c471,0xef7bc2e3b262c71,0xee09926425097bb,0x1fc7f1fc7f1ffbe,0x278bb253bcecc25]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_19 : List (List Nat) := [[w61,w247,w290,w316,w321,w362,w387],[w193,w226,w290,w321,w362,w387],[w45,w193,w290,w321,w362,w387],[w43,w46,w193,w290,w321,w362,w387],[w8,w43,w200,w290,w321,w362,w387],[w247,w290,w315,w321,w323,w362,w387],[w8,w226,w290,w321,w323,w362,w387],[w8,w226,w290,w321,w362,w387],[w8,w247,w290,w321,w323,w386,w387],[w8,w45,w290,w315,w321,w362,w387],[w8,w45,w290,w321,w362,w387],[w8,w43,w290,w315,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_19 : LevelN true n73_T 6 n73_d6_19 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x6fb906d710041b,0x50ad7a4ad3a4e8,0x1bc6553d14050ad,0x451141983d2554f,0x1bc657adec05014,0xfd7a1104100000,0xefd9320dec20c40,0x80206fbf7a002,0x2b7bf2b5e92b402,0x53d1c471142b414,0xf011445114451f6,0xfdf747fc0153c1,0x4717a20c0200802,0x497a5e8020091c,0x1fa]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_20 : List (List Nat) := [[w8,w247,w290,w315,w321,w382,w387],[w8,w247,w290,w315,w321,w386,w387],[w8,w43,w46,w290,w321,w362,w387],[w193,w200,w290,w321,w362,w387,w389],[w9,w43,w193,w290,w321,w362,w387],[w179,w193,w290,w321,w362,w387,w389],[w43,w193,w290,w321,w362,w387,w396],[w43,w138,w193,w290,w321,w362,w387],[w43,w193,w197,w290,w321,w362,w387],[w193,w195,w290,w321,w324,w362,w387],[w11,w172,w193,w290,w321,w362,w387],[w11,w39,w193,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_20 : LevelN true n73_T 6 n73_d6_20 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x7e8837f1fc489fb,0x1000e1019809483,0x94df62c250f002,0x9412048e1100c3,0x3840120c43039b5,0x50e63840911409,0x3b3c2038e73a4e7,0x3a40e39c0e3b8f0,20]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_21 : List (List Nat) := [[w189,w193,w290,w321,w324,w362,w387],[w189,w193,w290,w314,w321,w362,w387],[w11,w193,w290,w321,w347,w362,w387],[w11,w125,w193,w290,w321,w362,w387],[w193,w290,w314,w321,w324,w362,w387],[w11,w170,w290,w321,w324,w362,w387],[w11,w170,w290,w321,w362,w387],[w11,w122,w193,w290,w321,w362,w387],[w11,w122,w290,w321,w324,w362,w387],[w11,w122,w290,w321,w362,w387],[w11,w193,w290,w321,w344,w362,w387],[w108,w193,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_21 : LevelN true n73_T 6 n73_d6_21 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x3a5230497b3a414,0x397b48c0e05012,0x4a7c305000f0c12,0x2c412398e6049ae,0x50e82c4b12c4b1,0x3a0142c7c4053c3,0x600200401398e8,0xd64e80502b0097b,0x4a4144a42b0ac2b,0xa118440100929,0x85e171d47485d23,0x85fc785fc6f1617,0x218863caf27c8]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_22 : List (List Nat) := [[w193,w247,w321,w348,w362,w387,w401],[w123,w193,w247,w321,w362,w387,w401],[w190,w193,w247,w321,w386,w387,w401],[w15,w190,w193,w247,w321,w362,w401],[w30,w190,w193,w247,w321,w387,w401],[w193,w245,w321,w362,w387,w401],[w193,w247,w321,w386,w387,w401,w403],[w62,w193,w247,w321,w362,w387,w403],[w193,w247,w320,w321,w362,w387,w401],[w193,w247,w320,w362,w387,w401],[w63,w193,w247,w321,w362,w387,w401],[w63,w193,w247,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_22 : LevelN true n73_T 6 n73_d6_22 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x3d61a86536f33cb,0x1dbcde221967c9b,0xf3b8a7309df14fa,0x4c61bf47d0867cf,0xf28fec8c76f33c7,0xf4b5cc1c2575dd8,0x19622888c4313d3,0x88bd5f507488465,0x310651942588825,0xf63d7f58faf50c4,0xf64252e0757ccf5,0xf58872113726cf5,0x26499f647688fda,0xf73db0962388e23,0x9623f64651da23,0x26d382649919465,0xf5f5dc213754cf5,0xf7f08f7825893dd,0x5c50b42e24097e0,0x890651962489171,0x5c4651950b89025,0x171]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_23 : List (List Nat) := [[w193,w247,w321,w322,w362,w387,w401],[w193,w247,w319,w321,w362,w387,w401],[w1,w193,w247,w321,w386,w387,w401],[w193,w247,w321,w336,w362,w387,w401],[w171,w193,w247,w321,w362,w387,w401],[w139,w193,w247,w321,w386,w387,w401],[w15,w139,w193,w247,w321,w362,w401],[w139,w193,w247,w321,w362,w387,w406],[w62,w139,w193,w247,w321,w362,w387],[w30,w139,w193,w247,w321,w387,w401],[w15,w193,w247,w321,w386,w401],[w193,w247,w318,w321,w386,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_23 : LevelN true n73_T 6 n73_d6_23 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 1024 6 [0x3d42500fe13d875,0x4dc9b3d4b74dc9b,0xf8cd4f88f51d89a,0x3d7e400d2d8656e,0x7338c3dcf74189b,0xf95248986de389d,0xf9b24cc07689a25,0xf9b90d16263dc25,0x1d876f9c25761d7,0x8acd6fa7e81d876,0xc949d2762d8b62c,0x1da2f8bbea1d876,0x2762b8c630fb3eb,0x76]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_24 : List (List Nat) := [[w193,w247,w321,w386,w387,w401,w406],[w3,w193,w247,w321,w386,w387,w401],[w62,w193,w247,w321,w386,w387,w401],[w193,w247,w321,w378,w387,w401],[w15,w193,w197,w247,w321,w362,w401],[w193,w197,w247,w321,w362,w401],[w15,w188,w193,w247,w321,w362,w401],[w15,w193,w238,w321,w362,w401],[w193,w238,w321,w362,w401],[w15,w193,w247,w321,w364,w401],[w15,w193,w247,w318,w362,w401],[w15,w62,w193,w247,w321,w362,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_24 : LevelN true n73_T 6 n73_d6_24 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 2048 5 [0x3ee4688cd193ed,0x10346afc07d3ef,0x2367e63e9f93f1,0x3f47d68ac4ea33,0x3ce46e8dd1bb99,0x3f77ecfd51bbe3,0x3ed7d88dd1b232,0x2331ea73ce7bf4,0x3f82481d8e79cf,0x14a0ecfedfd3f9,0x1240ec4904d090,0x74248f40923fc,0x9b13667d1c924,0x3fe7faf9d1321d,0x14a80300096bff,0x767f21d83b090,0xc31864c098400,0x768070083b076,0x2547701602076,0x760ecca91da3b,0x2504a0943b076,0x760e901e03074,0x4098101d9a3327,0x2504af4605c0a,0x1302604c061be5,0x7481a1d206074,0x40f0ed0383a025,0x768230403b3e9,0x4148268ec12c12,0x41704a0960b415,0x760ec1d9fd418,0x2431ad00e0c876,0x24548a91121244,0x7645c9183b32c,0x760ec92123825,0x24926104a0d076,0x41b4921d83b076,0x24a0ec1d83b076,0x24c82692c12825,0x22f83c4c60ec1c,0xed07df5a30]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_25 : List (List Nat) := [[w15,w62,w193,w247,w362,w401],[w15,w30,w193,w247,w321,w401],[w193,w247,w321,w346,w362,w387,w401],[w193,w247,w318,w321,w384,w387,w401],[w62,w193,w247,w318,w321,w362,w387],[w193,w247,w318,w321,w362,w387,w406],[w30,w193,w247,w318,w321,w387,w401],[w141,w193,w247,w321,w362,w387,w401],[w193,w194,w247,w321,w362,w387,w401],[w194,w247,w321,w362,w387,w401],[w191,w247,w321,w362,w387,w401],[w193,w244,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_25 : LevelN true n73_T 6 n73_d6_25 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 2048 5 [0x2504a0961024b,0x42204a0960a421,0x42684acc212423,0x24d0ed0a614427,0x25854095f3025,0x24849c93812825,0x2504a095ffa4f,0x2501ff06215825,0x2304608c0ec1d8,0x24745e8c216230,0x42d04a095b0b32,0x11e26d06c4c803,0x30ec9592b255,0x7685f0b83b1d2,0x1d84a10c119a51,0x1242482684b825,0x14c24825ca625b,0x3ee04a96d2d8b7,0x4320ca4b52dc31,0x12d0ca19412a5b,0x25d4b854c3a92d,0x25d866fbc12a5d,0x254ba19432a1a,0x2543486832865,0x744a89792f25e,0x6547697a1a3f0,0x650ca0952f065,0x11da3b]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_26 : List (List Nat) := [[w3,w62,w193,w247,w321,w362,w387],[w62,w212,w247,w321,w362,w387,w401],[w193,w212,w247,w321,w362,w387,w401],[w212,w247,w321,w362,w387,w401],[w62,w169,w247,w321,w362,w387,w401],[w169,w247,w321,w362,w387,w401],[w62,w193,w225,w321,w362,w387,w401],[w193,w225,w321,w362,w387,w401],[w19,w62,w193,w247,w321,w387,w401],[w30,w62,w193,w247,w321,w387,w401],[w193,w247,w321,w327,w387,w401],[w140,w193,w247,w290,w321,w386,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_26 : LevelN true n73_T 6 n73_d6_26 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 2048 5 [0x4351ec8661942e,0x1332710e21bc36,0x17126649184c22,0x42333e2e07a89b,0x1248750e5ef309,0x43b2664cc8f0b8,0x41c2664ce1e3f1,0x43d2164ce12133,0x43f2704e09c43e,0x2601ed10a20c40,0xb80ea1d43ac25,0x2600ea1d53011e,0x41d4c1111f9443,0xf688d11485a60,0x4470071021b0f6,0x39f84e98930c48,0x44a89298931262,0x3f34b09603a262,0x10b4c50793144b,0x2364c298626c4c,0x44f8850e1fa44e,0x23385290d19c48,0xfe88d0fa27236,0x33704a940ec44d,0x2644c8991d0b63,0x2641ea8ce28264,0x45149d13a1842c,0x2674ca9951b251,0x78]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_27 : List (List Nat) := [[w15,w193,w247,w290,w386,w404],[w192,w193,w247,w290,w386,w387,w404],[w140,w193,w247,w290,w386,w387,w404],[w193,w197,w247,w290,w321,w386,w387],[w193,w238,w290,w321,w386,w387],[w15,w193,w197,w247,w290,w386,w387],[w15,w188,w193,w247,w290,w386,w387],[w15,w193,w238,w290,w386,w387],[w107,w193,w290,w321,w362,w387,w404],[w193,w247,w304,w321,w362,w387,w404],[w152,w193,w290,w321,w362,w387,w404],[w152,w193,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_27 : LevelN true n73_T 6 n73_d6_27 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 2048 5 [0x22c0f41e83d452,0x9f13e50534a69,0x10420e40e2a453,0x54028250ed094,0x7a1282843d1da,0x7a8a4f9c8026f,0x1412828e91d347,0x3e94751544a07a,0x23a4e29c11d23a,0x548a45643d13d,0x1418ae1ea2bc56,0x2734542503d141,0x2034748e91d07a,0x8204b14c07000,0x2540715041082,0xe807000,0x414e878037865,0x5e8bd044]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6_28 : List (List Nat) := [[w193,w197,w247,w290,w321,w362,w404],[w193,w197,w238,w290,w321,w362,w387],[w193,w197,w247,w290,w321,w364,w387],[w15,w153,w193,w290,w321,w362,w387],[w153,w193,w290,w321,w362,w387],[w188,w193,w238,w290,w321,w362,w387],[w188,w193,w247,w290,w321,w364,w387],[w193,w238,w290,w321,w364,w387],[w193,w238,w282,w290,w321,w362,w387],[w79,w193,w238,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_28 : LevelN true n73_T 6 n73_d6_28 :=
  levelStep_fast (nl := 472) (nx := n73_x5) (hintWords 2048 5 [0x6208b1493b84a,0x3fa0c7161fc80f,0x45806206831042,0x6811c59,0x3d01202037865,0x310340c41d066,0x6222845018c5a,0x45780004861800,0x1598b6a0031868,0x254748e834068,0x630c618c31825,0x40347409540863,0x6f4e04f51d23a,0x124e29ce03040,0x203a82]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6 : List (List Nat) := ((((n73_d6_0 ++ (n73_d6_1 ++ n73_d6_2)) ++ ((n73_d6_3 ++ n73_d6_4) ++ (n73_d6_5 ++ n73_d6_6))) ++ ((n73_d6_7 ++ (n73_d6_8 ++ n73_d6_9)) ++ ((n73_d6_10 ++ n73_d6_11) ++ (n73_d6_12 ++ n73_d6_13)))) ++ (((n73_d6_14 ++ (n73_d6_15 ++ n73_d6_16)) ++ ((n73_d6_17 ++ n73_d6_18) ++ (n73_d6_19 ++ n73_d6_20))) ++ (((n73_d6_21 ++ n73_d6_22) ++ (n73_d6_23 ++ n73_d6_24)) ++ ((n73_d6_25 ++ n73_d6_26) ++ (n73_d6_27 ++ n73_d6_28)))))
theorem n73_l6 : LevelN true n73_T 6 n73_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n73_l6_0 (LevelN_append n73_l6_1 n73_l6_2)) (LevelN_append (LevelN_append n73_l6_3 n73_l6_4) (LevelN_append n73_l6_5 n73_l6_6))) (LevelN_append (LevelN_append n73_l6_7 (LevelN_append n73_l6_8 n73_l6_9)) (LevelN_append (LevelN_append n73_l6_10 n73_l6_11) (LevelN_append n73_l6_12 n73_l6_13)))) (LevelN_append (LevelN_append (LevelN_append n73_l6_14 (LevelN_append n73_l6_15 n73_l6_16)) (LevelN_append (LevelN_append n73_l6_17 n73_l6_18) (LevelN_append n73_l6_19 n73_l6_20))) (LevelN_append (LevelN_append (LevelN_append n73_l6_21 n73_l6_22) (LevelN_append n73_l6_23 n73_l6_24)) (LevelN_append (LevelN_append n73_l6_25 n73_l6_26) (LevelN_append n73_l6_27 n73_l6_28)))))
def n73_x6 := toC16 n73_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len6 : 346 = n73_d6.length := by decide +kernel
def n73_d7_0 : List (List Nat) := [[w193,w290,w321,w338,w362,w387],[w193,w290,w321,w362,w387,w392],[w121,w151,w290,w321,w362,w387],[w151,w290,w321,w362,w387,w397],[w151,w193,w290,w321,w362,w387,w404],[w15,w151,w193,w290,w321,w362,w387],[w111,w193,w290,w321,w362,w387],[w193,w247,w302,w321,w362,w387],[w193,w247,w290,w321,w362,w387,w395],[w193,w247,w290,w321,w362,w395],[w168,w247,w290,w321,w349,w362,w387],[w168,w247,w290,w321,w362,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_0 : LevelN true n73_T 7 n73_d7_0 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x4c1304c1304c13,0x48120201204812,0x80000805012,0x54140480002008,0x58150541505415,0x4c1604812a1012,0x4c1304c1304c13,0x4c1304c1304c13,0x481304c1304c13,0x54150541504809,0x5a850501405016,0x50160541505415,0x54150582505014,0xa0280a02805415,0x4812048120a028,0xa82a0a82aa1812,0x40109c270a82a,0x4270482704827,0x4000040100400,0xa0280a0280a027,0xa0280a0280a028,0xa0280a0280a028,0xa82a0a8280a028,0x9c270942709c2a,0x94250502509427,0xa82a0a82a0a814,0x9c2a0a82a0a82a,0xdc08a1c1204802,0x48110dc370dc11,0xe0380983801c12,0xc689a202c09838,0x11846118460b28a,0x48140481211846,0x11c4711c4702812,0xb81204a860482e,0x118461184611846,0x118461184611846,0xa2c2e11c4711c47,0x11c470ba8d06a8c,0x1384e1384e11c47,0x4a84048121384e,0x13c4f13c4f04812,0x9c2709c0100427,0x144511445003012,0x144511445114451,0x144511445114451,0x148510445114411,0xa382709c5214852,0xc690a3c2709c27,0x1485214a91a2831,0x98521482614852,0x380e0480209c52,0xec140503b1745d,0x9c27094270ec3b,0xec12050140ec12,0xec3b1785e0ec12,0xec5f17e8ca2c3b,0xec1209c27a3827,0xa4e920ec120ec12,0x17811178111785e,0x9e9409c2717c5f,0x17c2617c2609c10,0xa5845a5412a500f,0x48450481211445,0x4a8a1141a11412,0x34270446719c11,0x1a4691a869a5c26,0x3c0f03a9409826,0x11685050451ac6b,0x1146b1ac2709c45,0x1b06ca341a11445,0x1ac6b1ac6b09c27,0x9c27a50271b06c,0x1c0701c0702412,0x1b86e1b86e1b86e,0x1c0001c0001c6f,0xa60711c0701c070,0x1b86e1c4251bc25,0x4812048071b86e,0x48711c0701c070,0x1b86e1c41204a99,0x1b86e1b86e1b86e,0x1b86e1ba9a1b86e,0x1c0701c29b1c070,0x1c0701c47aa7071,0x1f47d0487d1c070,0x1f0121f07c1f47d,0x1f87e048120487d,0x4a9d0487f1f87e,0x1f47d1f47d1fc12,0x1f47d1f47d1f465,0x1f47d1f47d1f69e,0x1f69f1f47d1f47d,0x1f87e1947c1f07c,0xa86a01947f1f87e,0x1faa31f87e1fea2,0x1fc7aa907f1f87e,0x15c121f87e1f87e,0x488721c5715c12,0x23c1223c1204aa5,0x1848f0488f04825,0x30122540123c01,0x15c57a985721c57,0x15c2523c5715c57,0x94570005700057,0xa9c8f21c8700025,0x21c6d21c8721c87,0x21c6d21c6da8025,0x23ca0282a9282a8,0x1040e10c8f1e825,0x234a0280a028010,0x15c12100a0234a0,0x15c5715c1215c12,0x21c8721c8715c57,0xaa8120485721c87,0x280a00481204812,0x482504812280a0,0x15c5715c5723c12,0x15c5715c5715c87,0x15c5715c5715eab,0x15c2515c5715c57,0x21c8721c8721c87,0x21eac21c8721c87,0x282ad280a021c87,0x1e8a0280a0282ae,0x280a02808f1e825,0x29c1224c120cca0,0x50122a01224c93,0x48a92a8122a6af,0x2b0ab04812aaaa5,0x2ac141e8ab2acab,0xac4ab2acabac014,0x2b2b22b0ac2b0ac,0x2d6b32d47a048b0,0xa6b40507a050b5,0xa4120040100429,0x2e69d2e4122e299,0x2ecba048b82e0b9,0x2ecbc2f0bd2f012,0x23c2523c12240bb,0x1c8be048902408f,0x1c88f1cab51c8bf,0x23cbf1c872adeb6,0xae4bf2fcbf2feb8,0x23ebb35cd7ae8d7,0x487305014]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_1 : List (List Nat) := [[w43,w168,w193,w290,w321,w362,w387],[w11,w168,w193,w290,w321,w362,w387],[w168,w193,w247,w321,w362,w387,w401],[w168,w193,w247,w290,w321,w386,w387],[w168,w193,w247,w290,w386,w387],[w168,w193,w247,w290,w321,w362,w387,w404],[w121,w247,w290,w321,w349,w362,w387],[w247,w290,w321,w349,w362,w387,w397],[w8,w247,w290,w321,w349,w362,w387],[w193,w229,w290,w321,w349,w362,w387],[w193,w229,w290,w321,w362,w387],[w11,w193,w290,w321,w349,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_1 : LevelN true n73_T 7 n73_d7_1 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x481220c0a20c0a,0x1c07374dd01c14,0x20ce202483052bc,0x388e220481a7881,0x394e420ce302883,0x20cc338ce3390e4,0x30cc320c83aaea6,0x20c141e88320481,0x398e439083ad483,0x94e61bebe39abd,0x48b104812398e6,0x1c07050143aceb,0xa7ced398ec024e6,0x28e63b0ec3b4ed,0x3bcef3c0ef398ee,0x948f398903b8ee,0x3b4ed2409023c8f,0x23c8f398e6ac4e6,0x3c8f23c4753bcef,0xa68f21d40300c03,0x3d4f41d49b3cc75,0x1d49026c9b3d0f4,0x2409023c8fa9c8f,0x1d475a80651d475,0xac8753e4f9b02bf,0x23eb823c751d475,0xb08f93e475b048f,0x3f6c4b0c7623cfd,0x1507c1dec53f4fd,0x1405014781e100,0x228542769b1e054,0x1509d2748a22aa3,0x150d64090215101,0x358d615054ab6a8,0x1e854224891e479,0xae45415054152b3,0x224791e4791e454,0x1ec89b088922489,0x150fc1eac63f08c,0x1e0781e07840054,0x228542288a15078,0x26102151052288a,0x15054abaa915054,0x1e4791e47915098,0x22489224891e479,0x415054148c22489,0x3f054152ba150fc,0x1e4791e4791e479,0x1e4791e4791e479,0x224892248922489,0x415054150522489,0x41c6041aa4a700e,0x503b36c9009508,0x500742412052bb,0x489324c312a2c6,0xc4a90000802833,0xd431b1ca92a4b6,0xb20310d47a0d50a,0x4290ab24350d435,0x4387a0483642aca,0x44911b2c311e814,0x6cc0c51306d11,0x441110051300513,0x454b8454b844431,0x24c934491244112,0x4401b462cd04819,0xc4311e910442ce,0x440bb465192ec31,0x240254403107090,0xb4310701d24110,0x481207ca92a490,0x48120489324c1f,0x48a92a6cf36c7a,0x4683c4691b46911,0x4680246802b46d0,0x4791b4791046802,0xb48124751b4411b,0x485214891044121,0x20904411024122,0x2b4142b49124408,0x2b8aeb20310c431,0x480824491b4031,0x246d4b4c0002008,0x2b491b549124491,0x2bad6050ae050ad,0xb5c31450ae2b8ae,0x80200002114,0x244912449124431,0xc4ad022b02b491,0x2b8ae2b8ae2bac8,0xb44adb3031450ae,0x244912449124514,0x24ad0200802091,0x450ae2b8ae2b808,0x245140946f096d8,0x244912449124491,0x24491b649124491,0x2b8aeb68ae2b891,0x2b914b6c14450ae,0x4a012048ae2b8ae,0x96d41bc1405128,0x22dfb7add1bedc,0x39ab1398b42d008,0x4412c4b2c902ac9,0x24b43b0b43b110,0x4b12c3b910440e6,0x9044110240ee]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_2 : List (List Nat) := [[w193,w247,w321,w349,w362,w387,w401],[w193,w247,w290,w321,w349,w386,w387],[w193,w247,w290,w349,w362,w387,w404],[w15,w193,w247,w290,w321,w349,w362,w387],[w15,w193,w247,w290,w349,w362,w387],[w193,w247,w290,w321,w362,w387,w405],[w17,w193,w247,w290,w321,w349,w362,w387],[w17,w193,w247,w290,w321,w362,w387],[w193,w247,w290,w321,w362,w387,w388],[w38,w121,w247,w290,w321,w362,w387],[w38,w247,w290,w321,w362,w387,w397],[w11,w38,w193,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_2 : LevelN true n73_T 7 n73_d7_2 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0xb28f3b2875ac875,0x44110441244350d,0xed9b552eb86e0,0x4bd2f00d2e00d2e,0x44110436e21d4f1,0x4d13426ee4442e3,0xb9510240904409b,0x19465b9c90b9910,0x496e94350d436e8,0xacc7a151394e493,0x4e93a1e9011e854,0x16da0513bb4acd,0x4f09d0153b0153b,0x151004e6e24f09d,0x236ea050a949d00,0xbac143588d4fd3e,0x18142508220ecd6,0xb39101294350c14,0x50120501244110,0x1240e0381450822,0x51014089100880e,0x441455154244144,0x4ac904409005090,0xc4120514624012,0x1e8a94e8bebb008,0xb8c0fb6c1408c7a,0x487a44014522ea,0xbb8bebb5460487a,0x8c4508814526ef,0x521481e94b5294a,0x3ed65282344110,0x5291008c0f08c0f,0x5294ab91105294a,0xf43b2409052148,0x5354d0c4145314c,0x5303d0c43e4401c,0xc43d4403d0503d,0x3d0003d002f0,0x5306d5306d53110,0x5348d0c54e53414,0xc41f0c4665348d,0xb2d2304946022d4,0xc414b9466b5c31,0x94420080244110,0x251982502c41,0x2dc6d1980000066,0x349553c0f1b4b7,0xf4312350f43c8d,0xb2eb42dcb719845,0x440254403143d0f,0x19814198b719910,0x2dcb7b99102dd10,0x43d0f4401443eeb,0x481254d5354812,0x2f8be55154bc412,0x2f801188122f812,0x54d520301210001,0x95522f95205152,0x15200152002f2,0x1b55354ef32f953,0xbd554bd1531b553,0xf40d2f81455154,0x5508d5508d5380f,0x4aaf1e81204895,0x5715c0d83604836,0x1e95d04af10d412,0x1e9515781254150,0x5747abd9515455f,0x582f75747a57560,0x57c7a57d60be160,0x64121e81457d5f,0x64010041900412,0x44c122e162588b8,0x240be2ed16458bb,0x4890048be048be,0x58c1b58d6458c8f,0x590be59163be4be,0xbed65be95054164,0x1e87a2f81b59565,0x48e60496954551,0x48123986fbf012,0x50145a96a04812,0x5acec01ce602409,0x5b0ee020e63b16b,0x240be2f8903b96c,0xbdce6398e65ad6b,0x5b16c2f8be5b16c]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_3 : List (List Nat) := [[w38,w193,w247,w321,w362,w387,w401],[w38,w193,w247,w290,w321,w386,w387],[w38,w193,w247,w290,w386,w387],[w15,w38,w193,w247,w290,w321,w362,w387],[w121,w156,w193,w290,w321,w362,w387],[w156,w193,w290,w321,w362,w387],[w121,w193,w247,w290,w321,w369,w387],[w121,w193,w247,w290,w321,w362,w387,w391],[w193,w247,w290,w321,w362,w387,w391],[w6,w193,w247,w290,w321,w362,w387],[w121,w247,w290,w321,w362,w387,w397],[w8,w121,w247,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_3 : LevelN true n73_T 7 n73_d7_3 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x3c40300cf13c875,0x26d6d5b49b4b875,0x2f8bebccbe1d490,0xbf4751947524090,0x58561be0751d475,0xbf8752f8be2f875,0xc00be586ff5bd6f,0xc0d6158561c0b01,0x15001e05454172,0x275735cc9d40005,0x2353f4f88d4ec54,0x5996635854bd0d6,0x1e8541505415054,0x5d575152fa5d174,0x59966599665d575,0x51705457659aff,0x40078150545c304,0x5cd735cd0040100,0x545515d08d54573,0x15054bd4543608d,0x599755d5755d4d8,0x5d1665996659966,0x5c1745d1515d174,0x5d57015054bec54,0x5d5755d5755d575,0x599755d5755d575,0x599665996659966,0x441745d1745d166,0x54574c14091e812,0xc01771e82303c45,0xc4310000a02b04,0x20c835e1785e178,0xc197a5e5795e579,0xc40a0280a5e831,0xc1c0a029785e00a,0x20c3120d785e308,0x287ac2b090c47a,0x5e0000283102800,0x20d785e1785e178,0x5e40a0000a0000a,0x970b5e9795e579,0x5e1785e17a0946f,0x5e40a20c3120d78,0xc30315e9795e579,0x5e1785e17ac3483,0x5e1785e1785e178,0x5e5795e5785e178,0x5e57a1eb0e5e979,0x5f93a0c5795e579,0x5fd7f5fd7e5f97e,0x40980415051517f,0x5f9810c70f60580,0x150311517f5fd7e,0x61d7fc47100c47a,0xc1844b1c7ac4988,0xa217b0c4db6270f,0x1eb08028300c431,0x112891103b04839,0xc6f6b1d8a62844,0xf40b36cdb094db,0x1103e008db00825,0x110db113131118a,0x94251100011000,0x1b58a1b58a36c00,0xfc7a36d89c518a,0x23589234101000e,0x104420c43110589,0x104310000000041,0xc46d2689a1b715,0x2908e2903123443,0x114440c48d234a4,0x2689a10441a2841,0x2684136c2d1e831,0x36c9a36c411e841,0x1e8a41e89a26b16,0x401004ba2e8db,0x348d22e30c2e831,0x354312ec29048b8,0x240bb2ecd5354bd,0x240db0b42536c31,0x36c2d0703124090,0xc5d7c6317c4a490,0x5f3180c57c36d7c,0x6318cc64db6317c,0x36f1b63b1a6318c,0x50310c4db36f1c,0x4b1d440120c031,0x641900c03004830,0x5f0120481205012,0xc24020080264591,0x479926491ec3591,0x65594c412264c12,0x36c904892265194,0xc799164991240db,0x6531f648db36d91,0x36cdb]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_4 : List (List Nat) := [[w43,w121,w193,w290,w321,w362,w387],[w11,w121,w193,w290,w321,w362,w387],[w121,w193,w247,w321,w362,w387,w401],[w121,w193,w247,w290,w321,w386,w387],[w121,w193,w247,w290,w321,w362,w387,w404],[w121,w193,w247,w290,w362,w387,w404],[w15,w121,w193,w247,w290,w362,w387],[w8,w247,w290,w321,w362,w397],[w43,w193,w290,w321,w362,w387,w397],[w193,w241,w290,w321,w362,w387,w397],[w193,w241,w290,w321,w362,w387],[w193,w247,w321,w362,w397,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_4 : LevelN true n73_T 7 n73_d7_4 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x4812050071e807,0x280a65d9704814,0x664e20207a05320,0x668e301c8338999,0x30c7ac4cc338d9a,0x1e8831e88366599,0x6699a66599c7b17,0xc8f22c846f1e814,0x482bc9025c206f,0x519c670120ac12,0x3b008b240a02814,0x3b807398ec6759d,0x36cdb240ee6799e,0x39ac93999d67490,0xb28db36cdb36ef7,0x1d4f300c033cd2e,0x3ecf53ef1126cf2,0x2409036c9b26cfb,0xc9490c58db490db,0x1d5a06832619465,0xc64db492f81d6ca,0x681a0ca32736cdb,0x36c7636cdb68f29,0x6932b68da368f2a,0x14054053b1e97d,0x1509d695a527501,0x3588c2307a1e078,0x6998761cd61eb14,0xc687a1507a151a6,0xcb102621a6ca71f,0x2410841f0e0387a,0xc6c140528b23c7a,0x500a0503904831,0x124141e8db60f2c,0x69f0a0380e03860,0x4110441d04c49a7,0x23f2d2404a240db,0x6a0390e68c0e43b,0x36cdbc70db129a8,0x6a0390501205012,0x6a0db0503936c39,0x499836c901e84c,0x130121e87a04890,0x1e8391e9a91e87a,0x1e80f03c0f52c23,0x6a9ab6a87a4c932,0x1149036c7a241aa,0x4c93252d4ba354b,0x36d4b4c94b36cdb,0x6b1324cb2a36d32,0x6b5ac6b1ac6b012,0x49ad6b5ad6b5ad,0x6bc1204812cb812,0x4026c1af6bdaf,0x6c1b16c1b06c1b0,0x6c32f6c1b06c1b0,0x95b06c1b06c1b0,0x6c5b16c1b06c1b0,0x6c5b16c5b16c5b1,0x6c9b26c5b16c5b1,0xc4256c9b26cb30,0x6c9b26c9b209431,0xcc81bcc4120481b,0x4016d1b404812,0xcd014ccc6f30cc3,0x300c0cdf36cd46f,0xc5c1b06eb5300c0,0x30cc3308c2308c2,0x30c0c30f2f30c83,0x300e2300e2300c0,0x507a0507a30c1b,0x20c02308e3308e3,0x4010040100401,0x310c4310c409c01,0x318c60c6f90c6b6,0x9cc809c27318c6,0x310c409c2709c25,0x40109c01ccf38,0x310c4ce42731000,0x31b3a310c4310c4,0xcf0310c73b09c25,0x32027318c6318c6,0x10040100001,0x310c4310c409c01,0x32031adcc8310c4,0x318c6318c6c6031,0x9c0100427318c6,0x310c4310c409c27,0x1bc14cf46f310c4,0x318c6318c6cf814,0x40209c0100401,0x310c4310c4310c4,0x9cc4310c4310c4,0x318c4310c43133f,0x9cc6318c6d00c6,0x318c63182709c27,0x31cc731cc731cc6,0x49075492b81d4c7,0x34cd334cd334f19,0xd047524097240d3,0x31cc7d09241d4b8,0x31cc731cc731cc7,0x25896cff3925896,0x31cc731c9625896,0x34cd3d0cd334cc7,0xc592449345d10d3,0x7534809425d1f46,0x34dd426dd47509b,0x2e34934cd334cd3,0x6d2e0752e06d]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_5 : List (List Nat) := [[w193,w247,w290,w321,w386,w387,w397],[w193,w247,w290,w321,w362,w397,w404],[w193,w247,w290,w316,w321,w362,w387,w397],[w193,w247,w290,w316,w321,w362,w387],[w61,w193,w247,w290,w321,w362,w387,w397],[w61,w193,w247,w290,w321,w362,w387],[w43,w290,w321,w362,w387,w397],[w241,w290,w321,w362,w387,w397],[w247,w290,w321,w386,w387,w397],[w247,w290,w321,w362,w397,w404],[w247,w290,w316,w321,w362,w387,w397],[w61,w247,w290,w321,w362,w387,w397]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_5 : LevelN true n73_T 7 n73_d7_5 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x350d42709c2709c,0xb36baae454350d4,0x2f4bdc6afbbe854,0x35854358d62f4bd,0xce89c359d935b30,0x149c0149c01740,0x274d435343358d4,0xd28bb718d4274d4,0xd307a358d6d2cd6,0xd3f4e0507a0534d,0x15140238bd238bd,0x368da36a8e3683b,0xaedde779de778da,0xc6c4a06ece06c4a,0x14d8f63d8f63f1c,0x6c1206c2504890,0x368da778da09412,0x369df094da06cda,0xd29de779de7781b,0x947a63d8fd2d8f,0x9412240560947a,0xa443a3c7a04857,0x94310c49006490,0x2e35110f3bd4001,0x53856048bb2f744,0x10c210c4310974c,0x1c992644310e90,0x1687a0241d23c1d,0x23c430c47a1e831,0x430004326443,0x1e843003521e843,0xd4c7a2646d23c43,0x264992646d2646d,0xc4992674523c99,0x2788e2787a23441,0x15c7a0348d2349e,0x2787a0408f10057,0x23c8f1e89e27b4d,0xccc29240900648f,0x53a9110c1215801,0xd194ecf0250c431,0x2f8090c4310974e,0x5007051e04a529,0x538000514e,0xc46d5c5711b54e,0x408d55d572343d,0x5c54e12c0d25552,0x55c140c43105171,0x53971538be53957,0x2f9715c4be53814,0x55d57d3d5705171,0x6d1b46d1b42f8be,0x78401004016d1b4,0x30cc330de1785e1,0x62f5406cc330cc3,0x300c030356d541b,0x300c0300c0300c0,0x300c0300c0300c0,0x308c2308c0300c0,0xd5cc330cc330cc2,0x308c23081b62c1b,0x30cc2308c2308c2,0x310c4310c4cbc02,0xd6f5ad6758310c4,0x318c6318c6d7354,0x42709c0100401,0x310c43100100401,0x310c4310c4310c4,0x310c431027310c4,0x310c4310c4310c4,0x318c6d74c6318c4,0x9c270942709cc6,0x94310c75e09427,0x318c6318c631825,0x9cc6318c6318c6,0x2709c2709c09427,0x715c52709c2709c,0x2709c2709c715c5,0x2709c2709cd749c,0x789e2350d4350d4,0x350d6350d4789e2,0x350d4350d4350d4,0x358d6358bb718bb,0x25360d7cd6358d6,0x2f4bd2f762d8494,0x358bd2f4bd2f4bd,0x368da368dacc140,0x368da368da369de,0x368da368da368da,0x77ddf77ddf095df,0x779de368da368da,0x779de779de779de,0x791e4791e4779de,0x779de779de779de,0x63d8f63d8f63d8f,0x941b0941b09425,0x795e57949015890,0x958f63d8f63de5,0x10c250481b06c25,0x10c0110c0110c99,0x10f5710c01d9363,0x10c43d782510c8f,0x264b8d9b65264b8,0x23c9926499264b8,0xb4312649926499,0x2789e2f49ed9cbb,0x948f095e62ecbb,0x53b681585623c8f,0x949e27b6027b5f,0xc42523c8f0948f,0x5381b0948fda031,0x538010054e00754,0x70312e1715c4b8,0x158be2ed5755cbb,0x798122f81b2f856,0x6d4e5c54e10f68,0x5c571538252f94e,0x5c5715c5712f971,0x6d5755f6255f61,0xc7682f8be094be,0x94be55d570c425]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_6 : List (List Nat) := [[w193,w247,w290,w321,w323,w362,w387],[w193,w247,w290,w315,w321,w362,w387],[w8,w43,w193,w290,w321,w362,w387],[w8,w193,w247,w290,w321,w386,w387],[w8,w247,w290,w321,w323,w362,w387],[w8,w247,w290,w315,w321,w362,w387],[w8,w43,w290,w321,w362,w387],[w8,w247,w290,w321,w386,w387],[w43,w193,w200,w290,w321,w362,w387],[w43,w179,w193,w290,w321,w362,w387],[w43,w193,w290,w321,w362,w387,w389],[w193,w290,w321,w362,w387,w389]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_6 : LevelN true n73_T 7 n73_d7_6 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x481279de753c12,0x20e8440e805012,0x49e87a014028e9,0x79d4f4414fcb910,0x3690514f0514f,0x4414f0014f0014f,0x79d1079c6d79c6d,0x441107a01404895,0xf40d235e87a08d,0xfc120fc1204066,0x1e8087adea7a83f,0x1e812029ec36dec,0x7a83f0fcdb04812,0x1e83f0003f0003f,0x36c3f1e83f0036a,0x7a8db7a86d7a86d,0x239ed1e88d10012,0x1100d2348d7b5ed,0x36cdb7b47a04041,0x20c12dac1220c12,0x7b8e202cc31bc12,0x1e88305083389ee,0x48338def7bce3,0x20c3cdb01204883,0x8027c1f004812,0x7c1f07c1f030cc3,0x7c5f1c78830f083,0xcbcc320cc37c5f1,0x15407c8d630cc3,0x275f37cc9d50005,0x150540505415054,0x6548e239951e854,0x47d1f47d1f27054,0x150547d1f47d1f4,0xc7c5415054b4854,0x150d66559565595,0x7d0d6358d6cc0d6,0x65595358d6489f5,0x481279de753c12,0x7a1e8db43fdb412,0x53de753f2e44012,0x53c02dbf6e53c3c,0x4791053c0253c02,0x7d9e7441e7479e7,0x48910441e8dc012,0x441107e1227a1e8,0xfc3f0483f049f9,0xdb412db54f7a9ea,0x7a83f36c1204812,0xdc43f0083f0083f,0x36c3fdcc3f00b72,0x7a8db7a91e7a91e,0x655eddd1227e812,0x36df8489227b5ed,0x36cdb7b7757e4db,0xf01220f7604883,0xf0837b9ee7b9ee,0x7bdef7bdefdcc83,0x7c1f07c001cbcc3,0x802009f07c1f0,0x30cc37c5f17c5f1,0x7c1f030cc330cc3,0x7c1f07c1f07c1f0,0x7c5f17c1f07c1f0,0x30cc330cc37c5f1,0x501407c5f17c5f1,0x7cdf37cdf350140,0xdd4541537015054,0xcc0d66559565595,0x47d1f47d1f47c9c,0x47d1f47d1f47d1f,0x7d11f47d1f47d1f,0x7d1f47d1f47d1f4,0x7d1f4359f47d1f4,0x358d6489f5489f4,0x65595358d6358d6,0x20c6f6559565595,0x1c8301c831bc14,0x53770280a7f5fd,0x50147f5fd1bc08,0x389fd7f4e2db331,0x7f8e30280000007,0x30f78cd0c338dfe,0x20c120488320c0a,0x7fdff7fdff20c6f,0x802008020001c07,0x24836d414de5b5,0x7389ff7fce2,0x3960020ce302800,0xde8c338ce380200,0x20c147fdff30c83,0xde414ddc1420f32,0x3c0f378de378de,0x30ce0380e03800f,0x34c3050c31bcc3,0x20f3420cc330cc3,0x388de388de37b7b,0x3c00034c3050de,0x38e038ce038c00,0xaf0de378de3786f,0x380e03832005014,0x30cc330cc330ce0,0x482509412094c3,0x378de378de37825,0x378de378de378de,0x378de378de378de,0x380e0380de378de,0x30c0f050c330ce0,0x3c0f0000f30cc3,0x380e0380e038000,0x500e30ce0380e0]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_7 : List (List Nat) := [[w0,w193,w290,w321,w362,w387],[w15,w43,w193,w290,w321,w362,w387],[w11,w193,w195,w290,w321,w362,w387],[w11,w189,w193,w290,w321,w362,w387],[w11,w193,w290,w321,w324,w362,w387],[w193,w290,w321,w324,w362,w387],[w11,w193,w290,w314,w321,w362,w387],[w190,w193,w247,w321,w362,w387,w401],[w193,w247,w321,w362,w387,w401,w403],[w1,w193,w247,w321,w362,w387,w401],[w139,w193,w247,w321,w362,w387,w401],[w193,w247,w321,w386,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_7 : LevelN true n73_T 7 n73_d7_7 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0x48141bc140486f,0x806018060180601,0x80a028081005014,0x8060103c1430e02,0x50140501480601,0x30cc380a0280a02,0x8060130cc330cc3,0x806018060180601,0x80a028060180601,0x30cc3038c380a02,0x360380a0280a02,0x388831eb7c20c0d,0x38c0d30ce281204,0x38e05814e58147a,0x818451140e1e8e3,0x30c0f03c0f03e06,0x81a0630cc31e814,0x1e8c381e0781a06,0x3986f3986f30cc3,0xdf6088200b3980b,0x8246f0040c03025,0xdf8ec822083b209,0x82a0a3bb24dfedc,0x300c0000002cee,0x1bce604812398e6,0x960b82e0b82ce6,0x8320c8338109780,0x3b0023980b02e0c,0x39b82398ec82e0b,0x2cee8320c3bb83,0x94501400c00000,0x8360d837800977d,0x50141bc251be0d,0x83a0e83b8403784,0xe1b85398100420e,0x80f89e238739adc,0x3a0d3b20d3b203,0x83a0e3ba0380c6f,0x8341000000034ee,0x50140520d8360d,0x50120501205014,0x83a0e0501404814,0x80e0380e0383a0e,0x8360d8360d80e03,0x8360d8360d8360d,0x8360d8360d8360d,0x83814038148360d,0x80e0380e0e83a0e,0x83a0e8381080e03,0x100001080e0e,0x960e83a0e83810,0x43840421284b81,0x340d0946fe106f,0x84e13c90e6e28e6,0x3c6f848ec848ec,0xd3ba14850ee,0x8547584e1304000,0x1d40300c0385a16,0xe3475e3075e2e16,0x8761c26e1b86c9b,0x25c978786d1b46d,0x1d6e085a1687c75,0x1d61e87b4187875,0xe3a16858751d465,0x86e1b86f8f87a1b,0x68727b061d87790,0x1d620880b82e1a1,0x8846587c651d465,0x88403e446588621,0x881a1e480388403,0xe5465e539319425,0x687971979619465,0x26da126c65685a1,0x2e0f5195a126da1,0x1d61547865478b8,0x8540300e1585875,0x1d49be6475e6075,0x26c9b689a23d5a2,0x1d6211d4b82e075,0x479c71d5a268b28,0x854651d4751d5c7,0x6882571da2e6a15,0x1951e47865689a2,0xc961f00c0387e21,0x8962526f9cba39b,0x8986d25c978989b,0x87e161d61c1b46d,0xd0a27492feb861f,0x194751947589a27,0xe7a278979d87e1f,0xe862589625e839f,0x3e8fa3e8fa89a26,0x3d4f5ca6ffb8ac2,0x35b43358d63d4f5,0xe4b8e358d6358d6,0x3e8fa3e8fae779a,0x3e8fa8a2288a228,0x3e8fa3e8fa3e8fa,0x3589b8a49b3e8fa,0xe8cd6e88d6358d6,0x3d4f53d7a6e97a4,0x3d7a73d4f53d4f5,0x27638274f53d4f5]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_8 : List (List Nat) := [[w15,w193,w247,w321,w362,w401],[w193,w247,w318,w321,w362,w387,w401],[w193,w247,w321,w362,w387,w401,w406],[w3,w193,w247,w321,w362,w387,w401],[w62,w193,w247,w321,w362,w387,w401],[w30,w193,w247,w321,w387,w401],[w193,w247,w290,w321,w386,w387,w404],[w193,w247,w290,w386,w387,w404],[w15,w193,w247,w290,w321,w386,w387],[w15,w193,w247,w290,w386,w387],[w192,w193,w247,w290,w321,w362,w387,w404],[w140,w193,w247,w290,w321,w362,w387,w404]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_8 : LevelN true n73_T 7 n73_d7_8 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0xeab161dba9ea076,0x4c1304c1304c130,0x4dc90243ac4c3ab,0x90a42eb64226e42,0x946d8649b26e42,0x4c5314c46d86619,0x1db00b92e31d931,0xe3e2f8be2f8bf2a,0x4c5314c79e09425,0x4c5314c5314c531,0xe8a2f8bd314c531,0x97ae1da2f8be2f,0x8be2f8bfb0ebe19,0x1d7b21d7b18be2f,0x94a52d1f01b0f25,0x94c0394c0394e52,0x26e541965394e53,0x26e358d4f58d7b3,0x7486d4dd377489b,0xe8e58ed2571b46d,0x1da5274a358d635,0xed065197b5eba52,0x749d2eda358d635,0xe7c6592e4b92c25,0x96659edc7519475,0xe5900e5996a5a,0x197b50964b93ba4,0x93a4e1965819465,0x9389b9389b1964e,0x419063d4659389b,0x1d4659521919619,0x1d465197b9ee065,0xc0300e54953ba,0x26e53197bb95065,0x26e318c4f58c465,0x96465419061949b,0x9525497e5f97c25,0x194658665f8c7a5,0x196318c631197bc,0xeffbeef47586619,0x96258f0475f02e8,0xf0e58f080300c03,0x9309b26e4c96465,0x74e5726cf5933c4,0x4dd3798c6d1b46d,0x98f48c0ac494fb4,0x96258e839398e63,0x933a69625896258,0x98faf98e639324c,0x93065ef065ed3b0,0x3d5d374fc59324c,0x3f8f53d4f53d4f5,0x3d4f53f8fe3f8fe,0x760f53d4f5f18f5,0x26c9b26dd8761d8,0x3f8fe3f8fe9989b,0x3fcffcaf03ba6c5,0x3fcff3fcff3ff49,0x3f8fee846519790,0x3f8fe3f8fe3f8fe,0x3f8fe3f8fe3f8fe,0x3ffb13fcff3fcff,0x761d8f1465197b6,0xd2b2c05014b19d8,0x15014150d6358d6,0x27c9f27c9f27fc7,0x40d0340c0527c05,0x275032750335903,0x1e8d6359089a103,0x41cd69a8d6f20d6,0x5066c2366b23507,0x40c9f27c9f27c7a,0x41d0741d0340d03,0x358d6d2cd635907,0x5054f24d6358d6,0x27c9f27fca15014,0x27e6d9b66d9b49f,0x27c9f27c9f27c9f,0x40e6e9ba6e9b89f,0x40d0340d0340d03,0x41d074210741d03,0x235084208d42107,0xf2c54f214135907,0x1405505411507a,0x8d09df31411e805,0x56a2c9c8d627634,0xc12ea1e89f1e95a,0x4f53d4f4d63587a,0x91a4691a469193d,0x56e7091a46e88d6,0x358d6f20d61e8d6,0x153ce1ebcd1507a,0xf3d415054150541,0x8b1ab8d2348d234,0x4f53d27fc83595a,0x91a4691a464f53d,0x358d66adab6adab,0x4f53d358d6358d6,0x4f53d4f53d4f53d,0x91a464f53d4f53d,0x91a4691a4691a46,0xf400e6ad5b6adab,0x421071809041bd1,0x94140ec3e14c25,0xf24141846104814,0x1e85324060f480e,0x503109414a4861,0xf28140f83e]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7_9 : List (List Nat) := [[w140,w193,w247,w290,w321,w362,w387],[w15,w193,w247,w290,w321,w362,w404],[w15,w193,w197,w247,w290,w321,w362,w387],[w193,w197,w247,w290,w321,w362,w387],[w15,w188,w193,w247,w290,w321,w362,w387],[w15,w193,w238,w290,w321,w362,w387],[w193,w238,w290,w321,w362,w387],[w15,w193,w247,w290,w321,w364,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l7_9 : LevelN true n73_T 7 n73_d7_9 :=
  levelStep_fast (nl := 346) (nx := n73_x6) (hintWords 1024 6 [0xf83e0f431,0x9d46df4c3e0c400,0x1de09d00a1b675,0x1100c236769d88d,0xfa930f83b02c41,0x36c140c6759d43e,0xf8140fa750f8db,0xf5276f1e7536cdb,0x1ea792407a9e07a,0x9ee940000e03e7a,0x9ee7b9f27b1e814,0x9f0149ee7b1ea7b,0xf227d1ea7c9f27c,0xc47a2427e9f67d,0xf527ff5bd510862,0x1089008c0ff5c7a,0x108450c441f37a8,0x9fe7f0c47a4b52d,0x3d81083144110,0x4b46d1080000042,0x16809020e11b52d,0xf40b2367f9fc8d,0xdf0424b44203066,0x4b7a94412d44042,0x10910f527ff2d2d,0x567daf64621e812,0x1887a2402303c45,0xf647af547af3baa,0x8ee3b8ec0003c0f,0x9c47a9c4c330e3b,0x1ea719c6719c7db,0x30c7abb445114c3,0x3c0f03e3b8ecc3,0x8ee3b30c0f03c0f,0x1ea3b8efab30e3b,0x1e8c39c671f3e71,0xf77dc0486f30cc3,0x8ee3b8ee3b1bc12,0x9c6711eb05bb07a,0x30cc330cc39c671,0x8ee3b8ee3b30cc3,0xf03cc38ee3b,0x9c67103c0f0000f,0x30c0f03c0f9c671,0x8ee3b8ee3b03c0e,0x8ee3b8ee3b8ee3b,0x8ee3b8efac30e3b,0x9c671f32719c63b,0x9c4c303cc330e71,0x1ebd61ea719c671,0x18c6318c6318fda,0x91645917db18c7a,0x1915b1928335a45,0x1eaef18e9741c7a,0x18c6391463358d6,0x914d618c631e863,0x91645eb4d691645,0x35a706ad3d56d3d,0xd63587a]) n73_cfg n73_l6 n73_len6 rfl (by decide +kernel)
def n73_d7 : List (List Nat) := (((n73_d7_0 ++ n73_d7_1) ++ (n73_d7_2 ++ (n73_d7_3 ++ n73_d7_4))) ++ ((n73_d7_5 ++ n73_d7_6) ++ (n73_d7_7 ++ (n73_d7_8 ++ n73_d7_9))))
theorem n73_l7 : LevelN true n73_T 7 n73_d7 := (LevelN_append (LevelN_append (LevelN_append n73_l7_0 n73_l7_1) (LevelN_append n73_l7_2 (LevelN_append n73_l7_3 n73_l7_4))) (LevelN_append (LevelN_append n73_l7_5 n73_l7_6) (LevelN_append n73_l7_7 (LevelN_append n73_l7_8 n73_l7_9))))
def n73_x7 := toC16 n73_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len7 : 116 = n73_d7.length := by decide +kernel
def n73_d8_0 : List (List Nat) := [[w151,w193,w290,w321,w362,w387],[w168,w193,w247,w290,w321,w362,w387],[w193,w247,w290,w321,w349,w362,w387],[w38,w193,w247,w290,w321,w362,w387],[w121,w193,w247,w290,w321,w362,w387],[w193,w247,w290,w321,w362,w387,w397],[w247,w290,w321,w362,w387,w397],[w8,w193,w247,w290,w321,w362,w387],[w8,w247,w290,w321,w362,w387],[w43,w193,w290,w321,w362,w387],[w11,w193,w290,w321,w362,w387],[w193,w247,w321,w362,w387,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l8_0 : LevelN true n73_T 8 n73_d8_0 :=
  levelStep_fast (nl := 116) (nx := n73_x7) (hintWords 1024 6 [0x44110440000000,0xa10120481104411,0x98260981204812,0x4812a141209c26,0x44110441104427,0x48120481204811,0x98260982609a86,0x4812a1c1209c26,0x44110441104427,0x44110441104411,0x9c260982609811,0x982609827a2688,0x1c070241204826,0x70000001c07,0x1b47ca280704807,0x1f07ca2c7c0487c,0x48121b46d1f07c,0x230122308d2300a,0x2348c2308c2308e,0xa30120489023c8d,0x2401223c1204a8d,0x1c1201c1201c90,0x1f07c01c0701c07,0x48121f07c1f07c,0x230120481204a8e,0xa3c1223c8c2308c,0x1c0701c8f04812,0x1c0701c071f007,0x1c0701c07a4007,0xa440701c0701c07,0x1f07c1f07c1f007,0xa487c1f07c1f07c,0xa4c8c2307c1f07c,0x2308c2308ca508c,0x2308c23c7aa548f,0x2008048082308c,0x24c9324c9302008,0x4a8e0481224c93,0xa580a0c6960c412,0x2a4a92a4a92a4a9,0x4429804a970c510,0x20930200802008,0x20140200802008,0x8a6a9902008,0x80000802008,0x20080200802008,0x24c930229b02008,0x24c931b49324c93,0x24c9324c931b493,0x24e9c24c9324c93,0x2a4120241224c93,0x440a92a4a9a74a9,0x2a510a829fa7814,0x2a4a92a4a92a48d,0xa8aa10c4904408d,0x2a4a92a490442a3,0x480901c12048a9,0x24090000904809,0x1b5500240900000,0x1b5505415054150,0x5448d5440804812,0x2f88d5455154551,0x2f81204aa404890,0x24090241202490,0x541505415054009,0x48120481204950,0x5455154551a9412,0x4aa6048be54551,0x2409024092f812,0x24090240902550,0x24090240902414,0x26a70240902409,0x541505415054150,0x542a85415054150,0x546a95455154150,0x2f95154551546aa,0x54551544beaac14,0x280a022960c551,0xa000000280a,0x1b57dab40aab00a,0x1b57d5f57d5f57d,0x4088d4080704812,0x409024088e40aae,0xabc9036c8d23502,0x289036eb10c6b0,0x280a02a8602812,0x5f57d5f57d0280a,0xa5831048125f57d,0x4090240aa504812,0xacc12ac83136d02,0x5f40a0280a028db,0xad00a0280a0280a,0x280a0280a0280a,0x5f40aad40a0280a,0x5f57d5f57d5f57d,0x5f57dad97d5f57d,0x40902add024097d,0xae87aae6b836d02,0x50240902408db,0x4010068700412,0x2e0010040100401,0x2e0b82e0b82e0b8,0x4a970c68f048b8,0x2ecbb2eeb20c6a6,0x240bb2ecbb2ecbb,0xaec900489024090,0x4900309024090,0x4012e00100401,0x401af00100401,0x4010040100401,0xaf4010040124001,0x40100400006be,0x2e0b82e00000400,0x2e0b82e0b82e0b8,0x2e0b8afc902e0b8,0x2e0b81b4b82e0b8,0x2ecbb2e0b81b4b8,0x240902ecbb2eec0,0xb0ec224090242c1,0xb16c4ac431a8431,0x234bb2ecbb2ecbb,0x2ecbb234bb2ecbb,0x4010041200890,0x401004012e001,0x40100401b1801,0x240010040100401,0x401006c700401,0x2e0b82e0b82e001,0x2e0b82e0b82e0b8,0x2e0b82e0b82e090,0xb20bb2ecb82e0b8,0xb2490240bb2ecbb,0x9425b289024090,0x2ecbb2ecbb2eecb,0xaec02240bb2ecbb,0x8120080b24090,0x20080000812,0x4786d4780200800,0x486d4791e4791e,0x481204acc04812,0x489224888d48acd,0x4122408d48922,0x8020480204802,0x8020080200802,0x4791e4791e4791e,0xa6012048124791e,0x48922acc1204812,0x489224892248922,0xaec900489024090,0x8020089024090,0x8020080247802,0x80200802b3802,0x240020080200802,0x4791e4791e47802,0x2411e4791e4791e,0xb3d224891e4791e,0x240902412248922,0x9224892248890,0x478020080200812,0x4ad00491e4791e,0x241224892248ad1,0x80200802006bb,0x802008020091e,0x8020080200ad2,0x8900080200802,0x4791e4791e4791e,0x478904791e4791e,0x48ad3489224791e,0x240902409048922,0x48144892248922,0x388e204ad5052d4,0x388e2388e2,0x30ce338ce338c00,0x388c3b6014b5ed6,0x5014a40e2388e2,0x30ce338ce338eb4,0x388c3b4aceb1abc,0x388e2388e2388e2,0x38ce2388e2388e2,0xb641430ce338ce3,0x94e338ce338cc3,0x3b012b6c25b6812,0x94ec3b0ec3b0ec,0x3badeb6025b76dc,0xee3b8ee,0xa6e913b0ec3b0ec,0x3b8ee3b8eead6a7,0x240902409024090,0x3b0ec3b0ec3b0ec,0x3b0ec3b0ec3b0ec,0x240903b8ee3b8ee,0x3b8ee3b8ee24090,0xa729200c0300c03,0x26c9b26c9badaa8,0x24090242bf24090,0xb8ae1b82df24090,0xc0300c0300c03,0xc0300c0300c03,0xc0300c0300c03,0x26c9b26ee326c9b,0x242e42409024090,0x26c9bba2e7b9ae5,0x26c9b26c9b26c9b,0x106dba49b26c9b,0x6d]) n73_cfg n73_l7 n73_len7 rfl (by decide +kernel)
def n73_d8_1 : List (List Nat) := [[w193,w247,w290,w321,w386,w387],[w193,w247,w290,w321,w362,w387,w404],[w15,w193,w247,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l8_1 : LevelN true n73_T 8 n73_d8_1 :=
  levelStep_fast (nl := 116) (nx := n73_x7) (hintWords 1024 6 [0x2749d0140501405,0xaa69da52932749d,0x2388e2388eadeaa,0x35ad3b3ec8b00d6,0x14050140501405,0x14050140501405,0x2749d0140501405,0x2749d2749d2749d,0x2749d276e32749d,0xbaeea3588d0188d,0x2388e238d6bb6ec,0x380e03a880388e,0xa5506419064180e,0x422b9ae014a7814,0xb04902410842108,0x2409024090b2490,0x4814a841404aee,0x380e0380ebc2ef,0x380e0380e03906,0x380e038140380e,0x380e0380e0380e,0x380e0380e2400e,0x500e0380003800,0x419064180003ad8,0x419064190641906,0x419062410641906,0x419064186d41906,0xba908421064186d,0x4210842108bad08,0x242f12409024090,0x421082401024090,0x421082350842108,0x3c904210823508,0x1eaf3bc8121eaf1,0x3c0f03c12bd2b1,0x3c0003c000000f,0x8646d866f603ef5,0x2406d8661986619,0xbdd5b2355b03490,0x56d5b56d5b2395b,0x3c0ebc4902348d,0x8640f03c0f03e89,0xa829f1ea1986619,0x56d5b56eba1eaab,0x24090240902415b,0x8640f03c0f03c90,0x3c0f03c0f03c0f,0x3c0f03c0fb640f,0x3c0f03c0f03c0f,0x866198661903c90,0x866198661986619,0x866e42421986619,0xbb15b56e1986619,0x56d5b56d5bbb55b,0x24090bc49024090,0x15b56d5b56c90]) n73_cfg n73_l7 n73_len7 rfl (by decide +kernel)
def n73_d8 : List (List Nat) := (n73_d8_0 ++ n73_d8_1)
theorem n73_l8 : LevelN true n73_T 8 n73_d8 := (LevelN_append n73_l8_0 n73_l8_1)
def n73_x8 := toC16 n73_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len8 : 15 = n73_d8.length := by decide +kernel
def n73_d9_0 : List (List Nat) := [[w193,w247,w290,w321,w362,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l9_0 : LevelN true n73_T 9 n73_d9_0 :=
  levelStep_fast (nl := 15) (nx := n73_x8) (hintWords 1024 6 [0xa1000,0xa1a851b46d1b46d,0x2348d2348da2287,0x2428ca2e8aa2490,0x6d0000000000,0x28d0000000000,0,0x1b46d0028e00000,0x1b46d1b46d1b46d,0x1b46d1b68f1b46d,0x2348d236902348d,0x2348d24292a4490,0x2348d]) n73_cfg n73_l8 n73_len8 rfl (by decide +kernel)
def n73_d9 : List (List Nat) := n73_d9_0
theorem n73_l9 : LevelN true n73_T 9 n73_d9 := n73_l9_0
def n73_x9 := toC16 n73_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len9 : 1 = n73_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 10 :=
  lowSearch n73_B n73_l9 (by decide +kernel)


def raw : Nat := 1296773910762115080
def wit : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [11]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n73_T) (V := 12) (p0 := 3) (p1 := 7) (p2 := 23) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n73_B n73_L h hlt

end PEqualNP.Outside.V_meta_127528__k12

theorem PEqualNP.Outside.V_meta_127528__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296773910762115080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296773910762115080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127528__k12.upper, PEqualNP.Outside.V_meta_127528__k12.lower⟩
