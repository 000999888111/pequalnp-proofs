import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127791__k13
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


def w0 : Nat := 0x30303030

def w1 : Nat := 0x33003300

def w2 : Nat := 0x33032202

def w3 : Nat := 0xaaaaaaaa

def w4 : Nat := 0xcccccccc

def w5 : Nat := 0xccccfcfc

def w6 : Nat := 0xf0f0f0f0

def w7 : Nat := 0xfcccfccc

def w8 : Nat := 0xfcfcfcfc

def w9 : Nat := 0xff00ff00

def w10 : Nat := 0xff0faa0a

def w11 : Nat := 0xffffcccc

def w12 : Nat := 0xfffff0f0

def w13 : Nat := 0xaa0a0000aa0a

def w14 : Nat := 0xaaaa0000aaaa

def w15 : Nat := 0xcccc0000cccc

def w16 : Nat := 0xcccc0000fcfc

def w17 : Nat := 0xf0f00000f0f0

def w18 : Nat := 0xfcfc0000fcfc

def w19 : Nat := 0xff000000ff00

def w20 : Nat := 0xffff00000000

def w21 : Nat := 0xffff0000cccc

def w22 : Nat := 0xffff0000f0f0

def w23 : Nat := 0xaa00aa00aa00aa

def w24 : Nat := 0xcc00cc00cc00cc

def w25 : Nat := 0xf000f000f000f0

def w26 : Nat := 0xfc00fc00fc00fc

def w27 : Nat := 0xff00f000ff00f0

def w28 : Nat := 0xff00ff00000000

def w29 : Nat := 0xff00ff00f000f0

def w30 : Nat := 0xa0a0a0a0a0a0a0a

def w31 : Nat := 0xc0c0c0c0c0c0c0c

def w32 : Nat := 0xc0c0c0caeaeaeae

def w33 : Nat := 0xc0c0c0ccccccccc

def w34 : Nat := 0xf000f000f000f00

def w35 : Nat := 0xf0f0a0a0f0f0000

def w36 : Nat := 0xf0f0f0f00000000

def w37 : Nat := 0xf0f0f0f0f0f0000

def w38 : Nat := 0xfff0fff00000000

def w39 : Nat := 0x2200220022002200

def w40 : Nat := 0x2222222222222222

def w41 : Nat := 0x3030303030300000

def w42 : Nat := 0x3030303030303030

def w43 : Nat := 0x30f030f030f030f0

def w44 : Nat := 0x3300330033003300

def w45 : Nat := 0x3303220233032202

def w46 : Nat := 0x3333222233330000

def w47 : Nat := 0x3333333300000000

def w48 : Nat := 0x3333333333330000

def w49 : Nat := 0x3f3f3f3f3f3f0000

def w50 : Nat := 0x4444444444444444

def w51 : Nat := 0x44cc44cc44cc44cc

def w52 : Nat := 0x4c4c4c4c4c4c4c4c

def w53 : Nat := 0x5050505050505050

def w54 : Nat := 0x54545454fcfcfcfc

def w55 : Nat := 0x5500550055005500

def w56 : Nat := 0x8888888888888888

def w57 : Nat := 0x88aa88aa88aa88aa

def w58 : Nat := 0xa0a0a0a0a0a0a0a0

def w59 : Nat := 0xa2a2a2a2a2a2a2a2

def w60 : Nat := 0xa888a888a888a888

def w61 : Nat := 0xa8a8a8a8a8a8a8a8

def w62 : Nat := 0xaa00aa00aa00aa00

def w63 : Nat := 0xaa0aaa0aaa0aaa0a

def w64 : Nat := 0xaa88aa88aa88aa88

def w65 : Nat := 0xaaaaaaaa00000000

def w66 : Nat := 0xaaaaaaaa22222222

def w67 : Nat := 0xaaaaaaaaa000a000

def w68 : Nat := 0xaaaaaaaaa0a0a0a0

def w69 : Nat := 0xaaaaaaaaaa00aa00

def w70 : Nat := 0xaaaaaaaaaaaaaaaa

def w71 : Nat := 0xaafaaafaaafaaafa

def w72 : Nat := 0xb0b0b0b0b0b0b0b0

def w73 : Nat := 0xbb00bb00bb00bb00

def w74 : Nat := 0xc0c0c0c0c0c0c0c0

def w75 : Nat := 0xc0c0c0c0c0c0f0f0

def w76 : Nat := 0xcc00cc00cc00cc00

def w77 : Nat := 0xcccccccc00000000

def w78 : Nat := 0xcccccccccccc0000

def w79 : Nat := 0xcccccccccccccccc

def w80 : Nat := 0xcccccccceeeeeeee

def w81 : Nat := 0xccccccccfcfcfcfc

def w82 : Nat := 0xccccccccffcfeece

def w83 : Nat := 0xccccfcfcccccfcfc

def w84 : Nat := 0xccccffffcccccccc

def w85 : Nat := 0xcceecceecceeccee

def w86 : Nat := 0xcfffcfffcccccccc

def w87 : Nat := 0xdcdcdcdcdcdcdcdc

def w88 : Nat := 0xdd00dd00dd00dd00

def w89 : Nat := 0xe0e0e0e0e0e0e0e0

def w90 : Nat := 0xe4ece4ece4ece4ec

def w91 : Nat := 0xeaeaeaeaeaeaeaea

def w92 : Nat := 0xecececececececec

def w93 : Nat := 0xeecceecceecceecc

def w94 : Nat := 0xeeeeeeeecccccccc

def w95 : Nat := 0xeeeeeeeeeeeeeeee

def w96 : Nat := 0xf000f000f000f000

def w97 : Nat := 0xf000f000ff00ff00

def w98 : Nat := 0xf0f0f0f000000000

def w99 : Nat := 0xf0f0f0f0f0f00000

def w100 : Nat := 0xf0f0f0f0f0f0f0f0

def w101 : Nat := 0xf0faf0faf0faf0fa

def w102 : Nat := 0xf2f2f2f2f2f2f2f2

def w103 : Nat := 0xf300f300f300f300

def w104 : Nat := 0xf3f3f3f3f3f30000

def w105 : Nat := 0xf500f500f500f500

def w106 : Nat := 0xfafafafafafafafa

def w107 : Nat := 0xfc00fc00fc00fc00

def w108 : Nat := 0xfc0ca808fc0ca808

def w109 : Nat := 0xfcccfcccfcccfccc

def w110 : Nat := 0xfcf0fcf0fcf0fcf0

def w111 : Nat := 0xfcfc0000fcfcfcfc

def w112 : Nat := 0xfcfca8a8fcfc0000

def w113 : Nat := 0xfcfca8a8fcfca8a8

def w114 : Nat := 0xfcfcfcfc54545454

def w115 : Nat := 0xfcfcfcfccccccccc

def w116 : Nat := 0xfcfcfcfcfcfc0000

def w117 : Nat := 0xfcfcfcfcfcfccccc

def w118 : Nat := 0xfcfcfcfcfcfcfcfc

def w119 : Nat := 0xff00f000ff00f000

def w120 : Nat := 0xff00ff0000000000

def w121 : Nat := 0xff00ff00f000f000

def w122 : Nat := 0xff00ff00ff00ff00

def w123 : Nat := 0xff0aff0aff0aff0a

def w124 : Nat := 0xff0cff0cff0cff0c

def w125 : Nat := 0xff0f0000ff0f0000

def w126 : Nat := 0xff0faa0acc0c8808

def w127 : Nat := 0xff0faa0aff0f0000

def w128 : Nat := 0xff0faa0aff0faa0a

def w129 : Nat := 0xff0fff0fff00ff00

def w130 : Nat := 0xff0fff0fff0f0000

def w131 : Nat := 0xffaaffaaffaaffaa

def w132 : Nat := 0xffccffcccccccccc

def w133 : Nat := 0xffccffccffccffcc

def w134 : Nat := 0xfff0fff0fff0fff0

def w135 : Nat := 0xffff0000ffff0000

def w136 : Nat := 0xffff0000ffffaaaa

def w137 : Nat := 0xffff0000ffffcccc

def w138 : Nat := 0xffff0000fffff0f0

def w139 : Nat := 0xffff00f0ffff00f0

def w140 : Nat := 0xffff0c0cffff0c0c

def w141 : Nat := 0xffff0f0fffff0000

def w142 : Nat := 0xffff3333ffff0000

def w143 : Nat := 0xffffa8a8ffffa8a8

def w144 : Nat := 0xffffaaaa33332222

def w145 : Nat := 0xffffaaaaf0f0a0a0

def w146 : Nat := 0xffffaaaaffff0000

def w147 : Nat := 0xffffaaaaffff2222

def w148 : Nat := 0xffffaaaaffffa0a0

def w149 : Nat := 0xffffaaaaffffaaaa

def w150 : Nat := 0xffffc0c0ffffc0c0

def w151 : Nat := 0xffffcc00ffffcc00

def w152 : Nat := 0xffffccccffff0000

def w153 : Nat := 0xffffccccffffcccc

def w154 : Nat := 0xfffff000fffff000

def w155 : Nat := 0xfffff0f0ffff0000

def w156 : Nat := 0xfffff0f0fffff0f0

def w157 : Nat := 0xffffff00ffff0000

def w158 : Nat := 0xffffff00ffffff00

def w159 : Nat := 0xffffffff00000000

def w160 : Nat := 0xffffffff0000aa0a

def w161 : Nat := 0xffffffff0000cccc

def w162 : Nat := 0xffffffff0000f0f0

def w163 : Nat := 0xffffffff0c0c0c0c

def w164 : Nat := 0xffffffff33032202

def w165 : Nat := 0xffffffffc0c0c0c0

def w166 : Nat := 0xffffffffcc00cc00

def w167 : Nat := 0xffffffffcccccccc

def w168 : Nat := 0xfffffffff000f000

def w169 : Nat := 0xfffffffff0f0f0f0

def w170 : Nat := 0xfffffffffcccfccc

def w171 : Nat := 0xffffffffff00ff00

def w172 : Nat := 0xffffffffffff0000

def w173 : Nat := 0xffffffffffff00f0

def w174 : Nat := 0xffffffffffffcccc

def n5_T : Nat := 0x9a9a9a9a9a9a9a9a
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,16,0x80]
def n5_QM : List Nat := [1,4,32,64]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d1_0 : List (List Nat) := [[w42,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1_0 : LevelN true n5_T 1 n5_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_d1 : List (List Nat) := n5_d1_0
theorem n5_l1 : LevelN true n5_T 1 n5_d1 := n5_l1_0
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2_0 : List (List Nat) := [[w70,w74,w100],[w70,w79,w118],[w42,w70,w79],[w42,w70,w100],[w42,w70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 64 [0]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 5 = n5_d2.length := by decide +kernel
def n5_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 5) (nx := n5_x2) (hintWords 8 21 [0x4688]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n7_T : Nat := 0x1a1a1a1a1a1a1a1a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16]
def n7_QM : List Nat := [1,4,32,64,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 31 3 5 32 0x421 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d1_0 : List (List Nat) := [[w70,w72],[w91,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1_0 : LevelN true n7_T 1 n7_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_d1 : List (List Nat) := n7_d1_0
theorem n7_l1 : LevelN true n7_T 1 n7_d1 := n7_l1_0
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 2 = n7_d1.length := by decide +kernel
def n7_d2_0 : List (List Nat) := [[w70,w95,w100],[w50,w70,w100],[w70,w74,w100],[w42,w70,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 2) (nx := n7_x1) (hintWords 2 64 [2]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 4 = n7_d2.length := by decide +kernel
def n7_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 4) (nx := n7_x2) (hintWords 4 32 [0xe4]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xbcbcbcbcbcbcbcbc
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,16,32,0x80]
def n8_QM : List Nat := [1,2,64]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 7 5 3 8 0x1249 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w52,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 1 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w56,w79,w100],[w50,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 1) (nx := n8_x1) (hintWords 2 64 [1]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 2 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 2) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x19aa19aa19aa19aa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n9_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n9_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w70,w73,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
def n9_d4_0 : List (List Nat) := [[w56,w70,w79,w100,w122],[w70,w79,w95,w100,w122],[w40,w70,w79,w100,w122],[w50,w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 1) (nx := n9_x3) (hintWords 8 21 [0xb99040281]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 4 = n9_d4.length := by decide +kernel
def n9_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 :=
  levelStep_fast (nl := 4) (nx := n9_x4) (hintWords 16 16 [0x1033330000109876,0x303333330000]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)

def n10_T : Nat := 0xacacacacacacacac
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,32,0x80]
def n10_QM : List Nat := [1,2,16,64]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d2_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)

def n14_T : Nat := 0x88a088a088a088a0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [32,0x80,0x800,0x8000]
def n14_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0x3e3e3e3e3e3e3e3e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,16,32]
def n15_QM : List Nat := [1,64,0x80]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d1_0 : List (List Nat) := [[w79,w102]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1_0 : LevelN true n15_T 1 n15_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_d1 : List (List Nat) := n15_d1_0
theorem n15_l1 : LevelN true n15_T 1 n15_d1 := n15_l1_0
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2_0 : List (List Nat) := [[w79,w95,w100],[w30,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 64 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 32 [0x6c]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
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

def n19_T : Nat := 0x2e2e2e2e2e2e2e2e
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,32]
def n19_QM : List Nat := [1,16,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 15 4 4 16 0x1111 0xffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d2_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 1) rfl rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 1 = n19_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 3 :=
  lowSearch n19_B n19_l2 (by decide +kernel)

def n20_T : Nat := 0x2aee2aee2aee2aee
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000]
def n20_QM : List Nat := [1,16,0x100,0x400,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0xadfcadfcadfcadfc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n15_B n15_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,4,5,6,7,8,10,11,13,15],[0,1,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x200,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0x3ee03ee03ee03ee
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n15_B n15_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n22_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0xabccabccabccabcc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n23_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n23_B n10_B n10_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n23_s0
  · exact n23_s1
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x3cbfafa03cbfafa
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,19,27),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n24_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n24_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0x330033,4,[0,2,4],false) :=
  mkSlice (w := 0) n24_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xf0f0f0f,4,[0,4,3,1],false) :=
  mkSlice (w := 0) n24_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s4 : SliceProp true n24_R n24_T (0xff00ff,5,[1,0,2,4],false) :=
  mkSlice (w := 0) n24_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s5 : SliceProp true n24_R n24_T (0xff00ff00,5,[0,2,1,4],false) :=
  mkSlice (w := 8) n24_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s6 : SliceProp true n24_R n24_T (0xffff0000,5,[3,2,0,1],true) :=
  mkSlice (w := 16) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x330033,4,[0,2,4],false),(0xf0f0f0f,4,[0,4,3,1],false),(0xff00ff,5,[1,0,2,4],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff0000,5,[3,2,0,1],true)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
  · exact n24_s4
  · exact n24_s5
  · exact n24_s6
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(3,[]),(0,[]),(6,[]),(5,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,19,22,23,24,25],[0,2,8,10,18,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def n24_QM : List Nat := [1,4,0x100,0x400,0x40000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 7 7 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d6_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x24c5141044903082,0x575924db6da7124b,0x31249]) n24_cfg (LevelN_nil true n24_T 5) rfl rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
def n24_x6 := toC16 n24_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len6 : 1 = n24_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 :=
  lowSearch n24_B n24_l6 (by decide +kernel)

def n25_T : Nat := 0x1e1e1e1e1e1e1e1e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16]
def n25_QM : List Nat := [1,32,64,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w95,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w70,w95,w100],[w95,w100],[w40,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 3 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 3) (nx := n25_x2) (hintWords 8 21 [0x5458]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x2c2c2c2c2c2c2c2c
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32]
def n26_QM : List Nat := [1,2,16,64,0x80]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 31 3 5 32 0x421 0x7fff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d1_0 : List (List Nat) := [[w79,w89],[w87,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l1_0 : LevelN true n26_T 1 n26_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 0) rfl rfl (by decide +kernel)
def n26_d1 : List (List Nat) := n26_d1_0
theorem n26_l1 : LevelN true n26_T 1 n26_d1 := n26_l1_0
def n26_x1 := toC16 n26_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len1 : 2 = n26_d1.length := by decide +kernel
def n26_d2_0 : List (List Nat) := [[w79,w95,w100],[w40,w79,w100],[w58,w79,w100],[w53,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 2) (nx := n26_x1) (hintWords 2 64 [2]) n26_cfg n26_l1 n26_len1 rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 4 = n26_d2.length := by decide +kernel
def n26_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 4) (nx := n26_x2) (hintWords 4 32 [0xe4]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n29_T : Nat := 0x6a6a6a6a6a6a6a6a
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64]
def n29_QM : List Nat := [1,4,16,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 4 4 16 0x1111 0xffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w70,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w70,w74,w79],[w70,w74],[w31,w70,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 3 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 3) (nx := n29_x2) (hintWords 8 21 [0x5458]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x1bec1bec1bec1bec
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n30_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n30_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n30_B n10_B n10_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[(2,0,1)]),(1,[(0,1,2)]),(2,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,6,7,8,9,11,12],[0,1,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n30_QM : List Nat := [1,2,16,0x400,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d2_0 : List (List Nat) := [[w62,w90,w122]]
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
def n30_d3_0 : List (List Nat) := [[w58,w62,w93,w122],[w51,w58,w62,w122],[w58,w64,w79,w122],[w57,w58,w79,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 1) (nx := n30_x2) (hintWords 16 16 [0xb9]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 4 = n30_d3.length := by decide +kernel
def n30_d4_0 : List (List Nat) := [[w39,w70,w79,w100,w122],[w70,w79,w88,w100,w122],[w30,w40,w79,w122],[w40,w62,w79,w100,w122],[w58,w62,w79,w122],[w58,w70,w79,w122,w133],[w44,w58,w70,w79,w122],[w30,w70,w79,w122,w133],[w30,w44,w70,w79,w122],[w62,w70,w93,w100,w122],[w70,w79,w93,w100,w122],[w70,w93,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 4) (nx := n30_x3) (hintWords 16 16 [0xb788882210066665,0x55b95e00d50077c]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4_1 : List (List Nat) := [[w51,w62,w70,w100,w122],[w70,w79,w85,w100,w122],[w64,w70,w79,w100,w122],[w57,w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_1 : LevelN true n30_T 4 n30_d4_1 :=
  levelStep_fast (nl := 4) (nx := n30_x3) (hintWords 16 16 [0xed5c5]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := (n30_d4_0 ++ n30_d4_1)
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := (LevelN_append n30_l4_0 n30_l4_1)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 16 = n30_d4.length := by decide +kernel
def n30_d5_0 : List (List Nat) := [[w40,w70,w79,w100,w122],[w58,w70,w79,w122],[w30,w70,w79,w122],[w62,w70,w79,w100,w122],[w23,w70,w79,w100,w122],[w70,w79,w100,w122,w133],[w44,w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 :=
  levelStep_fast (nl := 16) (nx := n30_x4) (hintWords 32 12 [0x6042b2084400003,0x1cd3000000003,0x210842108421002,0x78000000e0,0x108421004089e07,0x6800000842,0x5dab41843354940,0x38000104220c77,0xc040100420001e8,0x84000848110461,0x8c010e65029420,0x2c211042408c21,0x9c4632084408740,0x8c23]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 7 = n30_d5.length := by decide +kernel
def n30_d6_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 :=
  levelStep_fast (nl := 7) (nx := n30_x5) (hintWords 32 12 [0x380d1018402c03,0x1122380c821100f,68]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)

def n33_T : Nat := 0xabdcabdcabdcabdc
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n33_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n33_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n33_B n7_B n7_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,4,6,7,8,9,11,13,15],[0,1,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,16,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n33_QM : List Nat := [1,2,32,0x400,0x1000,0x4000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff8005540055]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x356035603560356
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n25_B n25_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,16,64,0x100,0x200]
def n34_QM : List Nat := [1,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe5400]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n36_T : Nat := 0x8f008f008f008f0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n26_B n26_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [16,32,64,0x80,0x800]
def n36_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n38_T : Nat := 0x6aaa6aaa6aaa6aaa
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n29_B n29_L (by decide +kernel)
def n38_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,5,7,9,11,13,14],[0,2,4,6,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x4000]
def n38_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x39500000]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x606060606060606
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4]
def n39_QM : List Nat := [1,8,16,32,64,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 63 2 6 64 65 0xfff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w106,w118],[w30,w31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 2 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w70,w100,w118],[w30,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 2) (nx := n39_x1) (hintWords 2 64 [2]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 32 [0xc6]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x6fa06fa06fa06fa
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n40_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s4 : SliceProp true n40_R n40_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
  · exact n40_s4
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(0,[]),(3,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400]
def n40_QM : List Nat := [1,4,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x50240925b71b090,0x1249209]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)

def n41_T : Nat := 0x6aa06aa06aa06aa
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n41_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n39_B n39_L (by decide +kernel)
def n41_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,32,0x80,0x200,0x400]
def n41_QM : List Nat := [1,4,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x65500aa55]) n41_cfg (LevelN_nil true n41_T 4) rfl rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)

def n47_T : Nat := 0x6e6e6e6e6e6e6e6e
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,64]
def n47_QM : List Nat := [1,16,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 7 5 3 8 0x1249 0x7fff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w59,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1_0 : LevelN true n47_T 1 n47_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_d1 : List (List Nat) := n47_d1_0
theorem n47_l1 : LevelN true n47_T 1 n47_d1 := n47_l1_0
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 1 = n47_d1.length := by decide +kernel
def n47_d2_0 : List (List Nat) := [[w58,w70,w79],[w30,w70,w79]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 1) (nx := n47_x1) (hintWords 2 64 [1]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 2 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w70,w79,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 2) (nx := n47_x2) (hintWords 4 32 [0xe4]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)

def n48_T : Nat := 0x7fa07fa07fa07fa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n48_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w70,w79,w101,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w62,w70,w79,w100,w122],[w70,w79,w100,w122,w131],[w23,w70,w79,w100,w122],[w55,w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 1) (nx := n48_x3) (hintWords 8 21 [0x2a8c522d1]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 4 = n48_d4.length := by decide +kernel
def n48_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 4) (nx := n48_x4) (hintWords 16 16 [0x9876000000121111,0x211111000000]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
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

def n49_T : Nat := 0xaea0aea0aea0aea
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n49_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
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

def n50_T : Nat := 0x3eee3eee3eee3eee
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n50_B n15_B n15_L (by decide +kernel)
def n50_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n50_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n51_T : Nat := 0x3e003e003e003e
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n39_B n39_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32]
def n51_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n52_T : Nat := 0x3eeeee003eeeee
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,17,25),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n52_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0x33333333,4,[0,2,4,3],false) :=
  mkSlice (w := 0) n52_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n52_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n52_B n51_B n51_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,2,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(4,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,21],[0,4,8,12,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n52_QM : List Nat := [1,16,0x100,0x1000,0x10000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d6_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2491b6c000a491,0x40180049236d8,0x236db]) n52_cfg (LevelN_nil true n52_T 5) rfl rfl (by decide +kernel)
def n52_d6 : List (List Nat) := n52_d6_0
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := n52_l6_0
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 1 = n52_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 7 :=
  lowSearch n52_B n52_l6 (by decide +kernel)

def n54_T : Nat := 0xbcfcbcfcbcfcbcfc
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n54_B n47_B n47_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n54_QM : List Nat := [1,2,0x100,0x200,0x4000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n55_T : Nat := 0xaabfddccaabfddcc
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n55_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n55_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n55_B n54_B n54_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,5,[0,1,4,2],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(2,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(3,1,3)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,6,7,8,10,11,12,14,15,16,17,18,19,20,21,23,25,27,29,31],[0,1,4,5,9,13,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n55_QM : List Nat := [1,2,16,32,0x200,0x2000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 9 9 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2221220001001111,0x5422220300001111,0x2280000000020076,34]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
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

def n56_T : Nat := 0x3ec03ec03ec03ec
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n56_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n56_B n26_B n26_L (by decide +kernel)
def n56_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n56_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w70,w100,w109,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w70,w79,w96,w100,w122],[w70,w79,w100,w122,w134],[w25,w70,w79,w100,w122],[w34,w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 1) (nx := n56_x3) (hintWords 8 21 [0xa09042cc1]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 4 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 4) (nx := n56_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 1 = n56_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 6 :=
  lowSearch n56_B n56_l5 (by decide +kernel)

def n58_T : Nat := 0x1efa1efa1efa1efa
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n58_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n58_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n58_B n25_B n25_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n58_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d5_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff40000ffaa010]) n58_cfg (LevelN_nil true n58_T 4) rfl rfl (by decide +kernel)
def n58_d5 : List (List Nat) := n58_d5_0
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := n58_l5_0
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 1 = n58_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 6 :=
  lowSearch n58_B n58_l5 (by decide +kernel)

def n61_T : Nat := 0x1becffcc1becffcc
def n61_R : List Nat := [0,1,2,3,4]
def n61_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n61_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xaaaaaaaa,5,[1,3,2,4],false) :=
  mkSlice (w := 1) n61_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0x33333333,5,[3,0,2,4],false) :=
  mkSlice (w := 0) n61_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n61_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n61_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n61_B n30_B n30_L (by decide +kernel)
def n61_Z : List SliceD := [(0x5050505,4,[1,3,4],false),(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,5,[3,0,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(4,[]),(5,[(0,0,2)]),(5,[]),(2,[]),(5,[(1,1,3)]),(5,[(3,1,3)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,24,25,27,28],[0,1,4,5,16,17,20,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n61_QM : List Nat := [1,2,16,32,0x10000,0x20000,0x100000,0x4000000,0x20000000,0x40000000,0x80000000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 9 9 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d7_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_0 : LevelN true n61_T 7 n61_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x5101010310420101,0x5656867623325010,0x55553323523232]) n61_cfg (LevelN_nil true n61_T 6) rfl rfl (by decide +kernel)
def n61_d7 : List (List Nat) := n61_d7_0
theorem n61_l7 : LevelN true n61_T 7 n61_d7 := n61_l7_0
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 1 = n61_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 8 :=
  lowSearch n61_B n61_l7 (by decide +kernel)

def n63_T : Nat := 0xa8a8fc00a8a8fc00
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x33333333,4,[2,0,3,4],false) :=
  mkSlice (w := 0) n63_B n14_B n14_L (by decide +kernel)
def n63_Z : List SliceD := [(0x33333333,4,[2,0,3,4],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[10,11,12,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n63_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 1 = n63_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 5 :=
  lowSearch n63_B n63_l4 (by decide +kernel)

def n82_T : Nat := 0x3efe3efe3efe3efe
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n82_B n47_B n47_L (by decide +kernel)
def n82_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n82_s0
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n82_QM : List Nat := [1,0x100,0x4000,0x8000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l4_0 : LevelN true n82_T 4 n82_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n82_cfg (LevelN_nil true n82_T 3) rfl rfl (by decide +kernel)
def n82_d4 : List (List Nat) := n82_d4_0
theorem n82_l4 : LevelN true n82_T 4 n82_d4 := n82_l4_0
def n82_x4 := toC16 n82_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len4 : 1 = n82_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 5 :=
  lowSearch n82_B n82_l4 (by decide +kernel)

def n83_T : Nat := 0x1efe1efe1efe1efe
def n83_R : List Nat := [0,1,2,3]
def n83_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s0 : SliceProp true n83_R n83_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n83_B n47_B n47_L (by decide +kernel)
def n83_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n83_s0
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t :=
  mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n83_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n83_cfg (LevelN_nil true n83_T 3) rfl rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len4 : 1 = n83_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 5 :=
  lowSearch n83_B n83_l4 (by decide +kernel)

def n84_T : Nat := 0x6eee6eee6eee6eee
def n84_R : List Nat := [0,1,2,3]
def n84_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n84_B n47_B n47_L (by decide +kernel)
def n84_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n84_s0
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n84_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d4_0 : List (List Nat) := [[w70,w79,w100,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_0 : LevelN true n84_T 4 n84_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n84_cfg (LevelN_nil true n84_T 3) rfl rfl (by decide +kernel)
def n84_d4 : List (List Nat) := n84_d4_0
theorem n84_l4 : LevelN true n84_T 4 n84_d4 := n84_l4_0
def n84_x4 := toC16 n84_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len4 : 1 = n84_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 5 :=
  lowSearch n84_B n84_l4 (by decide +kernel)

def n85_T : Nat := 0x7fafffa07fafffa
def n85_R : List Nat := [0,1,2,3,4]
def n85_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_B : baseOK n85_T n85_R n85_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s0 : SliceProp true n85_R n85_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n85_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s1 : SliceProp true n85_R n85_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n85_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s2 : SliceProp true n85_R n85_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n85_B n83_B n83_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s3 : SliceProp true n85_R n85_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n85_B n84_B n84_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s4 : SliceProp true n85_R n85_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n85_B n48_B n48_L (by decide +kernel)
def n85_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n85_Z_ok : ∀ s ∈ n85_Z, SliceProp true n85_R n85_T s := by
  simp only [n85_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n85_s0
  · exact n85_s1
  · exact n85_s2
  · exact n85_s3
  · exact n85_s4
def n85_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(4,[])]
def n85_t : Tabs := (n85_C.map (mkCut true n85_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26],[0,2,16,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_tp : TabsP true n85_R n85_T n85_t :=
  mkTabsP (cutsGood n85_Z_ok (by decide +kernel)) (by decide +kernel)
def n85_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n85_QM : List Nat := [1,4,0x10000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n85_C16 := toC16 n85_t.cuts
def n85_K16 := toC16 (n85_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_cfg : DagCfg true n85_R n85_T n85_E n85_t 5 5 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n85_PM n85_QM n85_C16 n85_K16 := mkDagCfg n85_B n85_tp (by decide +kernel)
def n85_d6_0 : List (List Nat) := [[w70,w79,w100,w122,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_l6_0 : LevelN true n85_T 6 n85_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6db6db492481000,0x2491000040000008,0x24924492]) n85_cfg (LevelN_nil true n85_T 5) rfl rfl (by decide +kernel)
def n85_d6 : List (List Nat) := n85_d6_0
theorem n85_l6 : LevelN true n85_T 6 n85_d6 := n85_l6_0
def n85_x6 := toC16 n85_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_len6 : 1 = n85_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_L : LowN true n85_R n85_T 7 :=
  lowSearch n85_B n85_l6 (by decide +kernel)

def n121_T : Nat := 0x3f357f703c3eccc
def n121_R : List Nat := [0,1,2,3,4,5]
def n121_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_B : baseOK n121_T n121_R n121_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s0 : SliceProp true n121_R n121_T (0x5555555555555555,7,[5,2,1,3,4],false) :=
  mkSlice (w := 0) n121_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s1 : SliceProp true n121_R n121_T (0xf000f000f000f,6,[5,0,4,1],false) :=
  mkSlice (w := 0) n121_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s2 : SliceProp true n121_R n121_T (0xf0f0f0f0f0f0f0f0,7,[1,5,0,4,3],false) :=
  mkSlice (w := 4) n121_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s3 : SliceProp true n121_R n121_T (0xff00ff00ff00ff,7,[2,5,0,4,1],false) :=
  mkSlice (w := 0) n121_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s4 : SliceProp true n121_R n121_T (0xffff0000ffff,8,[2,1,3,5,0],false) :=
  mkSlice (w := 0) n121_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s5 : SliceProp true n121_R n121_T (0x5555000055550000,5,[3,1,5,2],true) :=
  mkSlice (w := 16) n121_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s6 : SliceProp true n121_R n121_T (0xffffffff00000000,5,[3,0,4,1,2],true) :=
  mkSlice (w := 32) n121_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s7 : SliceProp true n121_R n121_T (0x1111111111111111,4,[5,4,3,2],false) :=
  mkSlice (w := 0) n121_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s8 : SliceProp true n121_R n121_T (0x5000500050005,4,[5,1,4],false) :=
  mkSlice (w := 0) n121_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s9 : SliceProp true n121_R n121_T (0xa000a000a000a,4,[4,5,1],false) :=
  mkSlice (w := 1) n121_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s10 : SliceProp true n121_R n121_T (0xa0a0a0a0a0a0a0a0,5,[1,5,4,3],false) :=
  mkSlice (w := 5) n121_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s11 : SliceProp true n121_R n121_T (0x55005500550055,5,[2,5,1,4],false) :=
  mkSlice (w := 0) n121_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s12 : SliceProp true n121_R n121_T (0xaa00aa00aa00aa,6,[2,5,4,1],false) :=
  mkSlice (w := 1) n121_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s13 : SliceProp true n121_R n121_T (0x5500550055005500,5,[5,1,2,4],false) :=
  mkSlice (w := 8) n121_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s14 : SliceProp true n121_R n121_T (0xaa00aa00aa00aa00,5,[1,4,5,2],false) :=
  mkSlice (w := 9) n121_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s15 : SliceProp true n121_R n121_T (0xaaaa0000aaaa,7,[2,1,3,5],false) :=
  mkSlice (w := 1) n121_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s16 : SliceProp true n121_R n121_T (0xaaaa0000aaaa0000,5,[3,1,5,2],true) :=
  mkSlice (w := 17) n121_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s17 : SliceProp true n121_R n121_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n121_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s18 : SliceProp true n121_R n121_T (0x5555555500000000,4,[4,3,1,2],true) :=
  mkSlice (w := 32) n121_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s19 : SliceProp true n121_R n121_T (0xaaaa00000000,3,[3,1,2],true) :=
  mkSlice (w := 33) n121_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s20 : SliceProp true n121_R n121_T (0xc3c3c3c3c3c3c3c3,7,[5,0,4,1,3],false) :=
  mkEqSlice (src := 1) (dst := 2) n121_B n85_B n85_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s21 : SliceProp true n121_R n121_T (0x3030303030303030,6,[5,0,4,3],false) :=
  mkSlice (w := 4) n121_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s22 : SliceProp true n121_R n121_T (0x3300330033003300,6,[5,0,4,2],false) :=
  mkSlice (w := 8) n121_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s23 : SliceProp true n121_R n121_T (0x333300003333,5,[5,0,2,3],false) :=
  mkSlice (w := 0) n121_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s24 : SliceProp true n121_R n121_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n121_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s25 : SliceProp true n121_R n121_T (0xf000f000f000f00,6,[5,0,4,1],false) :=
  mkSlice (w := 8) n121_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s26 : SliceProp true n121_R n121_T (0xf000f000f000f000,5,[1,0,5,4],false) :=
  mkSlice (w := 12) n121_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s27 : SliceProp true n121_R n121_T (0xf0000000f,4,[1,5,0],false) :=
  mkSlice (w := 0) n121_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s28 : SliceProp true n121_R n121_T (0xf0f00000f0f0,5,[1,5,0,3],false) :=
  mkSlice (w := 4) n121_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s29 : SliceProp true n121_R n121_T (0xf0f0f0f0,4,[1,0,3,4],false) :=
  mkSlice (w := 4) n121_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s30 : SliceProp true n121_R n121_T (0xff000000ff,5,[2,1,5,0],false) :=
  mkSlice (w := 0) n121_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s31 : SliceProp true n121_R n121_T (0xff000000ff00,6,[1,2,5,0],false) :=
  mkSlice (w := 8) n121_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s32 : SliceProp true n121_R n121_T (0x55000000550000,4,[1,5,2],true) :=
  mkSlice (w := 16) n121_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s33 : SliceProp true n121_R n121_T (0x550055,4,[1,2,4],false) :=
  mkSlice (w := 0) n121_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s34 : SliceProp true n121_R n121_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n121_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s35 : SliceProp true n121_R n121_T (0x55550000,4,[3,1,2],true) :=
  mkSlice (w := 16) n121_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s36 : SliceProp true n121_R n121_T (0xffff00000000,4,[0,3,1,2],true) :=
  mkSlice (w := 32) n121_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_s37 : SliceProp true n121_R n121_T (0x5555000000000000,3,[3,1,2],true) :=
  mkSlice (w := 48) n121_B n10_B n10_L (by decide +kernel)
def n121_Z : List SliceD := [(0x5555555555555555,7,[5,2,1,3,4],false),(0xf000f000f000f,6,[5,0,4,1],false),(0xf0f0f0f0f0f0f0f0,7,[1,5,0,4,3],false),(0xff00ff00ff00ff,7,[2,5,0,4,1],false),(0xffff0000ffff,8,[2,1,3,5,0],false),(0x5555000055550000,5,[3,1,5,2],true),(0xffffffff00000000,5,[3,0,4,1,2],true),(0x1111111111111111,4,[5,4,3,2],false),(0x5000500050005,4,[5,1,4],false),(0xa000a000a000a,4,[4,5,1],false),(0xa0a0a0a0a0a0a0a0,5,[1,5,4,3],false),(0x55005500550055,5,[2,5,1,4],false),(0xaa00aa00aa00aa,6,[2,5,4,1],false),(0x5500550055005500,5,[5,1,2,4],false),(0xaa00aa00aa00aa00,5,[1,4,5,2],false),(0xaaaa0000aaaa,7,[2,1,3,5],false),(0xaaaa0000aaaa0000,5,[3,1,5,2],true),(0x55555555,6,[1,2,3,4],false),(0x5555555500000000,4,[4,3,1,2],true),(0xaaaa00000000,3,[3,1,2],true),(0xc3c3c3c3c3c3c3c3,7,[5,0,4,1,3],false),(0x3030303030303030,6,[5,0,4,3],false),(0x3300330033003300,6,[5,0,4,2],false),(0x333300003333,5,[5,0,2,3],false),(0x33333333,5,[0,3,4,2],false),(0xf000f000f000f00,6,[5,0,4,1],false),(0xf000f000f000f000,5,[1,0,5,4],false),(0xf0000000f,4,[1,5,0],false),(0xf0f00000f0f0,5,[1,5,0,3],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff000000ff,5,[2,1,5,0],false),(0xff000000ff00,6,[1,2,5,0],false),(0x55000000550000,4,[1,5,2],true),(0x550055,4,[1,2,4],false),(0xff00ff00,6,[0,1,2,4],false),(0x55550000,4,[3,1,2],true),(0xffff00000000,4,[0,3,1,2],true),(0x5555000000000000,3,[3,1,2],true)]
theorem n121_Z_ok : ∀ s ∈ n121_Z, SliceProp true n121_R n121_T s := by
  simp only [n121_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n121_s0
  · exact n121_s1
  · exact n121_s2
  · exact n121_s3
  · exact n121_s4
  · exact n121_s5
  · exact n121_s6
  · exact n121_s7
  · exact n121_s8
  · exact n121_s9
  · exact n121_s10
  · exact n121_s11
  · exact n121_s12
  · exact n121_s13
  · exact n121_s14
  · exact n121_s15
  · exact n121_s16
  · exact n121_s17
  · exact n121_s18
  · exact n121_s19
  · exact n121_s20
  · exact n121_s21
  · exact n121_s22
  · exact n121_s23
  · exact n121_s24
  · exact n121_s25
  · exact n121_s26
  · exact n121_s27
  · exact n121_s28
  · exact n121_s29
  · exact n121_s30
  · exact n121_s31
  · exact n121_s32
  · exact n121_s33
  · exact n121_s34
  · exact n121_s35
  · exact n121_s36
  · exact n121_s37
def n121_C : List (Nat × List (Nat × Nat × Nat)) := [(36,[]),(18,[]),(10,[]),(19,[]),(11,[]),(6,[]),(37,[]),(7,[]),(29,[]),(31,[]),(27,[]),(20,[]),(13,[]),(28,[]),(5,[]),(21,[]),(3,[]),(0,[]),(12,[]),(2,[]),(1,[]),(4,[]),(34,[]),(4,[(1,1,3)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(2,[(1,0,1)]),(3,[(1,1,4)]),(31,[(1,0,2)]),(24,[]),(4,[(0,0,2)]),(26,[]),(32,[]),(15,[]),(17,[]),(22,[]),(23,[]),(4,[(3,1,4)]),(35,[]),(33,[]),(1,[(2,1,3)]),(5,[(0,0,3)]),(15,[(2,0,2)]),(17,[(2,1,2)]),(34,[(2,0,1)]),(31,[(3,0,3)]),(5,[(3,0,3)]),(8,[]),(4,[(0,0,4)]),(4,[(3,0,4)]),(14,[]),(30,[]),(4,[(0,2,4)]),(25,[]),(9,[]),(10,[(1,0,1)]),(21,[(1,1,2)]),(31,[(3,0,2)]),(6,[(1,1,2)]),(10,[(1,0,1),(1,1,2)]),(5,[(3,1,2)]),(13,[(1,0,3)]),(25,[(1,1,2)]),(10,[(1,1,2)]),(14,[(1,1,2)]),(9,[(1,0,1)]),(24,[(1,0,2)]),(21,[(1,1,2),(1,0,2)]),(21,[(1,0,2),(1,1,2)]),(25,[(1,0,2),(1,1,2)]),(26,[(1,1,3)]),(31,[(1,0,1),(1,0,2)]),(31,[(1,0,2),(1,0,1)]),(28,[(1,0,1)]),(28,[(0,2,3),(1,0,1)]),(28,[(1,0,1),(0,2,3)]),(13,[(1,1,2),(1,0,1)]),(34,[(1,1,2),(1,0,3)]),(10,[(2,0,3),(1,1,4)]),(14,[(1,0,3)]),(10,[(1,1,2),(1,0,1)]),(14,[(1,0,3),(1,1,2)]),(10,[(2,0,1)]),(21,[(1,1,2),(0,3,4)]),(22,[(1,1,2),(0,3,4)]),(24,[(1,0,2),(0,3,4)]),(31,[(1,0,1)]),(28,[(0,2,3)]),(11,[(3,0,3)]),(14,[(1,1,2),(1,0,3)]),(10,[(0,2,3),(1,1,4)]),(13,[(1,1,2)]),(10,[(0,2,3)]),(13,[(3,1,2)]),(10,[(3,2,3)]),(22,[(2,1,2),(1,1,2)]),(22,[(1,1,2),(1,0,2)]),(10,[(3,1,2)]),(31,[(1,0,1),(0,3,4)]),(27,[(0,0,2)]),(26,[(1,1,3),(1,2,3)]),(31,[(0,0,2)]),(20,[(1,1,2)]),(20,[(1,1,2),(1,0,2)]),(14,[(3,0,3)]),(20,[(1,1,2),(2,3,4)]),(30,[(3,0,3)]),(34,[(3,1,2),(1,0,3)]),(14,[(3,0,3),(1,1,2)]),(20,[(2,3,4),(1,1,2)]),(0,[(2,1,2)]),(21,[(2,1,2)]),(12,[(1,1,3)]),(15,[(1,1,3)]),(35,[(0,0,2)]),(32,[(1,0,1)]),(11,[(1,1,2)]),(4,[(0,0,2),(1,1,3)]),(15,[(1,1,3),(2,0,2)]),(34,[(1,0,3),(3,1,4)]),(35,[(3,0,2)]),(17,[(2,1,2),(2,3,4)]),(34,[(1,0,3)]),(13,[(1,0,1)]),(22,[(1,0,2),(1,1,2)]),(31,[(2,0,2)]),(15,[(2,0,2),(1,1,3)]),(15,[(2,1,3)]),(31,[(2,0,2),(2,3,4)]),(12,[(3,1,3)]),(22,[(1,1,2)]),(32,[(3,0,1)]),(21,[(1,1,2),(3,0,2)]),(11,[(2,1,2)]),(0,[(2,0,2)]),(31,[(3,2,3)]),(5,[(0,2,3),(1,1,4)]),(28,[(2,0,1)]),(5,[(0,2,3)]),(27,[(0,1,2)]),(0,[(1,1,2)]),(26,[(2,1,3)]),(17,[(1,0,1)]),(0,[(1,1,2),(1,0,2)]),(24,[(2,0,2)]),(17,[(2,1,2),(1,0,1)]),(34,[(1,1,2),(2,0,3)]),(17,[(2,0,1)]),(20,[(2,1,2)]),(20,[(2,3,4),(2,1,2)]),(20,[(2,1,2),(2,3,4)]),(31,[(3,0,1)]),(22,[(2,1,2)]),(34,[(2,0,3)]),(15,[(0,0,2)]),(25,[(2,1,2)]),(21,[(0,0,1)]),(34,[(1,1,2)]),(20,[(0,3,4)]),(3,[(3,1,4)]),(16,[]),(21,[(0,0,1),(1,2,4)]),(8,[(1,0,1)]),(1,[(0,0,1),(1,2,4)]),(34,[(3,1,3)]),(24,[(0,1,3)]),(12,[(1,1,2)]),(4,[(0,3,4)]),(3,[(1,0,4)]),(15,[(1,0,1)]),(15,[(1,0,1),(1,1,3)]),(21,[(2,0,1)]),(1,[(0,0,1),(1,0,3)]),(1,[(0,0,1)]),(15,[(3,1,3)]),(21,[(3,0,1)]),(4,[(3,3,4),(1,1,5)]),(12,[(2,1,3)]),(15,[(2,0,2),(3,1,3)]),(24,[(3,1,3)]),(34,[(1,0,1)]),(20,[(2,3,4)]),(0,[(1,0,2),(1,1,2)]),(13,[(1,0,1),(1,1,2)]),(15,[(2,0,2),(1,0,1)]),(3,[(3,0,4)]),(15,[(3,0,1)]),(15,[(3,0,1),(1,1,3)]),(4,[(3,3,4)]),(13,[(2,0,1)]),(1,[(3,0,1)]),(3,[(0,0,4),(1,1,5)]),(21,[(1,0,2)]),(3,[(0,0,4)]),(26,[(1,0,2)]),(21,[(3,0,2)]),(2,[(2,0,1)]),(21,[(0,0,2)]),(26,[(1,2,3)]),(1,[(3,0,3)]),(13,[(2,0,3)]),(21,[(2,0,2)]),(26,[(2,2,3)]),(20,[(1,0,3)]),(20,[(1,0,2)]),(20,[(2,3,4),(1,0,2)]),(34,[(3,1,2)]),(3,[(2,0,4)]),(20,[(2,0,2)]),(1,[(0,1,3)]),(21,[(0,1,3)]),(16,[(0,0,3)]),(23,[(0,2,3)]),(16,[(3,0,3)]),(23,[(2,2,3)]),(3,[(2,0,1)]),(4,[(3,1,3)]),(25,[(1,0,3)]),(10,[(1,0,3)]),(26,[(2,0,2)]),(3,[(2,1,4)]),(4,[(1,1,3),(0,0,2)]),(21,[(3,0,3)]),(1,[(2,0,3)]),(21,[(3,2,3)]),(4,[(3,1,3),(0,0,2)]),(16,[(3,1,2)]),(21,[(1,2,3)]),(21,[(1,0,3)]),(30,[(0,1,3)]),(30,[(0,2,3)]),(21,[(1,0,3),(0,1,4)]),(21,[(2,0,3)]),(3,[(1,0,3)]),(21,[(3,1,3)]),(21,[(0,1,3),(0,2,3)]),(21,[(0,2,3)]),(31,[(1,1,2)]),(16,[(0,2,3),(1,1,4)]),(16,[(0,2,3)]),(3,[(1,0,1)]),(21,[(0,0,3)])]
def n121_t : Tabs := (n121_C.map (mkCut true n121_Z),[],[[]],[2,3,6,7,10,11,13,14,15,16,17,22,23,24,25,32,33,34,36,37,38,39,40,41,42,44,46,48,49,52,53,54,55,56,57],[0,1,4,5,8,9,12,18,19,20,21,26,27,28,29,30,31,35,43,45,47,50,51,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_tp : TabsP true n121_R n121_T n121_t :=
  mkTabsP (cutsGood n121_Z_ok (by decide +kernel)) (by decide +kernel)
def n121_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x400000,0x800000,0x1000000,0x2000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000]
def n121_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x40000,0x80000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x800000000,0x80000000000,0x200000000000,0x800000000000,0x4000000000000,0x8000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n121_C16 := toC16 n121_t.cuts
def n121_K16 := toC16 (n121_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_cfg : DagCfg true n121_R n121_T n121_E n121_t 242 242 536870911 35 29 536870912 0x4000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n121_PM n121_QM n121_C16 n121_K16 := mkDagCfg n121_B n121_tp (by decide +kernel)
def n121_d2_0 : List (List Nat) := [[w108,w127,w167],[w108,w130,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l2_0 : LevelN true n121_T 2 n121_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n121_cfg (LevelN_nil true n121_T 1) rfl rfl (by decide +kernel)
def n121_d2 : List (List Nat) := n121_d2_0
theorem n121_l2 : LevelN true n121_T 2 n121_d2 := n121_l2_0
def n121_x2 := toC16 n121_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len2 : 2 = n121_d2.length := by decide +kernel
def n121_d3_0 : List (List Nat) := [[w10,w108,w135,w167],[w108,w128,w167,w172],[w25,w108,w167,w172],[w25,w113,w167,w173],[w25,w113,w130,w167],[w113,w122,w130,w167],[w79,w108,w127,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l3_0 : LevelN true n121_T 3 n121_d3_0 :=
  levelStep_fast (nl := 2) (nx := n121_x2) (hintWords 256 8 [0x5af258f3f3f2]) n121_cfg n121_l2 n121_len2 rfl (by decide +kernel)
def n121_d3 : List (List Nat) := n121_d3_0
theorem n121_l3 : LevelN true n121_T 3 n121_d3 := n121_l3_0
def n121_x3 := toC16 n121_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len3 : 7 = n121_d3.length := by decide +kernel
def n121_d4_0 : List (List Nat) := [[w108,w128,w135,w159,w167],[w13,w118,w128,w159,w167],[w10,w118,w128,w135,w167],[w118,w128,w167,w172],[w25,w113,w159,w167,w172],[w25,w113,w167,w172],[w25,w113,w122,w167,w172],[w99,w113,w122,w167,w172],[w10,w79,w108,w135,w159],[w79,w108,w128,w159,w172],[w79,w118,w128,w159,w160],[w82,w118,w128,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l4_0 : LevelN true n121_T 4 n121_d4_0 :=
  levelStep_fast (nl := 7) (nx := n121_x3) (hintWords 256 8 [0x3bf24e4c4cf3f24a,0x4d515150503b3bf3,0xf7f6f53bf43b3b4c,0xf851f359f257]) n121_cfg n121_l3 n121_len3 rfl (by decide +kernel)
def n121_d4_1 : List (List Nat) := [[w45,w100,w128,w167,w172],[w48,w100,w128,w167,w172],[w79,w100,w128,w164,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l4_1 : LevelN true n121_T 4 n121_d4_1 :=
  levelStep_fast (nl := 7) (nx := n121_x3) (hintWords 128 9 [0x1de03b]) n121_cfg n121_l3 n121_len3 rfl (by decide +kernel)
def n121_d4 : List (List Nat) := (n121_d4_0 ++ n121_d4_1)
theorem n121_l4 : LevelN true n121_T 4 n121_d4 := (LevelN_append n121_l4_0 n121_l4_1)
def n121_x4 := toC16 n121_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len4 : 15 = n121_d4.length := by decide +kernel
def n121_d5_0 : List (List Nat) := [[w118,w128,w135,w159,w167],[w25,w113,w135,w159,w167],[w25,w118,w149,w167,w172],[w100,w113,w122,w159,w167,w172],[w100,w113,w122,w167,w172],[w99,w118,w122,w149,w167,w172],[w100,w116,w122,w149,w167,w172],[w79,w108,w128,w135,w159],[w13,w79,w118,w128,w159],[w10,w79,w118,w128,w135,w159],[w79,w118,w128,w159,w172],[w25,w79,w113,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l5_0 : LevelN true n121_T 5 n121_d5_0 :=
  levelStep_fast (nl := 15) (nx := n121_x4) (hintWords 256 8 [0x373737373737f237,0x4d4a4f4ff44df34b,0x54373753524a4af5,0x4937375454495437,0x3b4838524949f7f6,0x3b4747f53b473b3b,0x3b3b50503b3bf73b,0xf7f83b3b3b3b3bf6,0x4ff93b3b3bf95055,0x534f4f4f584f4f4f,0x4f57574f020253f2,0x5b5b5b57fbfa4f4f,0xf34f4f5e5d5bfc5c,0xf45b5753fd5e4f5f,0xf54d6051513f0afa,0x3f3f3f3ffb3f4d4d,0x3f3f57615b4d5151,0xf643626251513f62,0xd613f3f4343f7]) n121_cfg n121_l4 n121_len4 rfl (by decide +kernel)
def n121_d5_1 : List (List Nat) := [[w79,w99,w113,w122,w159,w172],[w100,w104,w122,w149,w167,w172],[w42,w79,w128,w159,w172],[w45,w100,w128,w135,w159,w167],[w10,w79,w100,w128,w135,w167],[w79,w100,w126,w128,w135,w159],[w2,w79,w100,w128,w135,w159],[w79,w100,w128,w167,w172],[w25,w48,w100,w149,w167,w172],[w100,w117,w122,w149,w167,w172],[w79,w100,w128,w135,w159,w164],[w45,w79,w100,w128,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l5_1 : LevelN true n121_T 5 n121_d5_1 :=
  levelStep_fast (nl := 15) (nx := n121_x4) (hintWords 512 7 [0x281420350fc7ef9,0x15cba2f361b0d660,0x3d0647b7f0c86e57,0x3f8f8601dbd47660,0x28ec737f980f039,0x15cae7b3d100800a,0xfcd50001028a0ff,0x3bbf8f100]) n121_cfg n121_l4 n121_len4 rfl (by decide +kernel)
def n121_d5_2 : List (List Nat) := [[w79,w82,w100,w128,w135,w159],[w48,w79,w100,w128,w159,w172],[w70,w100,w112,w122,w146,w167],[w25,w70,w118,w135,w136,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l5_2 : LevelN true n121_T 5 n121_d5_2 :=
  levelStep_fast (nl := 15) (nx := n121_x4) (hintWords 256 8 [0x4cff57392e57fd]) n121_cfg n121_l4 n121_len4 rfl (by decide +kernel)
def n121_d5 : List (List Nat) := (n121_d5_0 ++ (n121_d5_1 ++ n121_d5_2))
theorem n121_l5 : LevelN true n121_T 5 n121_d5 := (LevelN_append n121_l5_0 (LevelN_append n121_l5_1 n121_l5_2))
def n121_x5 := toC16 n121_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len5 : 28 = n121_d5.length := by decide +kernel
def n121_d6_0 : List (List Nat) := [[w79,w100,w122,w149,w165,w172],[w49,w79,w100,w122,w149,w159,w172],[w25,w118,w135,w149,w159,w167],[w100,w113,w122,w135,w159,w167],[w100,w118,w122,w149,w159,w167,w172],[w100,w118,w122,w149,w167,w172],[w79,w118,w128,w135,w159],[w25,w79,w113,w135,w159],[w25,w79,w118,w149,w159,w172],[w79,w100,w113,w122,w159,w172],[w8,w79,w100,w122,w149,w172],[w79,w99,w118,w122,w149,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l6_0 : LevelN true n121_T 6 n121_d6_0 :=
  levelStep_fast (nl := 28) (nx := n121_x5) (hintWords 256 8 [0x3030a0a3c3a3b3b,0x3a033d3a03033a0a,0x37483a0a3a3a3a03,0x47f2374737374947,0x37373737f3373747,0x49f44d4937493737,0x3737373852373749,0x37373755f3543737,0x524949f6f5493737,0x3b3b3b0a3bf54d38,0x42503b3bf4473b3b,0x3b3b3b3b3bf75050,0x50500a42503b3bf6,0xa023b3b3b3b3bf8,0x57534f4f4f4f5302,0x5353f25353575757,0x2020202f9020253,0x202020202020202,0x4d4ffa574f575702,0x5757fc57574ffb4f,0x20202624f624f57,0x620d4f0262020202,0x2624f624f0d0d4f,0x380d0d0d0d020202,0x20202383838f338,0xfd0d0d0202020202,0x563f3f3f560d0d0d,0x3f0a56565151fc3f,0xfd3f3f4343f44d43,0x3f3f3f3f3f3f3f3f,0x43f6f5433f430d61,0xfd623f3f3f3f3f43,0x3f3f3f3f3ffe3f3f,0x3f3a3a0a0d616464,0x3f3f3a3a033a3a3d,0xaf703033a3a0303,0x3afe]) n121_cfg n121_l5 n121_len5 rfl (by decide +kernel)
def n121_d6_1 : List (List Nat) := [[w79,w100,w116,w122,w149,w159,w172],[w79,w100,w122,w149,w163,w172],[w31,w100,w122,w149,w167,w172],[w79,w100,w104,w122,w149,w159,w172],[w42,w79,w128,w135,w159],[w25,w42,w79,w149,w159,w172],[w79,w96,w100,w149,w159,w167,w172],[w79,w96,w100,w149,w167,w172],[w79,w100,w128,w135,w159,w167],[w25,w79,w100,w149,w167,w172],[w78,w100,w122,w149,w167,w172],[w48,w79,w100,w122,w149,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l6_1 : LevelN true n121_T 6 n121_d6_1 :=
  levelStep_fast (nl := 28) (nx := n121_x5) (hintWords 512 7 [0xfc7e3c1d0e87ef8,0xe806031d0fc0603,0xe8743a018e8063d,0x140763b1d8ec763b,0xec763b1dbfc7642,0x3fc763b1d8eca050,0x1a8140201008743f,0x28145729828d068,0x1a0a60a050281457,0x14cae0a0515ca668,0x28d00a2b94ca653,0x15cd036340d8d02f,0xcc140a0515e000a,0x400820a05028140a,0x287e3f05028d86c,0x1048243218281444,0x10ce67206834ba2f,0x10ce44339910763b,0x190c873398703873,0x1cc8673050288873,0xdca60d069d0e673,0x14ca7012994c6ef2,0x28a6703c0e4f053,0x408f4790e0081402,0x414f41c194106503,0x1f45c571715c381c,0x7038430e0703853,0x70383d1ec14ec1c,0x1f888431dbd07643,0x28887e8310cf039,0x341a7b3d1f8fc0a,0x10c743c0180c763b,0xc06030190c863a,0xe474441d0f07403]) n121_cfg n121_l5 n121_len5 rfl (by decide +kernel)
def n121_d6_2 : List (List Nat) := [[w48,w100,w122,w149,w167,w172],[w79,w99,w100,w122,w149,w167,w172],[w79,w100,w122,w144,w159,w172],[w47,w79,w96,w100,w149,w172],[w45,w79,w100,w128,w135,w159],[w13,w79,w100,w128,w159],[w10,w79,w100,w128,w135,w159],[w79,w100,w128,w159,w172],[w25,w48,w79,w100,w149,w159,w172],[w79,w100,w115,w122,w149,w172],[w100,w115,w122,w149,w172],[w79,w100,w122,w145,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l6_2 : LevelN true n121_T 6 n121_d6_2 :=
  levelStep_fast (nl := 28) (nx := n121_x5) (hintWords 512 7 [0x10c743a0180c763b,0xc060301c18e63a,0x3dc87071d0e87403,0xe886431d1cc740d,0x10c14643210ce43a,0x20d0883418281472,0x20c888341a0c7239,0x1a86c32192150643,0x14c14020114c046a,0x420f057060b8ae32,0xc864532994cf104,0xc864321914e0232,0x1601858061605b09,0x160640c06030bc5e,0x178140c06160f20c,0xc8643217828bcfa,0x160b0782f9e4f032,0x28bc0a19178645e,0x428a632190c8645e,0x1e01402011a8a704,0x30f22e2b95d0e32,0x4086cfb190c8ae0c,0xc8f032190c8647a,0x3f07e0a439e86432,0x42480403e400143f,0x180f4783d414f478,0x1007e200542c5c2e,0x28143f05028543f,0x100f03f170fc143f,0x100f47a20100f440,0x42cae572b900182e,0x19c763b054181a39,0x110140a05028ce67,0x99108821904763b,0xf4880a05028740a,0x114140d06904843d,0xec140a2819ca00a,0xec760a1d8ec140a,0x2876881d828823b,0x104a05021028140a,0xec140a24a211042,0x29108805114143b,0xc7e3f1da207688,0xc063a1d0e87403,0x743a]) n121_cfg n121_l5 n121_len5 rfl (by decide +kernel)
def n121_d6_3 : List (List Nat) := [[w79,w81,w100,w122,w149,w159,w172],[w79,w81,w100,w122,w149,w172],[w6,w48,w79,w100,w122,w149,w172],[w6,w37,w79,w122,w149,w172],[w79,w100,w117,w122,w149,w159,w172],[w14,w25,w118,w135,w159,w167],[w70,w100,w118,w122,w146,w167],[w70,w79,w100,w112,w122,w146,w159],[w46,w70,w100,w122,w146,w167],[w70,w79,w96,w100,w146,w167],[w3,w25,w70,w118,w135,w167],[w25,w70,w118,w135,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l6_3 : LevelN true n121_T 6 n121_d6_3 :=
  levelStep_fast (nl := 28) (nx := n121_x5) (hintWords 512 7 [0x19c143a1d0f0743a,0x19482411e8f4ce0a,0x10c1444050281439,0x10c7e3a1c8e88a0a,0xc063f1f80c743a,0xe87f070180c743f,0x1306e37249248e47,0x11c8e4923924904c,0x2249249249249249,0x1411e5028140a06f,0x140a050479411e3b,0x28876a24e930a050,0x141443b86140a050,0x140a00601c300203,0x1806060180c0607,0x290e6030180c0603,0x1d0e8743a2840603,0x1d0e874529d0e6a1,0x1d0108539a84a050,0xdc984c26285447b,0xdc6e4c264346e37,0xdc6e4c260dd6e4c,0x1208e471b9309837,0x1249247239248e49,0x130983b24bd0923b,0x1249249249249249,0xf2482092b3]) n121_cfg n121_l5 n121_len5 rfl (by decide +kernel)
def n121_d6_4 : List (List Nat) := [[w25,w70,w118,w135,w159,w167,w174],[w70,w100,w116,w122,w135,w159,w167],[w70,w99,w118,w122,w135,w167,w172],[w70,w100,w116,w122,w135,w167,w172],[w70,w100,w116,w122,w135,w167],[w70,w100,w104,w122,w135,w167,w172],[w48,w70,w96,w100,w135,w159,w167],[w25,w48,w70,w100,w135,w167,w172],[w70,w100,w117,w122,w135,w167,w172],[w48,w70,w100,w117,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l6_4 : LevelN true n121_T 6 n121_d6_4 :=
  levelStep_fast (nl := 28) (nx := n121_x5) (hintWords 512 7 [0x124924924be1eec3,0x1260f06013fc1e49,0x149249]) n121_cfg n121_l5 n121_len5 rfl (by decide +kernel)
def n121_d6 : List (List Nat) := ((n121_d6_0 ++ n121_d6_1) ++ (n121_d6_2 ++ (n121_d6_3 ++ n121_d6_4)))
theorem n121_l6 : LevelN true n121_T 6 n121_d6 := (LevelN_append (LevelN_append n121_l6_0 n121_l6_1) (LevelN_append n121_l6_2 (LevelN_append n121_l6_3 n121_l6_4)))
def n121_x6 := toC16 n121_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len6 : 58 = n121_d6.length := by decide +kernel
def n121_d7_0 : List (List Nat) := [[w79,w100,w122,w135,w149,w159,w165],[w74,w79,w100,w122,w149,w159,w172],[w100,w118,w122,w135,w149,w159,w167],[w25,w79,w118,w135,w149,w159],[w79,w100,w113,w122,w135,w159],[w8,w79,w100,w122,w135,w149,w159],[w79,w100,w118,w122,w149,w159,w172],[w79,w100,w122,w135,w149,w159,w163],[w31,w100,w122,w135,w149,w159,w167],[w31,w79,w100,w122,w149,w159,w172],[w25,w42,w79,w135,w149,w159],[w42,w79,w100,w122,w149,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_0 : LevelN true n121_T 7 n121_d7_0 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x2000e06e37,0x1403018281439,0x28060301000000a,0x4020c000000800,0x1d3c87400,0x30000c0000,0x28143f1f8000003,0xc060a199008033,0x2874f21d0281441,0x10de63a1d0284c42,0x281443218287e3f,0x288a0a05028880a,0x341a0717904840a,0x3d08e371b8dc6e37,0xdc6e37210dc6e37,0xdc6e377a8dc6e37,0xdc14421b8dc6e42,0x3d89237248dc6e37,0xe0a4371b92492f7,0x8ac022b13cac4f,0x81a0d279581a4f,0x8ac02010080402,0x280456279589ef8,0x8040d068341a02,0xe070f41c0e00402,0x80402010080438,0x8040201009f202,0x81a02010080402,0x81a0d06be81a0d,0x80438010080402,0x18c0402010080402,0x341a0d0698c8c46,0x870381c3d47038,0x80402010080402,0x9f262010080402,0x80402010080402,0x80402010080402,0x80404010080402,0x1181a46068080402,0x3ec1a0d2318c8c63,0x194000a000341a0d,0x1800010000400,0xc0000000000004,0x87000000000600,0xc06020000c0602,0x74fc1d0000201,0x10c7e0a1f8fc7e43,0xfc7e3f2190deef6,0xfc7e3f7d1587e3f,0xfc40331f8fdfa3f,0x3ec7e3f1f824803f,0x1087e3f0700c7e03,0x3f87efc1d0fc7426,0x190c83f1f8fc743a,0xe01a611f8fc7e3f,0x80439000001400,0x2010000603,0x3000000200c0602,0x74ff1d0000201,0xc0003000000000,0xdc6e000000c0000,0xdc84371b8dc6e37,0xdc6e371b8dc6e42,0x40084491b9246e37,0xfc70521b8dc9249,0x24803f1f8fc7e0a,0xc063f100cc7e3f,0xfc74ff1d0fc7e3f,0xfe023a1d0fc4c42,0x10e0042218fcce3f,0xfc7e3f1f8fc7e43,0xfc7e3f321907e3f,0x1a0140a34034c23f,0x28d00a051a06669,0x281a6805028d00a,0x28d002050081468,0x81468051a20436,0x1b41a6d050340402,0x28da3805008040a,0xe01a0a05034146d,0xe070381c0e00402,0x36060a068bc140a,0xfc0436010d8140a,0xcc804019828143f,0x2814672200c060a,0xe81443050e8ce3a,0x10c7e671f828863a,0x2a060a050281443,0x1141443050281444,0x34dc2f20904140a,13]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_1 : List (List Nat) := [[w79,w100,w122,w149,w152,w159],[w79,w96,w100,w135,w149,w159,w167],[w25,w79,w100,w135,w149,w159,w167],[w79,w100,w122,w149,w159,w167,w172],[w79,w100,w122,w149,w167,w172],[w79,w100,w122,w135,w144,w159],[w4,w79,w100,w122,w149,w159,w172],[w79,w100,w122,w142,w149,w159],[w47,w79,w96,w100,w135,w149,w159],[w47,w79,w100,w122,w149,w172],[w79,w96,w100,w149,w159,w172],[w79,w100,w128,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_1 : LevelN true n121_T 7 n121_d7_1 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x194ca381c0e07038,0x181c0e030181c38,0xe00c38030e01c06,0xe07065328e07038,0x381c0e030181c0e,0xe00c061c0380c06,0x381c0e030181c0e,0x1940c06100380c06,0x180c04030181c06,0x181c06030180c06,0xe06e371c1c00c0d,0x1c870721c0e07070,0x108c04381c0381c,0x81402050e0e046,0x1cceb05821cce06f,0x1c0e07014834520d,0x7038381c008e002,0x70381c0e070701c,0x30380c0e0720c76,0xe070377a0dc701c,0x1e072781c0e0707e,0x70040a01028707e,0x34381c839e8382b,0x8fc7e3d0b81a2e,0xc84f61c1f4047e,0x9874421d0e88603,0xcf5041d0e87442,0xe814431d0e88403,0xe874730180c7e3a,0xe806401d0e8661c,0xc063a1d00c063a,0xe8743a1d0e8743a,0x40086f72190c743a,0x1c488730e0708643,0x984c42389c40603,0x1ce15091d0ea1043,0x1c4e243838703905,0xe81442389100603,0x10c743a8590c143a,0x1cce21c0180ce273,0xe8e6400e0e8803a,0x1c4743a3880c383a,0xc303a1d1c40603,0xe01a3a1d0e8123a,0xe100801c0e07038,0xc0638000180c00,0xe070001c0007038,0x7038402007038,0xe006031c0000c06,0x180c001c0000038,0x84800180d0200,0xc000e018010000,0x4800860000004,0xe8863a018000003,0xcc74401d028743f,0xc743a0700c743a,0xe8743a0b8e8750c,0xe874030190c863a,0xc86431d0e87443,0x1f47403018e88603,0x110743a1d00c7403,0x807239221108844,0x180c0e070180c0e,0x80404203018880e,0x180c0e221e87239,0x381c06030381c0e,0x180c0e220180c42,0x381c06030381c0e,0x181c061c8180c20,0x181c06030100c06,0x380c06070180c0d,0x108c46020e0e406,0x28e40201008700a,0x1c85220149c81a0a,0xe0e402011c81a0d,0xe472381c1c87038,0x20ce46f1c1c8e472,0x108e472419ca1a72,0x988643051082e26,0x20c8039200e5060a,0x904c261e0f04c42,0x10c86432190c4824,0x98783c2220c7239,0xe61a83130f07843,0xf078261310cf439,0x20c863c1e0984c44,0xf106261c8f07826,0x218783c130f0723c,0xfc143321880663c,0x10c403f1f910143f,0xa4870d3910e0b04,0x806609048284029,0x804033100807e3f,0x806629198804033,0x28403f1f8fc403f,0x80143f050287e0a,0xfc4020100fc523f,0xa47e20148fc4020,0x8140d068347e04,0xc864538102804f8,0x418a65704824af0e,0x8640209028f453,0x814022b808ae2a,0x43c12320495c040a,0x24ae32880c8f432,0x4824af11]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_2 : List (List Nat) := [[w25,w79,w100,w149,w159,w172],[w79,w100,w115,w122,w135,w149,w159],[w100,w115,w122,w135,w149,w159],[w33,w100,w122,w135,w149,w159],[w79,w100,w122,w149,w155,w159],[w79,w98,w100,w122,w149,w172],[w79,w100,w122,w149,w159,w169,w172],[w79,w100,w122,w135,w145,w159],[w79,w81,w100,w122,w135,w149,w159],[w6,w79,w100,w122,w149,w159,w172],[w6,w79,w100,w122,w149,w172],[w79,w100,w122,w141,w149,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_2 : LevelN true n121_T 7 n121_d7_2 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x80120a049001240,0x24803f048fc1240,0x100800920102222a,0x241240048b88009,0x112060a1fbe87e0a,0x10e0e7a218a87e3f,0xfe242e1710cf478,0x28142a1f8fc7e2a,0xb87e0a1f828143f,0xfc54781f9e8f03f,0x347e0c170fcf42e,0x198cc371b8281a0d,0x28920a050281466,0xe06c371b8e0920a,0x80002051087042,0x3018041c028140a,0xc8400030180004,0x280400000086c03,0x2a2642050bc143e,0x281437330dc140a,0x1246e491b8281437,0xd86e371b8286e37,0x28140a1b8286e0a,0xdc844905028920a,0x1246e38211086c37,0xdc6e0a05124140a,0x28140a050287c0a,0x4504c0a051245e0a,0xd86e42050281449,0x28140a291481437,0xe1120a05224140a,0xe07038290e0a452,0x224a40a05148140a,0x148a40a291491252,0x224a40a290287052,0x148a40a05224140a,0x28140a050287c0a,0x291226052245e0a,0xfc14521b148840a,0x38140a05028143f,0x380c06070380c06,0xfc140a210180c43,0x180c0e1f8fc140a,0x287e06030381c3f,0x180c0e070fc0c06,0x281c06030381c0e,0x180c0e030280c06,0x180c06030180c04,0x281406068181c06,0x28140a054501513,0x28140a050fc7e0a,0x22886411f8fc880a,0x28140a050284c8a,0xfc140a051001440,0x281a0d06904143f,0x287e3f050287e0a,0x2287e0a208fc7e3f,0x114143f1f828143f,0x2287e8a05229140a,0x10c743a2190c743f,0xe8743f0180c7e3f,0xc063a1d0e87e3a,0xe874201d0ccc83a,0xe8063a018247440,0xc1c3a018e87515,0xe8743a050e8743a,0x80402010e8743a,0x180c00459188c8b,0x70020180c0400,0x80402010087000,0x80400030180002,0x4c02010080603,0xc06000080400,0x22c04020180c0402,0x403001180000,0x340115000000803,0x3000000600,0x8040a00000cc0a,0x180004060300866,0x1946c03018d80006,0xe0140a050e40000,0x45e2c0a178287c0a,0xe8863a8b0e8140a,0xc74331d100740a,0xe8743a1d0e8063a,0x2814261d0e8863a,0xfc740a1d0280603,0xe81403018e8743a,0xc063a1d00c143a,0xea2e0a1d0e8743a,0x28740a05028140a,0xc143a051007440,0xe8740d1d104063a,0x28143f1f828123a,0x104060322028140a,0xfc140a8c0e87443,0xc060a1f8fc140a,0xfc743a05028823f,0x1141403018281519,0xe87403050e8740a,0x1181402010080403,0x81a06030341446,0xe00c061c0080c06,0x80402010080402,0x180c02010080c06,0x80c06010080402,0x80446030181a02,0x180c0a010080c06,0x80c06030080c46,0x180c0d030380c06,0x180c06]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_3 : List (List Nat) := [[w78,w79,w100,w122,w149,w159,w172],[w48,w79,w100,w122,w149,w159,w172],[w79,w99,w100,w122,w149,w159,w172],[w37,w79,w100,w122,w149,w159,w172],[w14,w79,w100,w122,w135,w159,w165],[w14,w100,w118,w122,w135,w159,w167],[w14,w25,w79,w118,w135,w159],[w14,w79,w100,w107,w135,w159],[w8,w14,w79,w100,w122,w135,w159],[w14,w79,w100,w103,w135,w159],[w14,w79,w100,w122,w135,w159,w163],[w14,w31,w100,w122,w135,w159,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_3 : LevelN true n121_T 7 n121_d7_3 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0xcc143f1f828743a,0x380603070cc8040,0x108863a048e88643,0xea103a218388626,0x10c86431d0e81c43,0x1941c0e2190c1c0e,0x38ca07070381c65,0xcc143f1f828743a,0x380603070cc8040,0x3474391d0988426,0xea143a848388643,0x448403a070e88826,0xe41c0e8c0981c0e,0x38720e070381c39,0x42c14fd0510e340a,0xcc8040198e87426,0x28140a0700c060e,0xfc7e3f068e81a3a,0x381c0a05080140a,0xe87e0a1d028740a,0x38140a070387e3a,0x10c7e0d068381c0e,0x1007e3f1d0e8863f,0xc7e20198fc7e09,0xe8123a1f8fc7e03,0x10c7e0e1f828143f,0xfc7e20100fc8643,0x464743f1d0fc7e3f,0x1907e3f1d0fc743f,0xfc7e3f1f8381464,0x40201000041a61,0x40e49248040201,0x28140a1c804020d,0x41402008041401,0x1060040204,0x1249201008000201,0x124924947a3c6e37,0x12520498d91c9249,0x1249290249249249,0x1249249248292049,0x158b6562d96cde89,0x34b66f2d9bcb65b,0x80402068340402,0x16cac5b4916d225b,0x1581a5b069591a56,0x158b6562d8341a5b,0x341a0d06834140d,0x34de6f37c6cde6f,0x81a02068081a02,0x100804068341a0d,0x100804010080804,0x100802010080804,0x101a02010340804,0x341a0d068100804,0x80804379bcde6f,0x81a02020300804,0x10040d01034040d,0x100804020100804,0x40201068341a0d,0x80207008280201,0x40801060041a01,0x201008000200,0x4040106834de01,0x80804020100800,0x80804020100802,0x340804020100402,0x100804020340402,0x1cde07068341a0d,0x8180401010086f,0x34040d01034040d,0x100804020100802,0x41a0d068340804,0x40201008040200,0x3472010081c0207,0x8020106808020d,0x1060040204,0xdc6e01008000201,0x1249249249240e07,0x124924924a409290,0x3a249249]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_4 : List (List Nat) := [[w14,w25,w42,w79,w135,w159],[w14,w79,w110,w122,w135,w159],[w14,w43,w79,w122,w135,w159],[w14,w79,w96,w100,w135,w159,w167],[w14,w25,w79,w100,w135,w159,w167],[w14,w79,w100,w109,w122,w135,w159],[w14,w79,w96,w100,w109,w135,w159],[w14,w79,w100,w121,w135,w159],[w14,w79,w81,w100,w122,w135,w159],[w70,w94,w100,w118,w122,w135,w159],[w70,w79,w94,w96,w100,w135,w159],[w70,w79,w100,w118,w122,w146,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_4 : LevelN true n121_T 7 n121_d7_4 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x174ba0a2e828ba5d,0x1bcba6f2ea54ba0a,0xbcba2f2e8285e0a,0x17408962e828145d,0x28ba0a05174140a,0x174145d05034ba0a,0x258140d068341a0a,0x281a0a4b0292c0d,0x34de6f379bc1a0a,0x100804020281a0a,0x100804020080404,0x100804010080404,0x10080d010081a04,0x1c1a0d068340804,0x100404021bc0e6f,0x34040d01034040d,0x100804020081a02,0x341a0d020100804,0x10080402010080d,0x100804020100804,0x1740804020106604,0x1008040201c140a,0x286633198cc080a,0x112e0402028140a,0x1c6633198cc0804,0x100804021bc0e6f,0xcc6633020100804,0x9c08743a0e0e033,0x1bc92493789c4e04,0x703872379c8de6f,0x28040a468111a04,0xa41a29069cce602,0x1ec382b0e070de6f,0x70382b020ac087b,0x30381c0e070de1c,0x126364937870181c,0x1e07278379bcde6f,0x34381c01028040a,0x10086f3e8b81a2e,0x2340601018100801,0x10088d469180821,0x9c6633022340804,0x10080206008186f,0x10080402158088d,0xc0600008088d,0x100804468040290,0x2691a04020100804,0x234088d020108c04,0x1bc4e3319810088d,0x91a8d021591a04,0x1c91a3346834040c,0xc020300a344e8d,0x40601018040601,0x40201010080603,0x10080d010081a01,0x1bc0006030000804,0x100404021bc0201,0x34000603000040c,0xc06000080201,0x40200020040204,0x285e030080c0200,0x2802014a0280201,0x10180c022500402,0x40207000180c00,0xdc020a050281439,0xdc6e07460dc6e01,0xdc6e01020dc0837,0x16c6e371b8dc6e52,0x100837040dc6e9d,0x100820010100404,0x2010371b8100804,0x8040a020100804,0x6c040d148a41a9e,0xfd183f06010049f,0xc0203020fc023f,0xfd183f1fa31403f,0xfcdc3f1f8fc0e08,0xfc7e080447010a1,0xfc5e9d2d8fc7e3f,0x30183f1f810083f,0x4103f0180e3a3f,0x7e01]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_5 : List (List Nat) := [[w46,w70,w79,w100,w122,w146,w159],[w70,w79,w100,w122,w146,w167],[w70,w79,w96,w100,w146,w159],[w35,w70,w79,w100,w122,w146,w159],[w54,w70,w79,w100,w122,w135,w159],[w65,w70,w100,w118,w122,w135,w167],[w65,w70,w79,w96,w100,w135,w167],[w70,w79,w80,w96,w100,w135,w159],[w25,w70,w79,w80,w100,w135,w159],[w70,w79,w100,w114,w122,w135,w159],[w3,w70,w100,w118,w122,w135,w167],[w3,w25,w70,w79,w118,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_5 : LevelN true n121_T 7 n121_d7_5 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x41c035000d4001,0x28c7e3f5180c0604,0x200e07020301804,0x2801c0e500200201,0x1c1ca007039400e,0xe3c030e80c0e03,0x43a0300a90401d,0xc02030c0040618,0x580601018600271,0x40618009c40601,0x2840e010c0043a01,0x1ecf674508740f1c,0x4783a03018740e74,0x1ecf71f3a0750c1d,0x289420301a88e816,0x1ec06033a2840201,0x402033d8040274,0xfc0804530fc0803,0xfc083f020fc0804,0xfc08a31f8fc7e04,0x587e041f8100820,0x100804020fc0804,0xa452a1518fc7ea3,0x5810a18fa941020,0x100804020300804,0xfc5ea3020100804,0xfc103f040807e29,0xc7e011f8805208,0x2847e04008fc06a0,0x307e3f0180c0e3f,0x387e04020fc7e0c,0x207e01538047e3f,0x181c3f030387e1d,0x207e0e1f8fc1c3f,0x80b03f04285423f,0xc063f018fc7e3f,0xc060501960b003,0x40608018040403,0xc18030080c0403,0x1406000180c0004,0x23006024600c0605,0x2006030180c0603,0x206e371b8200402,0xdd56520402238aa,0x23c6e37478dc6e37,0xdc6e371b8dd1e37,0x2886e371ba893a4c,0x1cce80f3a1d0e837,0x1d138ab3a1d0e91f,0x8e873561d0e874,0xdc6e743a008e8a5,0x1008043d9d01085,0x2940804100080802,0x115e27020100804,0x2780402050100804,0x80408068a4520d,0x30180c060300808,0x10180c02010180c,0x316402020080804,0x2d15eaf02011660c,0xb81ab50100814af,0x41002010201a2e,0x80402018040608,0x2c0a0b02008108c,0x14040257abd1caf,0x10180c020080402,0x140a02000180c00,0xdd6c371b8dc1002,0xdc6e371ba3d1eaa,0xdc6e371b8dd1e8f,0xdc6e37514809837,0x16cb65b2d96c6ea2,0x8040f2dabcb602,0x81a5b5c16c0402,0x16cb6022d96c0402,0x8045b2d8080402,0x2be409d57808ba02,0xaf]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_6 : List (List Nat) := [[w32,w70,w79,w100,w122,w135,w159],[w3,w70,w79,w100,w122,w135,w163],[w3,w31,w70,w100,w122,w135,w167],[w3,w70,w79,w96,w100,w135,w167],[w3,w25,w70,w79,w100,w135,w167],[w70,w79,w100,w122,w135,w165,w172],[w49,w70,w79,w100,w122,w135,w159,w172],[w49,w70,w79,w100,w122,w135,w159],[w79,w100,w122,w135,w143,w159],[w25,w70,w118,w135,w159,w167],[w70,w100,w118,w122,w135,w159,w167,w172],[w70,w100,w118,w122,w135,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_6 : LevelN true n121_T 7 n121_d7_6 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x1408070080c0601,0x300802010080a07,0x8000603000080c,0x80e07010080a05,0x140205010080e1d,0x140a05000140407,0x140a01000080a05,0x1c0402428140a01,0xdc0e075d8dc0e37,0xdc3a371b8dc6e37,0x1d0e8371b8dc0e07,0x1d0e873079d0e874,0x1d0e8730103c0402,0xdc6e743a2940402,0x1ecf67b3d9d0e485,0x1ecfc0f3d9ecf67b,0x1ecf60207808047b,0x1f8f67b3a1d0f67b,0xdd5eb301008f67b,0x2785eabc6f20,0x12492050080402f2,0x28140a0281c7805,0x157e3d028141405,0x140a00028140a00,0x1c0a0a028141a05,0x1404010180c02f3,0x1016020282c040e,0xc0600010180c,0x300140a038140a08,0x8040a05028140a,0x34080c060100402,0x80c06010340c06,0x804021c0180c38,0x80c06010080402,0x80402030180402,0x300c06020080c06,0x100402030180402,0x180404030300c06,0x180c06068181c06,0x2746e9d1bb080c06,0x2748ec20d275849d,0x3093a9d6127492c2,0xdd66c24eb093a08,0xdc921a1b8dc6e1a,0xdd3a081bc6d22f4,0xdd2237598de409d,0xdc34081b9246e49,0x686e1a0d0dc3408,0x2093214e9246eb5,0x3101eb324c88929d,0x2892370ca75ec0f,0x1247649248206f23,0x124928f478ec92f7,0x749321239249249,0x124924924c909249,0x1249249050749249,0x1243a49249264d25,0x3c9208]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_7 : List (List Nat) := [[w20,w70,w100,w118,w122,w135,w167],[w70,w100,w118,w122,w135,w159,w167,w174],[w25,w70,w79,w118,w135,w159,w172],[w8,w70,w79,w100,w122,w135,w172],[w8,w20,w70,w79,w100,w122,w135],[w70,w79,w99,w118,w122,w135,w159,w172],[w70,w79,w100,w116,w122,w135,w159,w172],[w70,w79,w100,w116,w122,w135,w159],[w70,w84,w100,w118,w122,w135,w159],[w70,w79,w100,w111,w122,w135,w159],[w70,w79,w100,w122,w135,w163,w172],[w31,w70,w100,w122,w135,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_7 : LevelN true n121_T 7 n121_d7_7 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x2249208249251e08,0x12492492492492c5,0x74929d239249249,0x283a49249249249,0x746e190ec889249,0x34ac562b30c6e19,0x16cac5b633181a56,0x35f40d1f8341a56,0x3414022d808b63f,0x3001ec0604853ac0,0x341a0d06835800f,0x201a0d068081a02,0x140a0a06834100d,0xa05028147a0d,0x202028140a05,0x341ac00280402fc,0xa00028080a05,0x1900d000001000,0x140c00030000000,0x3f4020d068000005,0x140a05030280524,0x80a0d030024afe,0x1c1a0d018040601,0x3024d236002c0a0b,0x341a02028081ac0,0x180c00020301804,0x1240c02028140400,0x1243a49249240c0e,0x1240c0b248389249,0x124924924924a437,0x1240c06249253a48,0x40601249243a08,0xc08000000000,0x340006010001000,0x400030000d,0x5028000005,0x402017f8000200,0x341a05038f00a05,0x7a05010140a0d,0x140a05000140a05,0x1249249248140a02,0x400923b939243a49,0x12492490381c7649,0x1c9208248749249]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_8 : List (List Nat) := [[w70,w79,w100,w104,w122,w135,w159,w172],[w70,w79,w100,w104,w122,w135,w159],[w25,w42,w70,w79,w135,w159,w172],[w11,w70,w79,w96,w100,w135,w159],[w25,w70,w79,w100,w135,w159,w174],[w11,w25,w70,w79,w100,w135,w159],[w70,w100,w109,w122,w135,w159,w167],[w70,w96,w100,w109,w135,w159,w167],[w70,w79,w96,w100,w135,w154,w159,w167],[w70,w79,w96,w100,w135,w159,w167,w170],[w70,w79,w96,w100,w135,w159,w167,w172],[w70,w79,w96,w100,w135,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_8 : LevelN true n121_T 7 n121_d7_8 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0xc0202028364f01,0x1d980d068340601,0x81ac00e8380e05,0x301804068340405,0x140400030180004,0x28140a198280405,0x28ba0a05028140a,0x2d59acd06834145d,0x2a060a208296a0a,0x30180022e808ba0a,0x34140d6003d800f,0x350080d06acc14b3,0x27c0804100080402,0x103e1f020201a0d,0xa4520d05008040a,0x30c4020100a4520d,0x35452293e9f586c3,0xb8181c170a4382e,0x100404170b8380c,0x8142e1cb018002,0x305c7d170b804b5,0x804d602030fa7d,0x341a7d06011ac02,0xb81a0a010081408,0x1f4fa7d170b81a2e,0x30d867d3e9f4fac3,0x1c184c2170b986c3,0xdc6eda6d1d0e827,0x309849d6130984c2,0x1184c20430984c2,0x10360461010081b,0x3db620101cce6c2,0x368e874139c184c2,0x1184c24eb0984da,0x30984371bb08081b,0x1036046130810c2,0x36c4020399cd8404,0x7c661f1987c080f,0x11bc1f0d89ce027,0x1cc34199403ce504,0x1cc1a2914834520d,0x1cce874399ce0a73,0x3001e726012492c0,0x298cc60e070e60f,0x1cc1aa506b00e60a,0x341e0d0683ce6c9]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_9 : List (List Nat) := [[w20,w70,w79,w96,w100,w135,w167],[w70,w79,w96,w100,w135,w159,w167,w174],[w25,w70,w79,w100,w135,w167,w172],[w25,w70,w79,w100,w135,w159,w167,w174],[w21,w25,w70,w79,w100,w135,w159],[w70,w83,w100,w122,w135,w159,w167],[w70,w81,w100,w122,w135,w159,w167],[w48,w70,w100,w122,w135,w159,w167],[w70,w78,w100,w122,w135,w167,w172],[w48,w70,w79,w100,w122,w135,w167,w172],[w48,w70,w100,w122,w135,w167,w172],[w70,w79,w99,w100,w122,w135,w167,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_9 : LevelN true n121_T 7 n121_d7_9 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x1cd80730783ce874,0x12492c9399cce6c5,0x2994ca0e0701008,0x2943419940341a0a,0x70381c0e0358629,0x707a3d0e071801c,0x1ec381c83870fc1c,0xe5804990925807b,0x28152907b001e78,0x71661c59834380d,0x7149220683c1a0d,0x305c1c06035862e,0x20380d020080404,0xb85c0a010085c0d,0x705cd5068b8380d,0x325922e170705c29,0x1892060e0b8382e,0x1892371b8180c06,0x180c0b031240c06,0x180c06031249249,0x140201000180c06,0x200a05028206e37,0x201008028140405,0x140a00028140a05,0x140ac0028146e37,0x40200010141c05,0x140a0002a925005,0x4200001028140a00,0xf09249028040201,0x1580c0600158005,0x140a00028140a73,0x158109038147805,0x158005029249239,0x14020100c280001,0x140a00028165273,0x358124604aa1605,0x6814e605]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_10 : List (List Nat) := [[w79,w100,w122,w135,w147,w159],[w4,w48,w70,w100,w122,w135,w159],[w47,w70,w79,w96,w100,w135,w172],[w7,w70,w79,w100,w122,w135,w159],[w60,w79,w96,w100,w135,w159],[w7,w70,w79,w96,w100,w135,w159],[w67,w79,w96,w100,w135,w159],[w70,w79,w86,w96,w100,w135,w159],[w48,w70,w79,w96,w100,w135,w159],[w70,w79,w84,w96,w100,w135,w159],[w63,w79,w100,w125,w159],[w25,w48,w70,w79,w100,w135,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_10 : LevelN true n121_T 7 n121_d7_10 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x3018041c0e07038,0xe00006070180004,0xe000380700c060e,0x301838020e07000,0x380006030000838,0x700e0700c060e,0x100006030007000,0x80e0600c060e,0x40200c1800,0x300090000e,0x140005028980a03,0xa05291480a05,0x3198cc0393018001,0x341a0a051c9800a,0x20d070d41a0d06c3,0x20c72390783d0a85,0x40a010282010c0,0x140405038140805,0xa04028300a1f,0x140200028140005,0x1008040207c3ede,0x100804020100804,0x104004020100804,0x100804020100804,0x7c3e1f0f8100804,0x349a4d2728a452e5,0x1008040601008d2,0x7c3e04020100804,0x3943e1f0f87c3e1f,0x100402020a5ca29,0x7c3e0404010089f,0xa41a1f010083e04,0x3784e810f87c1a29,0x10081f0f87c3ede,0x100804020100804,0x104004020100804,0x100804020100804,0x7c3e1f0f8100804,0x39c4ee7730a452e6,0x100804060100872,0x7c3e04020100804,0x3983e1f0f87c3e1f,0x80802020a5cc29,0x7c3e1f0f87c4e70,0x103e1f02020101f,0xa4520d0f808041f,0x7c3e044f86c080d,0xa4080201010e673,0x93c040f87c0829,0x201a08148341402,0xa45220100201a0d,0x1052291c8e58128,0x201020100080802,0x205229249259220,0x814040f87c0808,0x341a29148353c02,0xc8181c0e0353e1b,0x30640c19030640c,0xc81832048301232,0x283e230f828640c,0x59d65704824ae14,0x283e570f95c2ceb,0x15c12092b87c141f,0x4a62465068e41209,0x5c2e]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_11 : List (List Nat) := [[w25,w48,w70,w79,w100,w135,w159],[w5,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w115,w122,w135,w172],[w70,w100,w115,w122,w135,w172],[w79,w100,w122,w135,w148,w159],[w16,w70,w79,w81,w100,w122,w135,w159],[w70,w79,w81,w100,w122,w135,w159,w172],[w70,w79,w81,w100,w122,w135,w172],[w20,w70,w79,w81,w100,w122,w135],[w6,w48,w70,w79,w100,w122,w135,w159],[w6,w48,w70,w79,w100,w122,w135,w172],[w6,w37,w70,w79,w122,w135,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_11 : LevelN true n121_T 7 n121_d7_11 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0xe472391c830720c,0x100402020e472c0,0x341402012d45c2e,0x201a0d04034102e,0x2905c2e603007239,0x2c0a01028040ac0,0x141a05010140e05,0xa00028100a0c,0x358005008000a05,0x2882ee443b9100d,0x3309249050281513,0x124140a0502998cc,0x991088601251088,0x287a3d050280a0a,0x74140d068003a00,0x221dc88771249288,0x22092ee443b910ee,0x28920a444501441,0x330920a442211088,0x124140a248281449,0x220920a249249249,0x28920a050281449,0x221101d248751088,0x2201449442209249,0x8041d052201488,0x80c060100402,0x80603010000c06,0x804021c0000038,0x180c02000080402,0x80603010080002,0x100002000000402,0xc0402000100c06,0x300000020080403,0x1c00000080803,0x6000000c000d,0x194780502c581006,0x1041008050200a05,0x280a050502a2e0a,0x3d1eb3014cc,0x21800a050287265,0x281000000000008,0x20100800000140a,0x201000003219008,0xe40a05040141005,0x140ac0068163039,0x141a0d068140a05,0x14000100c640001]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7_12 : List (List Nat) := [[w48,w70,w79,w99,w100,w122,w135,w159],[w41,w48,w70,w79,w100,w122,w135,w159],[w48,w70,w75,w79,w100,w122,w135,w159],[w70,w79,w100,w117,w122,w135,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l7_12 : LevelN true n121_T 7 n121_d7_12 :=
  levelStep_fast (nl := 58) (nx := n121_x6) (hintWords 512 7 [0x4ac140d038081a0b,0x816c09580840c0,0x256c095469800b,0x80a05068141a06]) n121_cfg n121_l6 n121_len6 rfl (by decide +kernel)
def n121_d7 : List (List Nat) := (((n121_d7_0 ++ (n121_d7_1 ++ n121_d7_2)) ++ (n121_d7_3 ++ (n121_d7_4 ++ n121_d7_5))) ++ ((n121_d7_6 ++ (n121_d7_7 ++ n121_d7_8)) ++ ((n121_d7_9 ++ n121_d7_10) ++ (n121_d7_11 ++ n121_d7_12))))
theorem n121_l7 : LevelN true n121_T 7 n121_d7 := (LevelN_append (LevelN_append (LevelN_append n121_l7_0 (LevelN_append n121_l7_1 n121_l7_2)) (LevelN_append n121_l7_3 (LevelN_append n121_l7_4 n121_l7_5))) (LevelN_append (LevelN_append n121_l7_6 (LevelN_append n121_l7_7 n121_l7_8)) (LevelN_append (LevelN_append n121_l7_9 n121_l7_10) (LevelN_append n121_l7_11 n121_l7_12))))
def n121_x7 := toC16 n121_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len7 : 148 = n121_d7.length := by decide +kernel
def n121_d8_0 : List (List Nat) := [[w70,w79,w100,w122,w135,w159,w167],[w70,w79,w96,w100,w135,w159],[w25,w70,w79,w100,w135,w159],[w40,w70,w79,w96,w100,w135,w159],[w25,w40,w70,w79,w100,w135,w159],[w70,w79,w92,w100,w122,w135,w159],[w70,w79,w100,w123,w135,w159],[w70,w79,w100,w105,w135,w159],[w70,w79,w93,w100,w122,w135,w159],[w74,w79,w100,w122,w135,w149,w159],[w79,w100,w118,w122,w135,w149,w159],[w31,w79,w100,w122,w135,w149,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_0 : LevelN true n121_T 8 n121_d8_0 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 256 8 [0x301030103010301,0x117030103010301,0x118050518010017,0x201040502050401,0x1c1b191a1a1a1a19,0xf0f000606001b1c,0x1d0f0f1d0f0f050f,0x6001b0f1c1c0f1b,0xa191a0505190006,0x600021a0b050205,0x41b1c05051b0006,0x5000c1c04050c05,0xe050d001d000517,0x40f0f050e000d05,0x202040204020402,0x1e041e0204020202,0x1f1f040204020402,0xf0f0d0a02020a04,0x9101f0f0f0f0f0d,0x1f041f041f041f04,0x20a020a020d020d,0x209020c200d200d,0x101f090c090c090c,0xc090d0c090a0c10,0x2020c020c090c09,0x90c09020c020202,0x13020a020c020c02,0xf0d09090d140a02,0xa020d020d0f0f0f,0x4090d090d020a02,0x404040202020404,0x204040404040404,0x404040a04020202,0x404040d04040420,0x204041604040427,0x20402040f020202,0x420020402020202,0x1202040204040204,0x2802022804040404,0xf0f0f0f0f29290f,0x4040404040c0404,0x2802290228040404,0x429202920022802,0x40c040c0c0c0c0c,0xc0c0c0c04020c02,0xc0c0c0c0404040c,0xc040c0c0c0c0c0c,0x2020c040202020c,0x2a0c0c040a0c0202,0x2b0c0c040d0c0c04,0x2020c04160c0c04,0x4020202020f0202,0x20c04020c042a02,0x28020f02282c0204,0xf0f0f2d2e2e2d0f,0x280228022e022d0f,0x1102022e2d2e2d02,0x202020202020202,0x202020202020213,0x202020202020202,0x1102021102020202,0x202040202020202,0xc0c040202020202,0x70a070e07040c0c,0x202020f0f07220f,0x204020202020202,0x20d0202020c0202,0x21d0202020e0202,0x202020202220202,0x202020202020202,0x40c040c04020202,0x40e0a0e0a0c040c,0x402020202020402,0x902040902040209,0x1302040204020904,0xd040c0c04130202,0x40f0f0f0f0d0e0e,0xd020d02090c0210,0x40c040213021302,0xd0e0d0c040c040c,0x20202020402040e,0x1202040204020402,0xa02040204021104,0xd040c0c040a0202,0x40f0f0f0f0d0e0e,0xd020d02090c0210,0x40c04020a020a02,0xd0e0d0c040c040c,0x320404321104040e,0x402320932040432,0x3204320432023204,0x432320404040404,0x3232043211043211,0x1407141407040404,0x3304040c0c04040a,0x322607230733070e,0x43232023202320a,0x3202040c0c0c0c04,0x3232320e3232320d,0x43232223232321d,0xe0e3304320c0c10,0x40c04140a140a33,0x330e330c040c040c,0xa0a0a0a0202020e,0xd330a320a320a33,0xa0d0d0e0a0e0a0d,0xa360a020202020a,0x2260a0a0af20a0a,0xa0a0a0a02020238,0x2380d0a0a0d0a0a,0xa0a383838383802,0x20d020d020a0a02,0x20a380202020a02,0xa0a0d0a0a0d020a,0xa0a0a0a3e0a0202,0xa0df30a0d2f0a0a,0x23802023602420a,0xa020a0202020202,0x20d0d0d0d0a4646,0x3838f43838020202,0x202020202020238,0x2020202f5560202,0x202020202020202,0x212330202020202,0x202020932020202,0x202020d0202020d,0x202020202f60202,0x202022602020212,0x2460d460d0202f7,0xa460a0202020202,0xdf80d0d020d0246,0x202020202020d0d,0x20202020202020a,0x1233020202020932,0xd0202020d020202,0x202020202020202,0x26020202f9020202,0xa02660202020202,0x20d0d0d0d0a4646,0x3838fa3838020202,0x202020202020238,0x202020202020202,0xd460d0202020202,0xa02020202020246,0xd0d020d02460a46,0x20202020d0d0dfb]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_1 : List (List Nat) := [[w42,w79,w100,w122,w135,w149,w159],[w77,w79,w100,w122,w135,w149,w159],[w79,w100,w122,w135,w149,w159,w167],[w4,w79,w100,w122,w135,w149,w159],[w47,w79,w100,w122,w135,w149,w159],[w79,w96,w100,w135,w149,w159],[w25,w79,w100,w135,w149,w159],[w79,w98,w100,w122,w135,w149,w159],[w79,w100,w122,w135,w149,w159,w169],[w6,w79,w100,w122,w135,w149,w159],[w36,w79,w100,w122,w135,w149,w159],[w79,w100,w122,w149,w159,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_1 : LevelN true n121_T 8 n121_d8_1 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x198140a050080402,0xcc1432330c81433,0x341c66070281a0d,0x8040201028cc0d,0x198700a05198700a,0x8040a050e0140a,0x28140a05008cc02,0x8043806828140d,0x2814381c0e07038,0x9f80a050281402,0x8140201034040d,0x81402050e00402,0x8140a06828140d,0x28140a050f81402,0x35fa0a068bc140a,0xe00436010d8140a,0xe00438050e07038,0xc8ca331c0287002,0xe01a65198e06465,0xe0ca0e1c3f81c38,0xe004381c0e0120d,0xe04c381c0987002,0xe0ca651c0e07038,0xe07038328e07065,0xe07038130e07038,0xe07065328e07038,0xe04c38328e07065,0xe070381c0e07038,0x1944c2632994ca65,0x1944c6521098ca26,0x1944c2432898de24,0xe08426131084824,0x7070387d0e1e838,0xe0000603000e01c,0xe070713880c0671,0x988426210e00026,0xe2001c0e3fce026,0xce271000180c00,0xe00000211c47003,0xe01400010001442,0x1c4e000030180002,0x42388700603,0xcc0032000cc841c,0x220b80c641c,0x5c00170040a0217,0x1a00070001a00,0xce200001c4060e,0xce20001000e203,0xe070381c0e00002,0xe00400010e01400,0xc800323e8cc000a,0x1c00068006638,0xe0063800034000e,0x1fc7003010002402,0xe070380b8e00103,0xe0fa7d1c0e07038,0xc7038000180c00,0xe000381c1fc7003,0x1f4fa381c0987038,0xe00006030007038,0x70381c00c067f,0x2040006030007000,0x84823e80c067f,0x223780cfa00,0x3000900104,0xe014420b8988403,0xcc840a130087002,0xe46626190e46439,0x388505070984c0d,0x984c42048344c39,0xe07026130088402,0xe470381c0e07038,0xe07238120e4f439,0x9884381c0987026,0xe473063d0987038,0x9872261c0e4707a,0xe084261c0987026,0x9872391c8e47026,0xe484261c8987226,0x987226130987226,0x9884261cc1c4c26,0xcc8426130984c42,0x280402050cc7012,0x80438068e0400d,0x2415061c3fc7012,0x48660d198cc1a09,0xcc2433090800402,0x480402068081a12,0x28040a090080402,0x420400d090784002,0x82402090803c0d,0x78120a048c81232,0xc8120d190241432,0xa81232010240409,0x81409190246509,0x24120d7e02804f5,0x400702a01008700d,0x8040d01034f438,0x8142a01008042a,0x241a2a04824040a,0xa8047a048241b0a,0x430150b050281402,0x28140a86828700a,0x28140a050280402,0x8043806828140d,0x2814421c1087036,0xc81432050cc140a,0x38140a06834660a,0x241a0a06838150e,0x28040201008140a,0x8140a010080436,0x81a0206808140a,0x86c02010081402,0x340402050284c02,0x8040a05034140a,0x28140a050287c0a,0x43c4c0a050345e0a,0xd8044205028140d,0x1181402010080402,0x80006030001446,0xe000001c0080603,0x80400010007002,0x80402010080438,0xc0402000180c00,0x4c02010080403,0x402010080402,0xc0602010000c06,0x88c00000280402,0x80002000480433,0x81a03048086402,0xd004400000,0x34000200008000d,0x80403018000003,0x80602000080111,0x280002050002402,0x28700a05002240a,0x640a19800140a,0x38000d000cc1432,0xc1400068001c00,0x80036018080002,0x28140a010081402,0xe0000603000140a,0x9800001c0d80603,0x40a05008140a,0xc060a010000c06,0x80400050286c02,0x280006030004c02,0x143e0500c060a,0x2f0500c1400,0x28000a00452260a,0x80402018000003,0x80438010080438,0x246402010080402,0x82433010080402,0x80515068080402,0x80402048340402,0x80402010080402,0x118140201008040a,0x81a0d068341446,0xe070381c0080402,0x80402010080402,0x80402010080402,0x80402010080402,0x88c0d230344c02,0x1181402010080402,0x341a02068088c0a,0x80402068341a26,0x2440fd7dbe1e602,0x98420e070844009,0x3a2d07134120501,0x4281209840822e0e,0x84420e070844220,0x4604d1489c421e26,0x381c21104641c0e,0x244009048804209,0x844c09070384009,0x38420e070844c0e,0x120904838220e]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_2 : List (List Nat) := [[w14,w74,w79,w100,w122,w135,w159],[w14,w79,w100,w118,w122,w135,w159],[w14,w31,w79,w100,w122,w135,w159],[w14,w42,w79,w100,w122,w135,w159],[w14,w76,w79,w100,w122,w135,w159],[w14,w44,w79,w100,w122,w135,w159],[w14,w79,w100,w122,w135,w159,w167],[w4,w14,w79,w100,w122,w135,w159],[w14,w79,w96,w100,w122,w135,w159],[w14,w79,w96,w100,w135,w159],[w14,w25,w79,w100,w135,w159],[w14,w34,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_2 : LevelN true n121_T 8 n121_d8_2 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x1c08071781c0807,0x340e070381c0e0a,0x2814070501c140d,0x345e071781c142f,0x100e0a050281a0d,0x34080a0601c180a,0x341a0e03838140d,0x2814078d0281407,0x281a0d069bc1a26,0x281a0a038280e0a,0x28de073781c1a07,0x341a0d050281a0a,0x341a0a068281a0d,0x28140a05034140a,0x230de8c05034140d,0x101a0d010081a6f,0x34080206808220d,0x291a8d050841a21,0x239188e460080402,0x341a0d01034de0d,0x291a8d05034140d,0x46cde6f068341a0d,0x2341a0d011bcde6f,0x470ac0d46834040d,0x81a02068081a02,0xa3a0406a34040d,0x100409060351a0c,0x81a0d068081a0d,0x4781a0d010981a0d,0x291a0d468341a02,0x341a0d06a34148d,0x8080d108340802,0x81a070381c0e0d,0x8148d4681c1a02,0x3520074981c0402,0x10040d06808140d,0x2341802048301a8d,0x341a0d0147c080d,0x341a02068341a02,0x341a26068340520,0x2340e0d4a0341a02,0x1c1a0d06834148d,0x351a6f3781e426f,0x34040d010351a02,0x2341a02068081a02,0x351a0a468291a0d,0x1bc14044a0341a0d,0x1b8de6e05250080a,0x28140a06834146f,0xbcdc0a17828140a,0x28140d068345e6e,0x31280c05011280a,0x2501c0a06834080a,0x1bc140a4a0341a0e,0x34140a378281494,0x28140a06a501a0d,0x1bcde0d050281a0a,0x28140d05028de6f,0x341a0d06c88140a,0x281a0d05034140d,0x34140a050281a0a,0x100804020281a0a,0x100804020100804,0x100804020100804,0x100833020100804,0x10080c020100804,0x100804918340804,0x100804024901404,0x340804020cc0804,0x100804138100804,0x24080a038280e26,0xcc6604020100804,0x10de073781c6633,0xcc6604050100804,0x10140a050286633,0x100804020100804,0x100804198cc6633,0x100804020100804,0x100804020100804,0x106604020100804,0x101804020100804,0x280804020340804,0xcc0804020100804,0x100804068100804,0x281426020100898,0x10080402010140a,0x1bc6633198cc0809,0x10080402264de98,0x286633198cc080a,0x10080402028140a,0xcc6633020100804,0xc02030080c0233,0xc0601018040601,0x6002010c0042e22,0x100222008100201,0x484df1b379bc4401,0x1800980e070de6f,0x1bc0226379bc0006,0x4944e26132404c90,0x180c0037c98381c,0x29206f008052000,0x1a6f050041a01,0x700201480000c06,0x700801060040890,0x5c00010b804000c,0x1a01070041a00,0x40801379bc020e,0x1bc026f00884446f,0x28026f3781c2204,0x4146f068041a6f,0x10de0c00830fa04,0x1c01070001a01,0x406010b9bc020d,0xc02030080c0203,0x402381100c0601,0x1bc0e6f3781c0201,0x18006f039f40e6f,0x1bcde013781c0006,0x1bcfa7d379bc4c6f,0x4de0003018006f,0x240000603000de01,0x201001f40201,0x100804020100804,0x100804020100804,0x100804020100804,0x106604020100804,0x49c0804020100804,0x2351a0a02010de04,0x24080902010080a,0x1bc1a33198340804,0x10180402264de27,0x106604020100804,0x9c0804020340804,0x101a04130100804,0x340804048101404,0x234148d052341a8d,0x100804198100804,0x10080902010080d,0x10660d198341204,0x100804021bc089a,0x782420050101a04,0x1be5004138104e04,0x801a0a068341404,0x284e6f929bc1a6f,0x101a04198101209,0x341a0d0689c0827,0x34400d068281a0a,0x30120c048301820,0x301a0c37830540c,0x30560c048a8120a,0x241409060241899,0x241a0c04828181e,0x4701a0a04830120c,0x34120906c88140d,0x341a0d4c9be4c6f,0x241a0d05034140d,0x10080402008120d,0x100804020100404,0x100804020080404,0x100804010080404,0x10046f020100404,0x10080c02008de04,0x81a04020083c04,0x26c0804010340804,0x8040d4d8100802,0x341a0402010080d,0x10de6f379bc1a0d,0x34080d020100404,0x81a02068081a02,0x100804020100804,0xd068341a04]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_3 : List (List Nat) := [[w14,w79,w100,w122,w135,w159,w169],[w6,w14,w79,w100,w122,w135,w159],[w9,w14,w79,w100,w122,w135,w159],[w70,w79,w94,w100,w122,w135,w159],[w70,w79,w100,w122,w146,w159],[w65,w70,w79,w100,w118,w122,w135,w159],[w65,w70,w79,w100,w122,w135,w167],[w65,w70,w79,w96,w100,w135,w159],[w70,w79,w80,w100,w122,w135,w159],[w3,w70,w79,w100,w118,w122,w135,w159],[w3,w31,w70,w79,w100,w122,w135,w159],[w3,w70,w79,w100,w122,w135,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_3 : LevelN true n121_T 8 n121_d8_3 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x40601018040601,0x806030080c0203,0x100201008040202,0x4080106804220d,0x340402068841a22,0x180c00052351a0a,0x1bc1a6f00804de00,0x234de0d068041a01,0x18000206a34040d,0x340226068340006,0x18000d068081a02,0x2351a01008280006,0x10020c00ca41a04,0x4020004834188d,0x34020d008340000,0x10020d050041a00,0x40801050045e01,0x1bc140a00ca8140a,0x30140400828140a,0x1a01020281801,0x34020d00038020e,0xc02030080c020d,0xc0601018040601,0x28020100804142f,0x28140a050281a0d,0x4026f000180c00,0x34140a068281426,0x4140a000180c00,0x180c00130341a0d,0x4000a008041400,0x4080105000020a,0x100204008100204,0x4de04020053204,0x280804008340804,0xcc0004008100804,0x300801068000801,0x40601018040601,0x1006030080c0203,0x281401008040233,0x80402010140a,0x980201130000c06,0x80a020100804,0x280201050000c06,0x40804000180c00,0x40200048100804,0xc0804018100800,0xc08030100c0803,0xc08030200c0802,0x4406710180c0604,0x1008030180c0603,0x2703a0795a700e04,0x1c1c03020301804,0x743a03018740e03,0xc04070100c1407,0x30180c01810080b,0xc1c030680c0803,0x3c061d01834060e,0x3258040100c1e03,0xc1c0e018102c0c,0x1018034e00c062f,0xc060c0180c0803,0x440821500100603,0x8540045004408a0,0x102c04020102204,0x280080e08810420e,0x765a2f500440816,0x383a0406030082f,0x743b2f0e8765c0e,0x102c0c064c00816,0xbc2c2f988381c2f,0x30080c02030081d,0x201c26070741804,0x20112b4e0201002,0x40402010081e0f,0x802020100c0802,0x7c3e08990080602,0x20112d548201aa8,0x91802010081a0d,0xc0203020080202,0x91802012302402,0x80402038081002,0x20113304270046e,0x274b602010080402,0x301802010100802,0x41003030180602,0x6002180c0040401,0x406010780c0203,0xc02030080c0203,0x60061800cbce218,0x43a03008743001,0xc02030c0040618,0x580601018600271,0x40618009c40601,0x80218008740401,0x1d1381d03ccd3807,0xc0c06019d0f67b,0x1ecf7343a0750c1d,0x28806060300ce816,0xc0c0601a700201,0x402033d8040274,0x100804020100803,0x10080f02010092c,0x100804020100804,0x280802010080404,0x126020020100804,0x8041e068100804,0x80804090080802,0x80802020080804,0x808ad010080404,0x580402010100820,0x100804010080804,0xa538ad010095a04,0x213934528204029,0x100804060100816,0x95a04020100804,0x200408010200429,0x100e04020204029,0x100407020100e04,0x440811020080e04,0x2b81c04020100804,0x102211020382204,0x2bc0e04020103a11,0x1c080c060115e07,0x1c441d03ac00e0e,0x1c04af0501c3a22,0x3018040202c5e02,0x381a0702010180c,0x3c0e0d580380e0e,0x101e1d0901c04b1,0x385e049b0301935,0x115e2f578bd5e0e,0x30080c02030080c,0x2300408070981c1d,0x804020103d18af,0x140402010100405,0x7d5137012300402,0x81a8c54835501f,0xc0203020080202,0x80408460082402,0x8dc02010080e02,0x804af57ce11caf,0x1005392d8080402,0x40c060080404,0x80a050e8000c06,0x167402038080405,0x80e02010080802,0x804020381c0e07,0x2e81ab90f87c0e02,0xc0601010081a07,0x804020101c0401,0x80401008180c,0x4ec0a02010000c06,0x1c0e02130740405,0x80e02010080402,0x8040703cf03a07,0x600e18028603001,0x143005078600e05,0xa74029d00a18,0x143005000600a71,0x41e0f0c0140a02,0xc02030080c0203,0x1c40601018040601,0x80a18008003001,0x4e15e070e8080205,0x1d0f67b3a2be7807,0x990c1d000180c00,0xe93e3d9ee7a74,0x2bc0a05510000c06,0x140a74000180c00,0x2814007b]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_4 : List (List Nat) := [[w3,w70,w79,w96,w100,w135,w159],[w3,w25,w70,w79,w100,w135,w159],[w70,w79,w100,w122,w135,w150,w159],[w70,w79,w100,w122,w135,w159,w165],[w70,w74,w79,w100,w122,w135,w159,w172],[w61,w79,w100,w122,w135,w159],[w70,w100,w118,w122,w135,w159,w167],[w25,w70,w79,w118,w135,w159],[w70,w79,w100,w107,w135,w159],[w26,w70,w79,w100,w135,w159],[w18,w70,w79,w100,w122,w135,w159],[w8,w70,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_4 : LevelN true n121_T 8 n121_d8_4 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x4d40804020100804,0x100804078100804,0x100804020100804,0x101404010080402,0x340804020800804,0x80802020080402,0x80402010100404,0x80804100080802,0x580402010080804,0x804be020100804,0x9d5e20148a55ebe,0x300804139c95f3d,0x100804020100804,0x97c02148097c04,0x1052201488004be,0x30180c02030180c,0x4d8180c020301804,0x81804078301804,0x30080a060080402,0x81a0c06010540c,0x10040c010100402,0x10080c06030180c,0x30180c060301804,0x10040406030180c,0x80802010080402,0x8180401030082a,0x4e404be0b0080402,0x21c5c2e438bd7c02,0x21c2c7857cf82caf,0x97c025f0085c02,0x181c061721c5c87,0x380c0e030340c0e,0x380c0e030181c06,0x100c02030100c06,0x280c06030180406,0x28140a050281a0d,0x381a0e03018140d,0x341a02030380c0a,0x34140a078180c0f,0x180c0a06834140a,0x180406050381a0e,0x340c06050081a0b,0x381a0e03018140d,0x301c04030300c04,0x381c06050180c0a,0x181406030180c06,0xc020e030280c0e,0x40601018040601,0x5e4030080c0203,0xbc0a0517804011a,0x100a02028100201,0x68341a0d0280401,0x18000a0a050140a,0x3c0a050783c0006,0x80a0f0284c1e0f,0x50140a0a0281e0f,0x28140003018000a,0x14140a0d0280a05,0x1800020d02c0a02,0x280a05050280006,0x100a0c028101414,0xb3f028001814,0x340a0e02834001d,0xc020a050141c00,0x2814f3051040601,0x281a0d0101c0407,0x18003305028660a,0x167e05050280006,0x28140a038983a0a,0x500140e0281c1c05,0x301800a068358141,0x28140a6001d8007,0x28140205008140a,0x34140d0fb043ec1,0x8080d06874141d,0x100402010080404,0x128402020080802,0x4c0404010100411,0x10180c0204c0402,0x3c1e0f068381c0d,0x8260c0104c080f,0x4c041301034040d,0x30080c020300802,0xdc1c0d070341804,0xdc6e1a1b8dc6e37,0x1246ec21b8643437,0x4cc10378da39e837,0x2386e1d1bce11c37,0xdc34c20d0686e37,0x1246f434e869841a,0xdc1037040dc9237,0xdc161a1b874141a,0xdc34c21b869841a,0x7434081b9246e49,0x68341a1b8681037,0x686e0b0d0dc281d,0x658408610658449,0x51092c20cb0832c2,0x1268e49a30209345,0x8c041f07b101e1d,0x3c3e0f0f88c4602,0x7c46560f84c461f,0x3d3a1f4e87c460d,0x80413010081e02,0x47170f5010342602,0x5026029c8093a02,0x3c1e0d0783c1a13,0x34040d0783c1f43,0x5201a02098082602,0x80404010113a0d,0x80802020080402,0x10051d020480404,0x280402050080802,0x3c1e0d0207c3e04,0x40080f0783c1e0d,0x3404100487c2002,0x81402050081a02,0x103e040f8103e04,0x81820068801a1f,0x30120c048301802,0x2418100f8080409,0x30120c048301a0c,0x80402010081802,0x30040906024040c,0x4c0402098081802,0x3c1e0f06824120d,0x82602068081a0f,0x18120d048340413,0x340c0203044080d,0x341c06020182402,0x340c0d0682c0c0d,0x181a0d010180402,0x101a0c030303e04,0x340c0e030080406,0x180406068181c06,0x80c02030080c02,0x340c0d030180406,0x81a06030180c06,0x34141f0f8281a02,0x181e0d068181c06,0x343e020687c1e06,0x80406010181a02,0x180c0d010180c0d,0x180c1f03018141f,0x40805030340c0e,0x3c0a04008080a02,0x141e08058142808,0x28100202808040a,0x2018050607c0805,0x380a0e000340a04,0xc0202010141a00,0x40601018040601,0x5ee030080c0203,0x4c020502804011e,0x31c3e1f6384c0402,0x3c0a08000180c00,0x7c04130f83c1005,0x200006030000413,0x180002010140405,0x3e05028200006,0x14a000169205]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_5 : List (List Nat) := [[w70,w79,w100,w118,w122,w135,w159,w172],[w20,w70,w79,w100,w118,w122,w135,w159],[w70,w79,w100,w124,w135,w159],[w70,w79,w100,w103,w135,w159],[w70,w79,w100,w122,w135,w140,w159],[w70,w79,w100,w122,w135,w159,w163],[w31,w70,w100,w122,w135,w159,w167],[w31,w70,w79,w100,w122,w135,w159,w172],[w25,w42,w70,w79,w135,w159],[w42,w70,w79,w100,w122,w135,w159,w172],[w20,w42,w70,w79,w100,w122,w135,w159],[w70,w79,w110,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_5 : LevelN true n121_T 8 n121_d8_5 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x340601018381a01,0x2307e0d7c0347ea0,0x341a0d600091802,0x3018145a23001a0a,0x341a0d6003d800f,0x341a0da41581a0d,0x81a0206808294b,0x24120d06880660d,0x181a06048001a0d,0x340a260e834000e,0xa9b4c068369205,0x34040e028340405,0x7d501f543198c02,0x34100d040341a0d,0x20108c01008100d,0x341e0f040229cc9,0x1c0d030340402,0x340002010180402,0x3410a80f87c114f,0x18060e068181a0d,0x35920d06a801a03,0x51810c9068281a0d,0x341a0d068341008,0x80660d068353a56,0x18000d048241a0d,0x34001d040340006,0x201aca650369400,0x8040c010301a0d,0x300409060080402,0x241809010301202,0x82602060081802,0x3018090582c0413,0x3c1e0d048241a09,0x2418020807c1e0f,0x82602068081a02,0x241809060340413,0x241a0906830120c,0x80402010100404,0x80802020080802,0x1004040147c0812,0x7c080b010081402,0x3c1a0f07834081f,0x7c04100203c1e0f,0x28040d010340409,0x7c081f020081402,0x34400d0f8103e04,0x80c02030080c20,0x180406010180406,0x100c06068181a06,0x180406020180406,0x340402068180c06,0x181a0d0507c3e0a,0x380c0d068341c06,0x180c0f068341c06,0x81a1f010343e0f,0x340402030080c0d,0x8040d030080c0d,0x180c0d010180c0d,0x100c0c030101a1f,0x183e0603028181f,0x180c06030180402,0x380c0d030380c0d,0x40601018040601,0xc02030080c0203,0x143a010048002f9,0x80a04008067605,0x80413010040805,0x1800190f87c320b,0x3c0a05078200006,0x280a0f028501008,0x4c3e020987c1e08,0x141000030180002,0x141408010080a02,0x180002010280a02,0x203e05028200006,0x303e04028300a04,0x3a0002d400a00,0x38000d028380a0d,0xdc6e371b8080405,0xdc34c21b8683437,0xdc9237248dc34c2,0x68341d040dc101a,0xdc32371b8dc6e1d,0x48526fa1b9246ec2,0xde781d1b8741037,0xdc34c21b8746e1d,0xdc9237248dc34c2,0xdc161a1b8206e08,0x30832c2248dc16cb,0x658419610658408,0x741049a887492c2,0x3d880f0e9243a49,0x34140d0080c0601,0x341a09048341a0d,0x340006030004033,0x983a0d02d400a0d,0x81c05068081a02,0x347f53a90340405,0x80e02038fc1afb,0x5443ac006b301a0d,0x3580076001d80c0,0x81a02068341a0d,0x343eb90fae58cc6,0x341a08068201a0d,0x2820b50505014b5,0x5014140a0282814,0x50140a0a0516a14,0x50141405050140a,0x4c26130a2d428b5,0x2d428b5052d414b5,0xd8140f0783c1e14,0xbc6c2f054885efc,0x3c1e0a0783c1436,0x59c0aaa0281e0f,0x28140d068040603,0x180c00198281433,0x159805050299800,0x14140b0502d800a,0x3d800a05814160e,0x8dc0a053f41441,0x3001acc06828046e,0x2814c007b001ec0,0x28140a05550140a,0x2826c001028040a,0x281a1f6787d9e0a,0x181a0d0e8283a0d,0x280c0f05000160b,0x8046e0582c000e,0x8140f64b241e6e,0x759e1f0fb3c1402,0x180603030341a0a,0x281433050281a0d,0x21a000030180033,0x28100a00340000a,0x325920d68034140a,0x2814ce05028140a,0x10140d0e834140a,0x80402010080802,0x480404010100404,0x808020200a4604,0x7c3e0405808040a,0x3c1e0d0783c1a04,0x4c3e02080101e0f,0x81402068081a02,0x103e040f810040a,0x801a200687c081f]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_6 : List (List Nat) := [[w43,w70,w79,w122,w135,w159],[w70,w79,w100,w122,w135,w151,w159],[w70,w79,w100,w122,w135,w159,w166],[w64,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w153,w159,w167],[w70,w79,w96,w100,w135,w153,w159],[w25,w70,w79,w100,w135,w153,w159],[w6,w70,w79,w100,w122,w135,w153,w159],[w70,w79,w100,w122,w135,w159,w174],[w11,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w161],[w70,w79,w100,w122,w135,w152,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_6 : LevelN true n121_T 8 n121_d8_6 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x28280a020282804,0x102810080400814,0x28280a198281433,0x10080f0203c0814,0x4900812100100804,0x40081d020d80833,0x3c1e3308010200f,0xcc080f0783c1e33,0xcc2004080106604,0x380c0e030806620,0x180806070181c06,0x186606198180c04,0x180806010180806,0x281406030180c02,0xcc083319810140a,0xcc6633070180c33,0x3c1a33060181c06,0xcc66330203c0c06,0xcc6606030cc080a,0x8660e030080c33,0x180804050180c0a,0x300c04020cc0806,0x180c04060cc0806,0x180c06020100c33,0xcc0c0e030cc0c06,0x40601018041c06,0xc02030080c0203,0x40027008480601,0x100201020140a04,0x280401020140405,0x102010020282814,0x141e0f000180c00,0x3c0a090783c1e05,0x4020040783c1805,0xc06000102810,0x14140a0a0140a0a,0x1800020a0280a02,0x100a05020100006,0x100a0c028100810,0xa20028001810,0x340a0e028340020,0xc80804020141c00,0x106404190106404,0x101232020100804,0x3446404190106409,0x10180c023443e1f,0x3482cd2048381c09,0x10120c060d40826,0x3443ed10f8383e09,0x30080c02030081f,0x181c09070241804,0x180c030080c0206,0x3c1e0f030180c06,0x181e00000000c00,0x641e0f0303c0c06,0x340c06050680c06,0x180c330e0180c1b,0x180c06030180c09,0x181c06030180c09,0x184805030144806,0x181c05030240c06,0x180c0e030181a05,0xa5a633698a5a629,0xa41ad3068345233,0xa40829068805220,0x34c5202148105202,0x3c1e20078cda629,0x3c1a0a068341433,0x341a0d0683c520d,0x24140f0783c1e0d,0x10660d198cc1a09,0xcc3e20020cc3e29,0x341a0d068806620,0xa4040d0a080140a,0x341413078081a0a,0xa41a0f078a41a0a,0x8040290b080520d,0x35412d5170805355,0x28120a04828122e,0x345c09170341e09,0x305c09170301409,0xb8120a048281209,0x3541a0d173545cd5,0xb81a09170245c0d,0x85c0c170085c0c,0x3c1a0a6a8b9aa2e,0xb81a090683c140d,0x3c1a0d068341a0f,0x341a0d0683c1e0f,0x34142e01034140a,0x245c0d050341402,0x59ac2e068b81a0f,0x182c2eabb5aac2e,0x3c0c0f030180c06,0x186606050181406,0x181406028180c06,0x180c0b030141c06,0xc0206030180c24,0x6000280601,0x80c06050281400,0x180cd7030340c06,0x140c06030180c1f,0x40601018040c05,0xc02030080c0203,0x4000e008380601,0x80a04008040a05,0x30180c0010040805,0x1800200e07180c0,0x383a0502b000006,0x558381c100801cd8,0x143a000301800c0,0x140405050398005,0xc06000081c0b,0x14080e0e0140a20,0x14000c070100a0c,0x900a0e070000005,0x480424008100a0e,0x142204120040405,0x3d860d02824480f,0x9004050130c1405,0x300a0c3e8100a0a,0x141c00068140820,0x41c0e02834000e,0xc02030080c0203,0x900601018040601,0x40a05008004801,0x1f4fac361b0d86c3,0x158600030180020,0x1f6aa20120900a24,0xc060030eae7d,0x180c00618140a1d,0x14007d028144000,0x40601070000a0e,0xc02030080c0203,0x980226018040601,0x41c05028380200,0x40805010140801,0x701e0f0783c1e02,0x3c0006030001e1c,0x241e0f078140a0f,0x3c1e0f068141e05,0x18000f07870380f,0x3c1e050283c0006,0x81e0a028080a0a,0x140a20000180c00,0x100a0c02810401c,0xa0e02800181c,0x340a0e02834000e,0x380c0e070141c00,0x181c06070181c06,0x381c06030380c0e,0x100c0e030380cfe,0x180406020180406,0x3c1e0f078180c06,0x181e0e07994ca0f,0x380c0f070381c06,0x3c0c0f068381c06,0x194ca0f0783c1e06,0x381c06030381e0f,0x81c0e030080c0a,0x180c0e078180c0f,0x100c0c030101c0e,0x18ca0603080180e,0x180c06120181c0e,0x340c0e030900c0e,0x1c06]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_7 : List (List Nat) := [[w70,w79,w96,w100,w122,w135,w159,w167],[w70,w79,w96,w100,w135,w159,w167],[w25,w70,w79,w100,w135,w159,w167],[w17,w70,w79,w100,w122,w135,w159,w167],[w6,w70,w79,w100,w122,w135,w159,w167],[w0,w70,w79,w100,w122,w135,w159,w167],[w19,w70,w79,w100,w122,w135,w159,w167],[w1,w70,w79,w100,w122,w135,w159,w167],[w70,w79,w100,w122,w135,w159,w167,w172],[w70,w79,w100,w122,w135,w167,w172],[w20,w70,w79,w100,w122,w135,w167],[w70,w79,w100,w122,w135,w159,w167,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_7 : LevelN true n121_T 8 n121_d8_7 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x365b21b018040601,0x808743a09ce01b,0x3eb0c20786c0404,0x3c36c26106c1ec2,0x3702c0f0783c360f,0x18001b0d8703616,0x103a050286c0006,0x14081f0287c081b,0x64361a0f8743e04,0x814020506c2c1b,0x6db21b6c86db21b,0x7db20c0206c08d9,0x1cc3ed9060103604,0x3d3e20068801a73,0x1c0e01b0783c1e0f,0x1c0ea190d068321b,0x1c268a53ac944eff,0x8e00452a967a27,0x5641e1b012940827,0x68341a0c86c1e0f,0x3c1e0f0783c321a,0x3c2c0f0783c1e0f,0x568360f0b0642c0f,0x6d4a1b1386dba1b,0x7d4a040d87eb604,0x6434190d0643419,0x2832020d028321a,0x294eb5dae294041a,0x34ea20af8354b5e,0x58380f0783c40a5,0x581e1c0b0583816,0x701e160c83c1e1c,0x5838160e0702c1c,0x58181c0b2cc3816,0x3c1e16598303816,0x70321a0d0641e0f,0x59661c930ae007e,0x1f818b359cf82c16,0x683202598305602,0x3c321a0d50c340f,0x3c1e0f0e03c1e1c,0x581e0f0b03c1e0f,0x6434190e064341c,0x2832020d028321a,0x2cc39600b070041a,0x343956b08343816,0xc020f0783ec4b3,0x1ac60f030180203,0x700c000003c1e06,0x140a06030183606,0x340a06070180c06,0x181a060302c0a06,0x180c06030180c06,0x37c0c060303c9249,0x3406000643206,0x180c33010180c0a,0x180c06030180c1f,0x140205008140c06,0x3c1e0502d901e05,0x1436050e0143205,0x140a05028000a00,0x2c0a05010140a0a,0x1402010004c0a05,0x3c1008008140a01,0x643205040140a05,0x280a0a028680a05,0x15ae13028080a05,0x140a00000143e05,0x40a01028140a00,0x700a1902d901e05,0x140005000143605,0x40002028141e05,0x680205028040a01,0x15be05028141ecb,0x680a0b0282c3219,0x143205028281e05,0x140a00028140000,0x1838060080c0601,0x1c030700c1c,0x180c05028180c06,0x140c09028180806,0x180c06048180c04,0x643206030180c06,0x6c0cdc030180ce0,0x7c0c06050700c1c,0x100c040006c0c00,0x180c09030300c06,0x140c06030180c06,0x142c1d028040a01,0xa1b028640a1a,0x140a23028140005,0x14020500804000c,0x140ade0c8640205,0x1414190d815b805,0x6c0a04028103205,0x140a00000143a05,0x60200008140a00,0x140201028140201,0x5100205028040205,0x980a1d02815801d,0x140a0f0283c0a1d,0x143a16ae5940a1d,0x641a05028298005,0x700a05398680a05,0x140a1b048140a33,0x740a0002814001c,0x140005028240a00,0x140a0502814000e,0x141c05028240a05,0xc020d028141c05,0x40601018040601,0x5ce2030080c0203,0x1402170005c0302,0x600a050c0040205,0x302a2c0a2b018001,0x180c003987038c0,0x5981ec0130983a00,0x574e768b383c0a05,0x180c0060580381c,0x3001405028283a00,0x180c00600140b69,0x24380504814e600,0x741a000e0140a73,0x74001d000340a05,0x140a090483c0a1d,0xc0018018340a0f,0xc00078183000,0xc00030000c0f,0x9000170e8000006,0xc0c030300c0c24,0x606018180606,0x6000b80c2e03,0x75934664b240600,0x1800730e07192c9,0x578e61d0e8740006,0x180c0064858381c,0x3241400000283a00,0x240073000180c00,0xd000243800,0x40a0100800000d,0x40a05008040a05,0x740a0502b003b47,0x76c35fb28143a05,0x680a050cb000a05,0x140a1b0e0140a20,0x143a05000000a1c,0x140a05000380a00,0x1a05028900a05]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_8 : List (List Nat) := [[w21,w70,w79,w100,w122,w135,w159],[w66,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w137,w159],[w4,w70,w79,w100,w122,w135,w159,w172],[w70,w79,w100,w122,w135,w142,w159],[w47,w70,w79,w96,w100,w135,w159],[w47,w70,w79,w100,w122,w135,w172],[w70,w79,w100,w109,w122,w135,w159],[w70,w79,w100,w122,w135,w154,w159],[w70,w79,w100,w122,w135,w159,w168],[w25,w70,w79,w96,w135,w159],[w70,w79,w96,w100,w109,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_8 : LevelN true n121_T 8 n121_d8_8 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x403010000803,0x380c1d000380c04,0x180400070181a00,0x300004030280002,0x381c00020001806,0x1c00078001c00,0xc0c030300c0c0d,0x606018180606,0x6000700c1c03,0x32592c964b240600,0x181c0600080381c,0x803a00003243a00,0x1800c9b10703820,0x19200000740006,0x700000100000c06,0x10001d000380000,0x440811020440811,0x5a81c04020100804,0x440811020382204,0x3018040783c1e0f,0x3c1e0f070381e04,0x301e040783c1e0f,0x3c1c0e078101e0c,0x1018040783c1e0f,0x38480c02030080c,0x180606018181c24,0xc0c030300c0c03,0xe018380600,0x100612070080604,0x301000220e,0x1f41e0f0783c1e03,0x380c06078001e7d,0x380c0e0303c0000,0x3c000f0003c1a00,0x3c1e7d3e83c1e0f,0x181400000180c00,0x1e02000380c02,0x6030001e00,0x300004030300c04,0x381c003e8000020,0x24000380000,0x38002400038000d,0x40a05500040a05,0x280a0d02b000a0e,0xa05198141205,0x140a09000140a0e,0x380a05068140a17,0x41205028380a05,0x140a01008060800,0x15800502b018001,0x1580050283c0a07,0x158e0560301816b,0x140a9f3e8158805,0x14000502814007d,0x181c06070180a05,0x380c0e030380c0e,0x380d05070380c06,0x180406020181c06,0x180c06030080c04,0xe472c06030180c0,0x3601c06070181c20,0x381c06070181a0e,0x80401d0301980d8,0x19b00e600587239,0x80c0a070381c06,0x180c1d010381c06,0x381c06030801cc0,0x38080606018080e,0x380c3903018400c,0x380c06030740c0e,0x181a06070181e06,0x8100239010100e,0x10100f0b03c0872,0x2008dc0f8203e16,0x810130103c100a,0x1c81a080a0282c08,0x3c100d390801020,0x2c5b80f0783c1e0f,0x1c9be080437db872,0x581072139ca0c72,0x3c1edc0409ce472,0x3c1edf04021bedc,0x3c2c0f078201e0f,0x1c9b80f0b37c1e0f,0x37c10dc0b021c2dc,0x20100804021be08,0xf02c08395b0e408,0x742e260e8f1c4e2,0xe5060a13301800a,0xf01a39418247209,0xf0482412034723c,0x38878e21e38878e2,0x98783c710f1c43c,0xf04c3c130f20e26,0x301803c430f07886,0xe506391cb0180c0,0xf0780f600e4783c,0x587239b620c4c0f,0xf04c391e0f072c0,0x20c723c1e0e5803c,0x103a1d1e0e4783c,0x7c080f078106c0f,0x7c221f020103e04,0x483e020f8100802,0x484004020100804,0xd80836020ce4e04,0x103e1f0f87c3e1f,0x7c3e04080100804,0x3c400f19810081f,0x3c1f580783c660f,0x303e020f87c3e0f,0x7c3e1f0f810041f,0x7c3e1f0208c3e1f,0x7c081f0f87c3e1f,0x303e1f0607c2004,0x7c3e1f0687c0404,0x7c3e1d0f87c3e0e,0x103e040f87eda1f,0x80661f0207c081f,0x181c06070184033,0x100c040307c0c1f,0x180c33030cc0c06,0x80c04030080c04,0x7c3e1f030180c06,0x181a040f87c081f,0x183e061987c1a06,0x980c06718cc3e1f,0x7c081f0f87c3e04,0x7c3e1f0f8180c1f,0x7c041f060180406,0x181a040207c0c06,0x7c08040f87c0806,0x303e02030300c10,0x100c1f03018081f,0xcc0c06030180c04,0x43e06198183e06,0xc02030080c0203,0x480601018040601,0x40a05008004e01,0x1404050887c0801,0x7c3e120f8080204,0x81f0f8103e1f,0x580a05720000c06,0x7c3e050f8141e1f,0x103e1f0f87c0827,0x143e1f000180c00,0x80a1f0f87c3e05,0x180c000107c1805,0x100a05080100800,0x14201f020103e1f,0x3e0c0f8080a0c,0x340020000144005,0x141c000f8143e05,0x101809060100804,0x243e09060241809,0x24660c048281810,0x10640404830120c,0xc80804020100832,0x106404190240809,0x40081f1187c0832,0x3c2c0f198241233,0x7c081f0207c0816,0x101233048cc3e04,0x10080f078106c0f,0x103e040f8100804,0x1008020fdb83e04,0x4840040907c041f,0xd80836020ce5004,0x10081f0f8102004,0x103e1f0f87c3e1f,0x3c1e20078cc0804,0x3c1e0fac83c1e33,0x7c3e1f1187c3e1f,0x103e040f8103e04,0x7c3e020f87c3e1f,0x7c3e1f0f87c041f,0x7c3e0d0f87c3e1f,0x7c2c1f0f87c401f,0x80661f0fdbc3e1f,0x4033]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_9 : List (List Nat) := [[w70,w79,w96,w100,w135,w154,w159],[w70,w79,w96,w100,w135,w159,w168],[w38,w70,w79,w96,w100,w135,w159],[w70,w79,w96,w100,w135,w159,w172],[w20,w70,w79,w96,w100,w135,w159],[w63,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w139,w159],[w25,w71,w79,w100,w135,w159],[w25,w63,w70,w79,w100,w135,w159],[w25,w63,w79,w100,w135,w159],[w25,w70,w79,w100,w139,w159],[w25,w70,w79,w100,w125,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_9 : LevelN true n121_T 8 n121_d8_9 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x10080469811a604,0xcc081f0207c0804,0x7c0804068cc0833,0x34c08020f8100802,0x7c081f0f811a604,0x3466330687c3e1f,0x7c3e1f0f87c661f,0x7c3e7271d69c633,0x7c080406810081f,0x103e040f87c3e1f,0x7c3e1f0f87c3e1f,0x7c3e1f0107c3e1f,0x10081f0f87c3e02,0xcc3e33068cc1a04,0x103e1f1987c3e1f,0x100804023900836,0x4840040f8103e04,0xd80836020cc4e04,0x10041fb807c0804,0x7c08120f8083e04,0xcc3e1f0f87c081f,0x59c827720cdc820,0x7c3e1f0f87c1e1f,0x103e040f87c3e27,0x7c080408010081f,0x7c3e1f0f87c3e1f,0x7c3e1f0f87c3e1f,0x7c3e1f0107c3e1f,0x804033100806602,0x7c3e1f0f87c1a1f,0x7c0804020100820,0x7c3e04020083e02,0x7c1e1f0f87ee21f,0x7c041f0f87c3e1f,0x803e1f0f87c3e02,0x1008040687c3e1f,0x100804740106c04,0x80081f0207c0804,0x106c041989c0812,0x7c3e040f87c0808,0x2066e8100cc3e1f,0x103e1f0f821d0a5,0x7c3e040207c081f,0x7c3e1f0f8400804,0xcc3e1f0f87c3e1f,0x34c5220040cc4020,0xa46629698cda629,0x80402906b4c1a0d,0x34c5220068805308,0xa40429020a5a629,0xcd8020198085204,0xa4520d050341a0a,0x5b0e4c0aed71800d,0x801e29100a41ec0,0xcc660d048241572,0x80403310080660d,0x8008330f8a40833,0x28140d068341a1f,0x80140a06828140d,0x81a0a148081a14,0x341a16068342620,0x341a20100a44029,0x8100214810100d,0x22e620078200829,0x7c40041983d9220,0x341408020cc3e08,0x80520a040081a02,0xa5a629068341a20,0x34523314b4c66d3,0x80522014835a60d,0x80660814b4c100d,0x34140d0682866c9,0x326bca5040345229,0xcc1a09048282c08,0x206620100cc1a33,0x28100d068341a20,0xa41a0d06828100d,0x1064040b0341a20,0x100832020c80832,0x246404088100809,0xc80832020c81204,0x3018040507c3e0a,0x59a40a070381404,0x24180c0a0104cd2,0x7c141f0707c1404,0x30080c048103e0a,0x38140c020300809,0x30640c190301c0a,0x30180c060c81832,0x30640906024640c,0x283e1f050c81832,0x381c0a7483018e9,0x503e2670059c00a,0x3a43e0a0f824180c,0x25d21f0507c141f,0x3a418e904831d20c,0x24180e05038140c,0x243e0906024182a,0x24140c048281814,0x30040c04830120c,0x81802010080402,0x30040c010241809,0x501402118081402,0x3a82cea05024120a,0x81402050081416,0x8120a04828040a,0x81802060100402,0x30180c01030042a,0x30180c02010080c,0x30540906030180c,0x10180c02030180c,0xc8180c020c8180c,0x300402010081804,0x300832060300832,0x10640c06010640c,0xc8040c020c8180c,0x81802190081804,0x300832010300432,0x106402060106402,0xc8040c020c8040c,0x28280a0108c040a,0x1e1a416690285c2e,0x28040a010b8040a,0x24182e050b81402,0x243e0906024182a,0x281809050241814,0x241809065d01209,0x30640c19030640c,0xc8120c048c81832,0x8c3e0a19030640c,0x28120905050141f,0x283e0a0b3482cd2,0x24141f0507c141f,0x30180906030120a,0x243e09060241809,0x30120c048241414,0xc81832060c81809,0x24180919030640c,0x7c1432060c81832,0x24120a0a0283e23,0x7c141670059c00a,0x283e0a0f8283e0a,0x241809060241409,0x24197415024180c,0x2414140487c120c,0xc81809060241809,0x30640c19030640c,0xc81832048301232,0x283e230f828640c,0x59d80d048241a14,0x283e0d0f8342cec,0x3412090687c141f,0x1209]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_10 : List (List Nat) := [[w25,w70,w79,w100,w135,w159,w172],[w70,w79,w100,w119,w135,w159],[w27,w70,w79,w100,w135,w159],[w12,w70,w79,w100,w122,w135,w159],[w70,w79,w83,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w162],[w70,w79,w100,w115,w122,w135,w159],[w70,w100,w115,w122,w135,w159],[w33,w70,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w155,w159],[w70,w79,w98,w100,w122,w135,w172],[w68,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_10 : LevelN true n121_T 8 n121_d8_10 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x28122e6a825aa2e,0x344009050241409,0x281409068b8122e,0xb8180a048281409,0x3545c09048305c09,0x35aa0d068b9aa2e,0x34122e85024542e,0x305cd5173545c09,0x28042e060b8042e,0xb81b5405036900d,0x1e181600b3001a2e,0x3c5d561703d8016,0x281a0d06836ed75,0x28140d050281a0a,0x34040d050b8040d,0xb82c2e06834120d,0x8080d068342c09,0x100402010080404,0x103c02020080802,0x28040401010041e,0x103e1f020280402,0x3c1e0f068381c0d,0x8121f01040080f,0x28040a01034040d,0x7c081f0207c0802,0x301c0d070343e04,0x241809060081202,0x7c040204830120c,0x241a0c048381810,0x30040c04830120c,0x81802010080402,0x30040c010241809,0x381a0a010081402,0x341e0f0783c1a0e,0x81402050081a02,0x40805070341c0d,0x280a04008080a02,0x141e08050141e08,0x28100202808040a,0x2018050607c0805,0x380a0e000340a04,0xc0202010141a00,0x40601018040601,0x414030080c0203,0x28020502804000a,0x283e1f050280402,0x140a08000180c00,0x8141f010283e08,0x80a08000180c00,0xc06000080405,0x380a000f8140a08,0x2801ca0070380005,0x34040d08834080d,0x341a12068081a04,0x35400e500381a0d,0x2801c0d068341a0d,0x341a0d05835400e,0x158ac0a068341a0d,0x341a0d068341a0a,0x341e0f07d8c1e0f,0x341a02068081a0d,0x34180d06034080d,0x341a02068341a04,0x341a0d0e8341a0d,0x341a0d068341b77,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d2b028ac0a,0xc02030080c020d,0x40601018040601,0x140200068041a03,0x14220d020040205,0x481a02008100a02,0x3b5da0a068341a0d,0x15860003018000a,0x141a05078344c05,0x341a0d068981a0d,0x340006030001a0d,0x341a0d068140a0d,0x40d068140405,0x3b40a05050000c06,0x34080506014080d,0x34000506814000c,0x1a05010141a00,0x3c1e0f068380a0d,0x68140f078bc1e36,0xbc041d020bc141a,0x282814050083a04,0xbc142217c2c6c0a,0x68340a050745e1d,0x2c160b0582c160b,0x2828140a050140a,0x3c1e2607828140a,0x3c3a0f0783c140a,0x8340a050741e0f,0x28280a0102c160b,0x28140a05028280a,0x50080a0d028340a,0x34140405030280c,0x3c1a0a070741c1d,0x8340f0783c1e13,0x28280a05028140a,0x743a0abc0741414,0xbc6c2f05068340a,0xd8140a0a050141d,0xbc6c2f050885f0c,0x50140b05868141d,0x28140a05050140a,0x50141a05068140a,0x74141d130281414,0x28140a050681e1d,0x5e44c0a0a028280a,0x3c1e0f078583a0a,0x50280a05311880a,0x3d880a0783c140a,0x2814c4620281e0f,0xbe1a36050282814,0x283a2f1b0bc1422,0x28140a0a0281414,0x29880a62028140a,0x50141405028140a,0x181c060e8284c0a,0x380c0e030340c0e,0x4381c0e030181c06,0x180806070181c06,0x180c02030100c02,0x28140d068280c06,0x340c0606828140a,0x381c0607018140e,0x28141d03019800a,0x18140d06828140d,0x80c0a070341c06,0x180c0a010341c06,0x341c06030281a0d,0x38080606018080e,0x380c0a03018140c,0x380c06030280c0e,0x181a06070181406,0x3bd14ef453bd1402,0x229de0d06a29de8a,0x28828a06bbd14ef,0x229140a06829150f,0x5e4157805029148a,0x341a0a05028140a,0x2281a0a05028140a,0x284c8a453001a8a,0x28140a05028140a,0x341a8a450341a0a,0x281a0a050341a0d,0x281a0d068341a0a,0x2281a0206a28040d,0x228148a450281a8a,0x80404010103a0a,0x80802020080402,0x100411025e80404,0x4c0402098080802,0x381c0d020301804,0x4c080f0783c1e0d,0x34040d0104c1802,0x300802098082602,0x341804060101804,0x381a0e]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_11 : List (List Nat) := [[w70,w79,w100,w121,w135,w159],[w29,w70,w79,w100,w135,w159],[w70,w79,w100,w122,w135,w159,w169,w172],[w22,w70,w79,w100,w122,w135,w159],[w70,w79,w81,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w138,w159],[w6,w70,w79,w100,w122,w135,w159,w172],[w6,w70,w79,w100,w122,w135,w172],[w6,w20,w70,w79,w100,w122,w135],[w70,w79,w100,w129,w135,w159],[w70,w79,w97,w100,w135,w159],[w70,w79,w100,w122,w135,w141,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_11 : LevelN true n121_T 8 n121_d8_11 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x80402010100404,0x80802020080802,0x100404014a40812,0x7c080a010081402,0x3c1a0f07834081f,0x7c04100203c1e0f,0x28040d010340409,0x7c081f020081402,0x34400d0f8103e04,0x24180c010081820,0x7c040204830120c,0x24180d060241810,0x8040c01030120c,0x301202060080402,0x4c040c010300409,0x3412090684c0402,0x34040d0783c1e0f,0x241a02098082602,0x4031000004120d,0x140205028380a01,0x3000a010281402a0,0x140a0f600140ac0,0x140a05068341ac0,0x140a14028340a0d,0x1466c6028080a02,0x3c01205048140a20,0x140a050007c0a05,0x140005028240a00,0x14140502814000e,0x80a05048140a05,0xc0405028380a05,0x34060200044080d,0x1c06020002402,0x340c0d000380c0d,0x181a00010180400,0x10000c030300004,0x34000e000080400,0x180606068001c00,0xc0c030300c0c03,0x34060d018000606,0x81a03000000600,0x141f0f8281a02,0x3c0000078000c06,0x40d0f8081a1f,0x341a02000180406,0x180c00010340000,0x1f000001400,0x3c1e0f00034000e,0x101002040105e0f,0x281408040280436,0xbe2436050282814,0x2c102f1b020152a,0x2c100805028160b,0x3c140a0a050140b,0x3c1f6407820140f,0x81002040281008,0x501808020281608,0x38100d05010100c,0x201e08068201d7b,0x50140f0404c1002,0x28100a040501408,0x281408040201008,0x20100a0a020140a,0xc0d7e0402afb7c,0x180606018180606,0xc1c030000c0c03,0xc040302000000e,0xc0000018080004,0x28140a050341a0a,0x28000003018000a,0x201400070181c06,0x281a0a050200000,0x380c06050001a0a,0x380c02030280000,0x1a00000200400,0x100000070180c0a,0x201800020181806,0x1c0e000200000,0x340000050001c00,0x141c00050000400,0x3000b7c028040a01,0x146605050141405,0x240005028380005,0x140a0d028140a05,0x240a05070140a02,0x14020100c4c0001,0x3000205028040205,0x5fc0a05078980a05,0x340a0a02828140a,0x80a05050141405,0x35c1405028282605,0xa050007c0a05,0x140a05028002c05,0x16fa0a028040a01,0x280a0a05028140a,0x1a05050280a0a,0x340a0d050000a0a,0x24120a028140405,0x40601018040601,0xc02030080c0203,0x28000a00c501441,0x341a0a008140a01,0x18000a05028140a,0x2b000502b000006,0x18000d050281a0a,0x140405050280006,0xc0600604040d,0x581400050140a0a,0xc0003000341a00,0x20100a005f81000,0x28000a04000140a,0x340000000340008,0x1800060000c0003,0x406010000c00,0x282c00000180006,0x180606018180606,0xc00030300c0c03,0x341a0a00028060a,0x18000a05028140a,0x28140d050280006,0x18000003018000d,0x8040c010300006,0x300409060080402,0x241809010301202,0x82602060081802,0x34120c060242602,0x3c1e0f078341209,0x34040906008201f,0x82602098081a02,0x24180906024180d,0x80809068241a0c,0x80404010100404,0x102402020080402,0x100404010100422,0x280402050103e1f,0x3c1e0f0683c1e0d,0x243e0201040080f,0x103e040f8103e04,0x81402068081a1f,0x18400d10034040a,0x80c02030080c02,0x80c06010180406,0x1804060681a2a0d,0x80c04030080c04,0x8040d030180c06,0x341a0a0f87c140d,0x181a0d068380c06,0x181e0d068380c0e,0x343e020687c1e06,0x80406010181a02,0x81a06010181a0d,0x81a06030341a02,0x18080d0f8180c0d,0x18140c0f8100c0c,0x340c02010183e06,0x181a06070180c06,0xe030340c0e]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8_12 : List (List Nat) := [[w70,w79,w100,w122,w132,w135,w159],[w70,w79,w100,w122,w135,w157,w159],[w69,w79,w100,w122,w135,w159],[w70,w78,w79,w100,w122,w135,w159,w172],[w48,w70,w79,w100,w122,w135,w159,w172],[w48,w70,w79,w100,w122,w135,w159],[w70,w79,w99,w100,w122,w135,w159,w172],[w37,w70,w79,w100,w122,w135,w159,w172],[w70,w79,w84,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l8_12 : LevelN true n121_T 8 n121_d8_12 :=
  levelStep_fast (nl := 148) (nx := n121_x7) (hintWords 512 7 [0x102804788103a04,0x10080402010080a,0x10041d02010041d,0x740833110102420,0x5028140a0283a04,0x10081008010080a,0xcde220198100804,0x103a1d788743af1,0x2814040a0402010,0xcc0414058280414,0x501414050cc140a,0x400804060400804,0x400833020cc080c,0x801c20068cc2004,0x3c3a090e834660e,0xcc4033060701ef1,0x380c0e030380c20,0x180806020181c06,0x186606090cc1c06,0x100c02030100c33,0x280c06030180406,0x10663302028140a,0x186633198180c33,0x183a33198380c0e,0x286633198103a06,0xcc6633030186604,0x280433070180406,0x180c04020280c06,0x181806020106604,0x186606020306604,0xcc0c04020186633,0x186606070180c06,0xc8080c030340c0e,0x106404190106404,0x101232020100804,0x2b46404190106409,0x10180c022b43e1f,0x582c26048381c09,0x10120c060d40826,0x2b43ead0f8383e09,0x30080c02030081f,0x41c09070241804,0x3a2c0e0700c0203,0x140a0e038380e0e,0x241233050341a0a,0x3018000030180033,0x3004c1d600141205,0x5980ac003019b00e,0x140e0e028398005,0x30180c060301800e,0x3840653283c1c0e,0x381c0e12038ca0e,0x4060300838ca0e,0xcc140d068280a05,0xc06000cc1209,0x340a39028983a26,0x45c1c0e0783980c0,0x181c0e070381c0e,0x3004c05b4016ce06,0x801c05070380a0e,0x3001c0ec16004d75,0x38720e070807239,0x38720e070381c1d,0x3804a001280080e,0x3001783070381c04,0x10400ac20098002,0xe40820060e41839,0x34720e070381c0d,0x3001a3904b601e1d,0x2801ca0072801c0f,0x39400e50039400e,0x2801c0e6c039b00e,0x30180c060301400e,0x381c0e1c8807239,0x5ad81650eb00720e,0x302ec391cdc8401d,0x5fd801d1c8381c39,0xe440390703872c0,0x41c39070e47220,0x381c010080c0203,0x381c0e070381d18,0x5a4154b053030a0a,0x140b82070398026,0x180c00198281433,0x141a05050281400,0x281402068341a0d,0x141406030281420,0x381c05068280a0a,0x38140a050341c05,0x381c0d05034140e,0x40603008341a0e,0x340a0560035800d,0x80660d06824120d,0x141a0d000180c00,0x381a0a050340a09,0x36320d1f804020a,0x3001a02070081c3f,0x35800e0703d80c0,0x340c06068344020,0x14040dc08141a05,0x298cc6070141a02,0x201a0d0687c1c1f,0xc1c0e06834100d,0x800040180c1c0e,0x38060e0100c0800,0xc00030700c1c03,0x30005c0617,0x53992c9070381c03,0x80381c64b243ac9,0x324000e070381c00,0x283a1d0e800001d,0x801600013240400,0x10000c0e0300004,0x1c00070001a00,0x3c000f00024000d,0x58381cb98801a00,0x3a000703800c9,0x80000e070019200,0x700000]) n121_cfg n121_l7 n121_len7 rfl (by decide +kernel)
def n121_d8 : List (List Nat) := (((n121_d8_0 ++ (n121_d8_1 ++ n121_d8_2)) ++ (n121_d8_3 ++ (n121_d8_4 ++ n121_d8_5))) ++ ((n121_d8_6 ++ (n121_d8_7 ++ n121_d8_8)) ++ ((n121_d8_9 ++ n121_d8_10) ++ (n121_d8_11 ++ n121_d8_12))))
theorem n121_l8 : LevelN true n121_T 8 n121_d8 := (LevelN_append (LevelN_append (LevelN_append n121_l8_0 (LevelN_append n121_l8_1 n121_l8_2)) (LevelN_append n121_l8_3 (LevelN_append n121_l8_4 n121_l8_5))) (LevelN_append (LevelN_append n121_l8_6 (LevelN_append n121_l8_7 n121_l8_8)) (LevelN_append (LevelN_append n121_l8_9 n121_l8_10) (LevelN_append n121_l8_11 n121_l8_12))))
def n121_x8 := toC16 n121_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len8 : 153 = n121_d8.length := by decide +kernel
def n121_d9_0 : List (List Nat) := [[w56,w70,w79,w100,w122,w135,w159],[w40,w70,w79,w100,w122,w135,w159],[w58,w70,w79,w100,w122,w135,w159],[w30,w70,w79,w100,w122,w135,w159],[w62,w70,w79,w100,w122,w135,w159],[w23,w70,w79,w100,w122,w135,w159],[w79,w100,w122,w135,w149,w159],[w14,w79,w100,w122,w135,w159],[w65,w70,w79,w100,w122,w135,w159],[w3,w70,w79,w100,w122,w135,w159],[w70,w74,w79,w100,w122,w135,w159],[w70,w79,w100,w118,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l9_0 : LevelN true n121_T 9 n121_d9_0 :=
  levelStep_fast (nl := 153) (nx := n121_x8) (hintWords 512 7 [0x101e11088442204,0x5022130204c2211,0x101204048102004,0x440821070240810,0x10441108810120e,0x101e11088582211,0x102211020442211,0x100804088101e11,0x382204108380823,0x3c1e0f088102204,0x381e0406030080f,0x101e0f0783c1e0e,0x381e0407830180f,0x101e0f0783c1e0e,0x30080c02030080c,0x442204070901c24,0x4c2211020482211,0x1020040a0442604,0x240810020240809,0x10120e08810420e,0x582211020882211,0x3c2211088442204,0x100804088102204,0x382204108380804,0x3c4411020442204,0x10180c0203c1e0f,0x3c440f128381c0f,0x11ec0c063d40826,0xbc1e2f078381c2f,0x30080c02030080f,0x81c26070981804,0x11ee02088102613,0x1028110103c0411,0x400409020240410,0x82204108081204,0x440822010440809,0x80802088102c02,0x8260209844040f,0x80802020080811,0x82204010440821,0x280402050880404,0x381c0a020301804,0x500826078881e0a,0x8280a010501802,0x81402050c0040e,0x101804060101804,0x4c040e05038140c,0x4c040f0984c0411,0x400413098081e13,0x1012027c0242604,0x841a09013e42013,0x4c2602048342602,0x808160984c0422,0x82602098080404,0x80802088102611,0x82204108080814,0x80413010100404,0x381a04060300813,0x101e0f0783c1a0e,0xc41a02098300413,0x4c0413098081a02,0x30080c020300802,0x101c0d070341804,0x11f432080101210,0x4c64100203c6410,0x4020040a0c82004,0xc82004108c82004,0x400822190400809,0xc80832088102c32,0xc822040a0c80812,0x400810020402204,0x106411020486404,0x501416190106411,0xcc080c060101414,0x984622130cc1c0e,0xcc0814060302004,0x501414050cc1c0e,0x10680c020302004,0x38660e19830080c,0x481209020402004,0x7c1204078241204,0x2408140f8240813,0x240809070240809,0x102c0904810120e,0xc80832020581209,0x102004190106404,0x246404080440809,0xc80832020c81204,0x3018040a07c3e14,0x584c09070381204,0x24180c1a8104c16,0x7c281f0707c1204,0x30080c048103e14,0x38120c020300809,0x49fcfd7e3ec1c09,0x242a15048481209,0x40600ff108482421,0x4a080904c0c2502,0x484221048542a09,0x4220f06828844212,0x244212048241209,0x242409090841212,0x261215048842a15,0x442421090842a15,0x842221088842221,0x544215108241211,0x432170a110444411,0x54130f048261d0d,0x4484511880881215,0x5413158a0241313,0x2445178b0881215,0x263009110241209,0x4422040a8242a09,0x4422048c8442204,0x4c081308844080f,0x101204080102811,0x441c09020400809,0x24220e088123421,0x8422040b0442215,0x102211020442204,0x100804088104211,0x382204108380816,0x442211020582211,0x30180417876362f,0x743aa7070383a04,0x323a040b0743b1c,0x29c1c0e178102c0c,0x1018040e8bc2c2f,0x383a0c02030080c,0x440811088101c26,0x101e11088123c11,0x5022130204c2211,0x101204048102004,0x440821070240810,0x44081208844120e,0x102204088102204,0x10420e020100804,0x442211088101c11,0x105f208f8bc2c11,0x2f01c0e5e010180c,0x104426114844426,0x385e04918301922,0x104c2f110bd780e,0x30080c02030080c,0x50220a070981c26,0x3c1e14050442812,0x281413098281e0f,0xbdf636050282814,0x4c3a2f1b0bc150a,0x4014140a0282613,0x28200a04828120a,0x241414054901409,0x50280a92850280a,0x2826130983c2616,0x3c140a0a0501414,0x281e0f0783c140f,0x28140a0a0281414,0x28260a09828140a,0x50141405028140a,0x3c040f0e82a4c0a,0x440402010080402,0x826020980a4e13,0x83e020a0842612,0x46c050b54bf0040d,0x8260f0980a3e02,0x5026140984c2613,0x341e0f068503e1f,0x81e0f07ca01e0f,0x7c26020987c2613,0x34040d014a44613,0x4c3e02098082602,0x24261f0480a5410,0x4c040906840052b,0x82c130480a580d,0x7c1a13014b42613,0x343e140f8503e14,0x4bc1b2e]) n121_cfg n121_l8 n121_len8 rfl (by decide +kernel)
def n121_d9_1 : List (List Nat) := [[w31,w70,w79,w100,w122,w135,w159],[w42,w70,w79,w100,w122,w135,w159],[w70,w76,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w133,w135,w159],[w24,w70,w79,w100,w122,w135,w159],[w44,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w153,w159],[w15,w70,w79,w100,w122,w135,w159],[w70,w77,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w167],[w4,w70,w79,w100,w122,w135,w159],[w47,w70,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l9_1 : LevelN true n121_T 9 n121_d9_1 :=
  levelStep_fast (nl := 153) (nx := n121_x8) (hintWords 512 7 [0x82602090082602,0x4c26020a04c2611,0xa60090987c2002,0x2405310804c3e09,0x8120d0980a640d,0x582613014cc2613,0x804020103c040f,0x81a020f8082802,0x480041d0143174fd,0x2c16130104c2602,0x3c1a140f87c280b,0x3c1f340783c1a0f,0x8261f0104c3e0f,0x4c041301034040d,0x7c281f0a07c1a02,0x2c3a0d9a8343e14,0x4428140583c2811,0x2c28140504c2613,0x401409058241410,0x28280b07828120b,0x50160f0a0501609,0x281e0f0783c1e14,0x282814050282613,0xbc150d17bf86c0a,0x4c2614050d85e36,0x2828140502c160b,0x3c1e0f0503c1e0a,0x50141405050140f,0x28140a0502a6c14,0x28140a09828260a,0x4dc141405050140a,0x10240408012700a,0x3c080f020400811,0x100804050102804,0xce1c04090800804,0x2420100e8106c04,0x127213080402004,0x40093a0a0402010,0x40093b198400810,0x127810080101233,0x282814050582010,0x400810080401e10,0x3c1e0f1983c1e33,0x10281008040080f,0x28280a198281433,0x400833020cc0814,0x304033100cc2004,0xc81832060c81832,0x24220c06030180c,0x48180906024193d,0x241809190304209,0x7c2832060c81832,0x24181007840281f,0x241210080402010,0x7c2c0f0b03c1209,0x503e1f048301835,0x24261f04830120c,0x7c281f0a07c121f,0x30200c08024120c,0x301209060401810,0x581209060241209,0x24120c0b024120c,0x481809060241209,0x40201008830120c,0x7c120c0987c120c,0x24120c048241814,0x241809048241809,0x302c09048302c09,0xc81832060c81832,0x24640c06030180c,0xc81832060c8120c,0x3020100a07c3e14,0x2412090803c2009,0x3c3e0f0783c1e09,0x243e090f824180c,0x30201f0a07c281f,0x241810060401810,0x480810020241209,0x242010088102004,0x402004098402004,0xcc2004080400814,0x400809198400823,0x102c10080104610,0x2808140203c0836,0x484004020100804,0xd80836020ce1e04,0x40200405050280a,0x3c40330803c2010,0x4008160788c1e33,0x281433020502010,0xcc0814050501433,0xcc2004080106604,0x2801ca0070806620,0x39400e50039400e,0x382a0e0a8381ca0,0x38220e09038220e,0x3c1ea0072801c12,0x2440090483c1e0f,0x24120907838120f,0x804c0f9f03c1209,0x38120fa0024133f,0x38260e0a090120e,0x3e820f1304c1e14,0x382020048381c09,0x244009048401c09,0x38120f078381220,0x92840e0b0901c09,0x481c11070581d43,0x241209088381e0e,0x3c260e0983c280e,0x241c09048401c14,0x3c1c1507838200f,0x382c0f0783a880f,0x2801ca0072801ca0,0x541c0e50039400e,0x2801ca0070382a0e,0x24120f0783c1e0f,0x3c120f07024120f,0x3c1e0f0783c1e09,0x381c090783c1209,0x38120f0783c1e09,0x24122004880120e,0x481e1107838120e,0x3c1e0f0783c220f,0x584c0f0783c1e0f,0x884cff130902c26,0x3c1e1d130983a24,0x4c1e13078501e0f,0x3c120f0803c280f,0x5141e09078401e09,0x581e0f0483c1e0f,0x3c1e0f0783c1e0f,0x3c1e0f0783c1e0f,0x3c1e0f0783c1e16,0x3c1e0f0783c1e0f,0x98480f0783c1e0f,0x903a160b0744826,0x3c4471078744826,0x582c223883c1e22,0x5e2022801c42e71,0x743b211108a381d,0x483a1111048e211,0x3c1f3407ca01e0f,0x5c1f3e0788c1e16,0x583a0f078581e0f,0x581f47a30582c1d,0x741f490785c1f48,0x4c1e140e83e940f,0x5302c170983c294b,0x403a1d0b0583a16,0x74121d085341216,0x243b500e85e9f4e,0x3ea41d0485e8551,0x481e0f0883c1e0f,0x54c220f0783c1e21,0x4c1e140783c1e0f,0x3c200f0a03c260f,0x241e10078241e09,0x3c120f0783ea80f,0x3c1e0f0783de40f,0x8c2c161183c1e0f,0x74491111404fe24,0x3c1e0f078744422,0x3c1e0f0783c1e0f,0x3c1e0f0783c1e0f,0x3c1e0f078581e0f,0x3c1e0f0783c1e0f,0x9046161203c1e0f,0x92aa240e8582c1d,0x583a12130443a1d,0x503af20b0742226,0x7428160983c260f,0x402c090e8242c10,0x982c1dab098121d,0x98440f0783c1e09,0x584c220783c4c0f,0x884d02130982c26,0x744426130583a26,0x3c2c0f0783c1e0f,0x3c1ed8078981e16,0x55c2c160783c2c1d,0x981ed8078582c0f,0x982c0f0b03c3a0f,0x743a160b0742c26,0x160e89ab026]) n121_cfg n121_l8 n121_len8 rfl (by decide +kernel)
def n121_d9_2 : List (List Nat) := [[w70,w79,w96,w100,w122,w135,w159],[w70,w79,w96,w100,w135,w159],[w70,w79,w100,w122,w134,w135,w159],[w25,w70,w79,w100,w122,w135,w159],[w25,w70,w79,w100,w135,w159],[w34,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w156,w159],[w17,w70,w79,w100,w122,w135,w159],[w70,w79,w98,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w169],[w6,w70,w79,w100,w122,w135,w159],[w36,w70,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l9_2 : LevelN true n121_T 9 n121_d9_2 :=
  levelStep_fast (nl := 153) (nx := n121_x8) (hintWords 512 7 [0x102004078106c04,0x7c0810020440812,0x106a04080101404,0x102420020400835,0x106c041b0106712,0x40080f0fd643e10,0x7c20040507c3e0a,0x8066100203c3e35,0x7c2c0fa303c660f,0x400810080101210,0x10121f08012b41f,0x583e100256c3e10,0x57020140f840261f,0x283e0a0f8cc2004,0xd43e100207c141f,0x7c20041a87c2004,0x8066350f8400835,0x401ef50903c4033,0x5026130a0402412,0x4743d134d40c241e,0x401f5d0804a4412,0x3e7e0f0a04c2614,0x570295707d1c1e1e,0x57c201e0857820f4,0x50261409852c010,0x5883d610f04c2813,0x8040201030040c,0x440402060081802,0x302802048081202,0x81802048301202,0x28041301028040c,0x501410060302014,0x34280a048081202,0x3c1e0f078341209,0x40040906040261f,0x81a02068402002,0x24120c01028040a,0x30200c080301af4,0x341202048341810,0x240414050240409,0x34120d04808280a,0x842409060241809,0x32c61104830120c,0x3c12090608c1209,0x30120906040201f,0x241964048241409,0x24120c0a824120a,0xc81816048241816,0x30640c19030640c,0x501809060241814,0x30640906024640c,0x7c461f050c81832,0x30120c0a040280a,0x281209050502009,0x40281f0b03c2c0f,0x2820130f824195c,0x7c141f0507c141f,0x301210048301210,0x502009060502009,0x24120a04828120c,0x8c1367b3026ca2a,0x2412f3ae0501e09,0x242c09b48241368,0x4c280f7b0a81e16,0x4505504150242813,0x4c2816918a82c09,0x3e80099b0502729,0x4c121607d201e09,0x242614098501214,0xd4041001058136a,0x402002088082002,0x40040f08040040f,0x4004f3080400809,0x8120d080086a0d,0xd42010010d42010,0x80402010100404,0x80802020080802,0x100404014540812,0x7c080a010081402,0x3c1a0f07834081f,0x4004100203c1e0f,0x81a0206840261f,0x103e0401028040a,0x801a1f0207c081f,0x8040e01038400d,0x83e02070080402,0x8041507054040d,0x4804130104c0411,0x8040a01038040e,0x381a0a0f87c140a,0x82602078281a0e,0x3c1e0f0783c1413,0x3404130f808261f,0x81202098341213,0x34040a010281209,0x403e1f0a0383e14,0x7c20020480ad613,0x7c141f055b02609,0x381a0e0684c280d,0xada0a098082c0a,0x501c12068441c13,0x3adc0d0a038220d,0x3812090683c1a14,0x401a09070241a10,0x5bc1a140704c260d,0x39400e0b034280e,0x2801ca0068341ca0,0x541c1507035400e,0x3414a0072801c0d,0x34140904828140d,0x981f49078341c0e,0x341a1405034280a,0x2812130684c1a09,0x341c0e06834140d,0x341c0d04828120a,0x44140f178d81e0e,0x28280a088502414,0x282814050282613,0xbc142217c146c0a,0x5c02814050745e36,0x2ae41407852e214,0x50140a0984c1414,0x3c140f130281414,0x282814050741e1d,0x401409050241410,0x28280ab9828120a,0x28280a0984c2609,0x28140a05028280a,0x4c2614050582613,0x28280a05028140a,0x583a0aba0981414,0x804020103c040f,0x81a020f8082802,0x880416014584506,0x4c0575098440402,0x4c4213090082602,0x503e1f0a04c0402,0x3c1e0f0683c1e0d,0x4c04130103c260f,0x4c3e020987c1e13,0x4c2602068081a02,0x4c04130104c2616,0x7c281f0a07c1a13,0xaec130807c3e14,0x5dc26090f8400409,0x8120d0b036f00d,0x502779068240413,0x5014120a0441413,0x2af4140a0282214,0x2828140503c2814,0x401409050241410,0x28280abd828120a,0xbc6c0f0984c2609,0x50140a0984c140f,0x45c5f071b0281414,0x4c1436178d85e0a,0x2814140a0281413,0x581f4a078281f41,0x28141405028280a,0x4c261405028140a,0x28140a050582613,0x5f6f80a0a028280a,0x480413015f82c0a,0x4c2602088082602,0x4c040f0984c040f,0x5fc12130f8400413,0xb00100987c1202,0x241a13016041a09,0x81e02078502613,0x7c0414010080402,0x84426840081a02,0x8041301098041d,0x3c1a140f87c2813,0x7c1e0f0783c1a0f,0x81a020987c0413,0x4c26020984c040d,0x503e140f8342c13,0x741a260687c281f]) n121_cfg n121_l8 n121_len8 rfl (by decide +kernel)
def n121_d9_3 : List (List Nat) := [[w70,w79,w100,w122,w135,w158,w159],[w19,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w120,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w171],[w9,w70,w79,w100,w122,w135,w159],[w28,w70,w79,w100,w122,w135,w159],[w70,w79,w100,w122,w135,w159,w172],[w20,w70,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l9_3 : LevelN true n121_T 9 n121_d9_3 :=
  levelStep_fast (nl := 153) (nx := n121_x8) (hintWords 512 7 [0x30640c19030640c,0xc8180c060301832,0x30220c190241809,0xc81812060241809,0xcc141f0f828640c,0xcc1c0e198cc180c,0xcc120c048301e33,0xd43e260b0584c23,0x383e330f824180c,0x241809060503e1f,0xcc3e0a0f828261f,0x30120c080cc1210,0xcc1833060cc1209,0xcc1c33070cc2010,0x241816198241816,0x102004048102004,0x400809080400809,0x101210080101210,0xcc2010020242010,0x101210080101210,0x28008a0020242010,0x100804500114004,0xcc1204048380804,0x50280a500114004,0x38660408040080a,0x104c23a6098660e,0x386604048402010,0x28280a048cc1c14,0x406610198400814,0x386610020400809,0x103a041b0101c33,0x480810020280814,0x100804080102204,0xcc4404090800804,0x50280a0e8106c04,0x3c218208040080a,0xcc0810080102004,0x743a1d0e8cc4020,0x102810098402004,0x102810080400810,0x28280a198281433,0xcc2004080400814,0x402009198400983,0x402033020cc0809,0x806610080400816,0x30640c190304033,0x30180c060c81832,0x30640906024640c,0x6101211060c81832,0x24240c04830120c,0x3020140f87c2821,0x58120904824200c,0x24180f048582c16,0x306a1f11824120c,0x7c121f0487c120c,0x30281f0f8503e14,0x3020130f8241809,0x402016080401810,0x24120904830120c,0x301209048241209,0x402009048241809,0x400816020400810,0x102c10080102204,0x4c20100203c2010,0x4020040a0402004,0xcc20040b0cc2004,0x106c04048402009,0x10080a020500836,0x4600812100100804,0x501436020d80833,0xcc0810080101414,0x582c160b0cc4020,0xcc0814080402004,0x501414050cc140a,0x402004198106604,0xcc40330b0402010,0x241812060241820,0x30460904830220c,0x4c3e090603c1209,0x24120c0a07c120c,0x24120c04824120c,0x30640c080402009,0x301832060c81832,0x24180919030180c,0x7c2832060c81832,0x24200c06040281f,0x743a1d0e8241209,0x243e09060306a1f,0x7c281f0a07c121f,0x302010060401810,0x2412090b0402009,0x2801ca0070241209,0x39400e50039400e,0x3a1215108381ca0,0x2801ca0070541c15,0x38220e09038220e,0x2441379acba4c12,0x98120e070244009,0x3f0b58135569f4e,0x830f860783a840e,0x381220b50241361,0x5f6f978ba098120e,0x501c13070531026,0x80120e070242789,0x404009048801209,0x24120908038120e,0x382c0e048242c09,0x441c09048242c16,0x38220e0b038240e,0x3c3a16076283a0f,0x58260e09858280e,0x241c09048401c14,0x2412150b0382020,0x2801ca0072801c09,0x39400e50039400e,0x2801c0e0a8382a0e,0x82701d97875400e,0x241c0e048801209,0x802c1d0ed403a1d,0x3812200b0241362,0x5f82c160b074120e,0x24400907038121d,0x381209048244009,0xb0241216]) n121_cfg n121_l8 n121_len8 rfl (by decide +kernel)
def n121_d9 : List (List Nat) := ((n121_d9_0 ++ n121_d9_1) ++ (n121_d9_2 ++ n121_d9_3))
theorem n121_l9 : LevelN true n121_T 9 n121_d9 := (LevelN_append (LevelN_append n121_l9_0 n121_l9_1) (LevelN_append n121_l9_2 n121_l9_3))
def n121_x9 := toC16 n121_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len9 : 44 = n121_d9.length := by decide +kernel
def n121_d10_0 : List (List Nat) := [[w70,w79,w100,w122,w135,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_l10_0 : LevelN true n121_T 10 n121_d10_0 :=
  levelStep_fast (nl := 44) (nx := n121_x9) (hintWords 512 7 [0x3d442f410bcc42f2,0x842a217b885ec21,0x3ec42fa0abe442f8,0x40600ff7f3f5f821,0x4182b05820560702,0x436190b854261107,0x4482b11880561f0e,0x562f160ac562913,0x5638158dc6a3318,0x11d]) n121_cfg n121_l9 n121_len9 rfl (by decide +kernel)
def n121_d10 : List (List Nat) := n121_d10_0
theorem n121_l10 : LevelN true n121_T 10 n121_d10 := n121_l10_0
def n121_x10 := toC16 n121_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_len10 : 1 = n121_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n121_L : LowN true n121_R n121_T 11 :=
  lowSearch n121_B n121_l10 (by decide +kernel)


def raw : Nat := 18162076153823367987
def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 1]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n121_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 22)
    (by decide +kernel) (by decide +kernel) n121_B n121_L h hlt

end PEqualNP.Outside.V_meta_127791__k13

theorem PEqualNP.Outside.V_meta_127791__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18162076153823367987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18162076153823367987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127791__k13.upper, PEqualNP.Outside.V_meta_127791__k13.lower⟩
